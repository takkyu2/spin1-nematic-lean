module

/-!
# Kernel tests in blocks of 64 signed limbs

A row stores both the action of the unshifted operator and the proposed
Gram vector. Only whole blocks through the diagonal contribute. A block
is read with 27-bit entries and an offset of 2^26. The product check uses
signed radix 2^64 arithmetic. Both orientations of a pair are checked.

The bit expansion and lane reversal adapt the Gram certification method from
the companion repository square-xxz-lean, while the signed products, modular
extraction, and residual checks are specific to this certificate.
-/

@[expose] public section

namespace Nematic.Gram

structure Payload where
  raw : Nat
  lower : Nat
  weight : Nat
  cancel : Nat

abbrev Page := Nat → Payload

def shiftBias : Nat := 36028797018963968
/-- Per-entry residual budget; reserving the row count times this budget on the
diagonal avoids assuming any external spectral error estimate. -/
def tolerance (m : Nat) : Nat :=
  if m == 858 then 38000000 else
  if m == 433 then 26000000 else
  if m == 454 then 46000000 else 60000000

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | r+1 => every p r && p r

def replicateBits (w b : Nat) : Nat → Nat
  | 0 => (1 <<< w) - 1
  | d+1 => let p := replicateBits w b d; p + (p <<< ((1 <<< d)*b))

def stretch : Nat → Nat → Nat
  | 0, x => x
  | d+1, x =>
    let k := 1 <<< d
    let mask := replicateBits (27*k) (128*k) (9-d)
    let left := x &&& mask
    let right := (x >>> (27*k)) &&& mask
    stretch d (left + (right <<< (64*k)))

def back : Nat → Nat → Nat
  | 0, x => x
  | d+1, x =>
    let u := back d x
    let w := (1 <<< d)*64
    let m := replicateBits w (2*w) (9-d)
    ((u &&& m) <<< w) ||| ((u >>> w) &&& m)

def direct (P : Page) (i : Nat) :=
  stretch 10 (P i).lower &&& replicateBits 27 64 10

def reversed (P : Page) (i : Nat) := back 10 (direct P i)

def chunk (x b : Nat) :=
  (((x >>> ((64 * 64)*b)) + ((1 <<< (64 * 64))-(67108864 * replicateBits 1 64 6))) &&& ((1 <<< (64 * 64))-1))

def pieces (P : Page) (i j : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => pieces P i j b +
    chunk (direct P i) b * chunk (reversed P j) (15-b)

def scalar (P : Page) (i j : Nat) :=
  ((pieces P i j ((j >>> 6)+1) + (9223372036854775808 * replicateBits 1 64 6)) >>>
    (64 * (64-1))) &&& 18446744073709551615

def rawDigit (P : Page) (i j : Nat) := ((P i).raw >>> (56*j)) &&& 72057594037927935

def kept (P : Page) (i j : Nat) :=
  if (P i).cancel == 0 && (P j).cancel == 0 then
    rawDigit P i j else shiftBias

def lifted (s : Nat) (P : Page) (i j : Nat) :=
  (P i).weight * (kept P i j + if i == j then s else 0) +
    (8 - (P i).weight) * shiftBias

def top (m : Nat) (P : Page) (i j : Nat) :=
  8*shiftBias + (if i == j then m * tolerance m else 0) + scalar P i j

def ok (m s : Nat) (P : Page) (i j : Nat) : Bool :=
  lifted s P i j == lifted s P j i &&
  lifted s P i j + 9223372036854775808 ≤ top m P i j + tolerance m &&
  top m P i j ≤ lifted s P i j + 9223372036854775808 + tolerance m


def bandOK (m s : Nat) (P : Page) (a len b cols : Nat) : Bool :=
  every (fun i => every (fun j => ok m s P (a+i) (b+j)) cols) len

def cornerOK (m s : Nat) (P : Page) (a len : Nat) : Bool :=
  every (fun i => every (fun j => ok m s P (a+i) (a+j)) (i+1)) len

def weights (m : Nat) (P : Page) := every (fun i => 0 < (P i).weight && (P i).weight ≤ 8) m

end Nematic.Gram
