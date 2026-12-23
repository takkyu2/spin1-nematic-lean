module

public import Nematic.Tile

/-!
# Dense storage of a short list of sparse integer rows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile

def unpack (z : ℕ) : ℕ → Ledger.Row
  | 0 => []
  | k+1 => ((z &&& 127),Int.ofNat ((z >>> 7) &&& 562949953421311) - 281474976710656) ::
      unpack (z >>> 56) k

def stored (r : ℕ) := unpack (r >>> 5) (r &&& 31)

end Tile
end Nematic
