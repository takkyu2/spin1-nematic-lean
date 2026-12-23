module

public import Nematic.AtlasFork
public import Nematic.FastRows

/-!
# Reconstruction of the fork rows 302 through 453
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Fork
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble302 : Code.test atlas 8 (frame.build tiles) book 302 2 = true :=
  by decide +kernel
theorem assemble304 : Code.test atlas 8 (frame.build tiles) book 304 2 = true :=
  by decide +kernel
theorem assemble306 : Code.test atlas 8 (frame.build tiles) book 306 2 = true :=
  by decide +kernel
theorem assemble308 : Code.test atlas 8 (frame.build tiles) book 308 2 = true :=
  by decide +kernel
theorem assemble310 : Code.test atlas 8 (frame.build tiles) book 310 2 = true :=
  by decide +kernel
theorem assemble312 : Code.test atlas 8 (frame.build tiles) book 312 2 = true :=
  by decide +kernel
theorem assemble314 : Code.test atlas 8 (frame.build tiles) book 314 2 = true :=
  by decide +kernel
theorem assemble316 : Code.test atlas 8 (frame.build tiles) book 316 2 = true :=
  by decide +kernel
theorem assemble318 : Code.test atlas 8 (frame.build tiles) book 318 2 = true :=
  by decide +kernel
theorem assemble320 : Code.test atlas 8 (frame.build tiles) book 320 2 = true :=
  by decide +kernel
theorem assemble322 : Code.test atlas 8 (frame.build tiles) book 322 2 = true :=
  by decide +kernel
theorem assemble324 : Code.test atlas 8 (frame.build tiles) book 324 2 = true :=
  by decide +kernel
theorem assemble326 : Code.test atlas 8 (frame.build tiles) book 326 2 = true :=
  by decide +kernel
theorem assemble328 : Code.test atlas 8 (frame.build tiles) book 328 2 = true :=
  by decide +kernel
theorem assemble330 : Code.test atlas 8 (frame.build tiles) book 330 2 = true :=
  by decide +kernel
theorem assemble332 : Code.test atlas 8 (frame.build tiles) book 332 2 = true :=
  by decide +kernel
theorem assemble334 : Code.test atlas 8 (frame.build tiles) book 334 2 = true :=
  by decide +kernel
theorem assemble336 : Code.test atlas 8 (frame.build tiles) book 336 2 = true :=
  by decide +kernel
theorem assemble338 : Code.test atlas 8 (frame.build tiles) book 338 2 = true :=
  by decide +kernel
theorem assemble340 : Code.test atlas 8 (frame.build tiles) book 340 2 = true :=
  by decide +kernel
theorem assemble342 : Code.test atlas 8 (frame.build tiles) book 342 2 = true :=
  by decide +kernel
theorem assemble344 : Code.test atlas 8 (frame.build tiles) book 344 2 = true :=
  by decide +kernel
theorem assemble346 : Code.test atlas 8 (frame.build tiles) book 346 2 = true :=
  by decide +kernel
theorem assemble348 : Code.test atlas 8 (frame.build tiles) book 348 2 = true :=
  by decide +kernel
theorem assemble350 : Code.test atlas 8 (frame.build tiles) book 350 2 = true :=
  by decide +kernel
theorem assemble352 : Code.test atlas 8 (frame.build tiles) book 352 2 = true :=
  by decide +kernel
theorem assemble354 : Code.test atlas 8 (frame.build tiles) book 354 2 = true :=
  by decide +kernel
theorem assemble356 : Code.test atlas 8 (frame.build tiles) book 356 2 = true :=
  by decide +kernel
theorem assemble358 : Code.test atlas 8 (frame.build tiles) book 358 2 = true :=
  by decide +kernel
theorem assemble360 : Code.test atlas 8 (frame.build tiles) book 360 2 = true :=
  by decide +kernel
theorem assemble362 : Code.test atlas 8 (frame.build tiles) book 362 2 = true :=
  by decide +kernel
theorem assemble364 : Code.test atlas 8 (frame.build tiles) book 364 2 = true :=
  by decide +kernel
theorem assemble366 : Code.test atlas 8 (frame.build tiles) book 366 2 = true :=
  by decide +kernel
theorem assemble368 : Code.test atlas 8 (frame.build tiles) book 368 2 = true :=
  by decide +kernel
theorem assemble370 : Code.test atlas 8 (frame.build tiles) book 370 2 = true :=
  by decide +kernel
theorem assemble372 : Code.test atlas 8 (frame.build tiles) book 372 2 = true :=
  by decide +kernel
theorem assemble374 : Code.test atlas 8 (frame.build tiles) book 374 2 = true :=
  by decide +kernel
theorem assemble376 : Code.test atlas 8 (frame.build tiles) book 376 2 = true :=
  by decide +kernel
theorem assemble378 : Code.test atlas 8 (frame.build tiles) book 378 2 = true :=
  by decide +kernel
theorem assemble380 : Code.test atlas 8 (frame.build tiles) book 380 2 = true :=
  by decide +kernel
theorem assemble382 : Code.test atlas 8 (frame.build tiles) book 382 2 = true :=
  by decide +kernel
theorem assemble384 : Code.test atlas 8 (frame.build tiles) book 384 2 = true :=
  by decide +kernel
theorem assemble386 : Code.test atlas 8 (frame.build tiles) book 386 2 = true :=
  by decide +kernel
theorem assemble388 : Code.test atlas 8 (frame.build tiles) book 388 2 = true :=
  by decide +kernel
theorem assemble390 : Code.test atlas 8 (frame.build tiles) book 390 2 = true :=
  by decide +kernel
theorem assemble392 : Code.test atlas 8 (frame.build tiles) book 392 2 = true :=
  by decide +kernel
theorem assemble394 : Code.test atlas 8 (frame.build tiles) book 394 2 = true :=
  by decide +kernel
theorem assemble396 : Code.test atlas 8 (frame.build tiles) book 396 2 = true :=
  by decide +kernel
theorem assemble398 : Code.test atlas 8 (frame.build tiles) book 398 2 = true :=
  by decide +kernel
theorem assemble400 : Code.test atlas 8 (frame.build tiles) book 400 2 = true :=
  by decide +kernel
theorem assemble402 : Code.test atlas 8 (frame.build tiles) book 402 2 = true :=
  by decide +kernel
theorem assemble404 : Code.test atlas 8 (frame.build tiles) book 404 2 = true :=
  by decide +kernel
theorem assemble406 : Code.test atlas 8 (frame.build tiles) book 406 2 = true :=
  by decide +kernel
theorem assemble408 : Code.test atlas 8 (frame.build tiles) book 408 2 = true :=
  by decide +kernel
theorem assemble410 : Code.test atlas 8 (frame.build tiles) book 410 2 = true :=
  by decide +kernel
theorem assemble412 : Code.test atlas 8 (frame.build tiles) book 412 2 = true :=
  by decide +kernel
theorem assemble414 : Code.test atlas 8 (frame.build tiles) book 414 2 = true :=
  by decide +kernel
theorem assemble416 : Code.test atlas 8 (frame.build tiles) book 416 2 = true :=
  by decide +kernel
theorem assemble418 : Code.test atlas 8 (frame.build tiles) book 418 2 = true :=
  by decide +kernel
theorem assemble420 : Code.test atlas 8 (frame.build tiles) book 420 2 = true :=
  by decide +kernel
theorem assemble422 : Code.test atlas 8 (frame.build tiles) book 422 2 = true :=
  by decide +kernel
theorem assemble424 : Code.test atlas 8 (frame.build tiles) book 424 2 = true :=
  by decide +kernel
theorem assemble426 : Code.test atlas 8 (frame.build tiles) book 426 2 = true :=
  by decide +kernel
theorem assemble428 : Code.test atlas 8 (frame.build tiles) book 428 2 = true :=
  by decide +kernel
theorem assemble430 : Code.test atlas 8 (frame.build tiles) book 430 2 = true :=
  by decide +kernel
theorem assemble432 : Code.test atlas 8 (frame.build tiles) book 432 2 = true :=
  by decide +kernel
theorem assemble434 : Code.test atlas 8 (frame.build tiles) book 434 2 = true :=
  by decide +kernel
theorem assemble436 : Code.test atlas 8 (frame.build tiles) book 436 2 = true :=
  by decide +kernel
theorem assemble438 : Code.test atlas 8 (frame.build tiles) book 438 2 = true :=
  by decide +kernel
theorem assemble440 : Code.test atlas 8 (frame.build tiles) book 440 2 = true :=
  by decide +kernel
theorem assemble442 : Code.test atlas 8 (frame.build tiles) book 442 2 = true :=
  by decide +kernel
theorem assemble444 : Code.test atlas 8 (frame.build tiles) book 444 2 = true :=
  by decide +kernel
theorem assemble446 : Code.test atlas 8 (frame.build tiles) book 446 2 = true :=
  by decide +kernel
theorem assemble448 : Code.test atlas 8 (frame.build tiles) book 448 2 = true :=
  by decide +kernel
theorem assemble450 : Code.test atlas 8 (frame.build tiles) book 450 2 = true :=
  by decide +kernel
theorem assemble452 : Code.test atlas 8 (frame.build tiles) book 452 2 = true :=
  by decide +kernel

theorem block2 : Code.Part atlas 8 (frame.build tiles) book 302 454 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble302)
    (Code.certify assemble304)) (Code.parts
    (Code.certify assemble306)
    (Code.certify assemble308))) (Code.parts (Code.parts
    (Code.certify assemble310)
    (Code.certify assemble312)) (Code.parts
    (Code.certify assemble314) (Code.parts
    (Code.certify assemble316)
    (Code.certify assemble318))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble320)
    (Code.certify assemble322)) (Code.parts
    (Code.certify assemble324) (Code.parts
    (Code.certify assemble326)
    (Code.certify assemble328)))) (Code.parts (Code.parts
    (Code.certify assemble330)
    (Code.certify assemble332)) (Code.parts
    (Code.certify assemble334) (Code.parts
    (Code.certify assemble336)
    (Code.certify assemble338)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble340)
    (Code.certify assemble342)) (Code.parts
    (Code.certify assemble344)
    (Code.certify assemble346))) (Code.parts (Code.parts
    (Code.certify assemble348)
    (Code.certify assemble350)) (Code.parts
    (Code.certify assemble352) (Code.parts
    (Code.certify assemble354)
    (Code.certify assemble356))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble358)
    (Code.certify assemble360)) (Code.parts
    (Code.certify assemble362) (Code.parts
    (Code.certify assemble364)
    (Code.certify assemble366)))) (Code.parts (Code.parts
    (Code.certify assemble368)
    (Code.certify assemble370)) (Code.parts
    (Code.certify assemble372) (Code.parts
    (Code.certify assemble374)
    (Code.certify assemble376))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble378)
    (Code.certify assemble380)) (Code.parts
    (Code.certify assemble382)
    (Code.certify assemble384))) (Code.parts (Code.parts
    (Code.certify assemble386)
    (Code.certify assemble388)) (Code.parts
    (Code.certify assemble390) (Code.parts
    (Code.certify assemble392)
    (Code.certify assemble394))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble396)
    (Code.certify assemble398)) (Code.parts
    (Code.certify assemble400) (Code.parts
    (Code.certify assemble402)
    (Code.certify assemble404)))) (Code.parts (Code.parts
    (Code.certify assemble406)
    (Code.certify assemble408)) (Code.parts
    (Code.certify assemble410) (Code.parts
    (Code.certify assemble412)
    (Code.certify assemble414)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble416)
    (Code.certify assemble418)) (Code.parts
    (Code.certify assemble420)
    (Code.certify assemble422))) (Code.parts (Code.parts
    (Code.certify assemble424)
    (Code.certify assemble426)) (Code.parts
    (Code.certify assemble428) (Code.parts
    (Code.certify assemble430)
    (Code.certify assemble432))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble434)
    (Code.certify assemble436)) (Code.parts
    (Code.certify assemble438) (Code.parts
    (Code.certify assemble440)
    (Code.certify assemble442)))) (Code.parts (Code.parts
    (Code.certify assemble444)
    (Code.certify assemble446)) (Code.parts
    (Code.certify assemble448) (Code.parts
    (Code.certify assemble450)
    (Code.certify assemble452))))))))

end Tile.Patches.Fork
end Nematic
