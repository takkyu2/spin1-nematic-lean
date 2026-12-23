module

public import Nematic.AtlasSquare
public import Nematic.FastRows

/-!
# Reconstruction of the square rows 324 through 432
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble324 : Code.test atlas 8 (frame.build tiles) book 324 1 = true :=
  by decide +kernel
theorem assemble325 : Code.test atlas 8 (frame.build tiles) book 325 1 = true :=
  by decide +kernel
theorem assemble326 : Code.test atlas 8 (frame.build tiles) book 326 1 = true :=
  by decide +kernel
theorem assemble327 : Code.test atlas 8 (frame.build tiles) book 327 1 = true :=
  by decide +kernel
theorem assemble328 : Code.test atlas 8 (frame.build tiles) book 328 1 = true :=
  by decide +kernel
theorem assemble329 : Code.test atlas 8 (frame.build tiles) book 329 1 = true :=
  by decide +kernel
theorem assemble330 : Code.test atlas 8 (frame.build tiles) book 330 1 = true :=
  by decide +kernel
theorem assemble331 : Code.test atlas 8 (frame.build tiles) book 331 1 = true :=
  by decide +kernel
theorem assemble332 : Code.test atlas 8 (frame.build tiles) book 332 1 = true :=
  by decide +kernel
theorem assemble333 : Code.test atlas 8 (frame.build tiles) book 333 1 = true :=
  by decide +kernel
theorem assemble334 : Code.test atlas 8 (frame.build tiles) book 334 1 = true :=
  by decide +kernel
theorem assemble335 : Code.test atlas 8 (frame.build tiles) book 335 1 = true :=
  by decide +kernel
theorem assemble336 : Code.test atlas 8 (frame.build tiles) book 336 1 = true :=
  by decide +kernel
theorem assemble337 : Code.test atlas 8 (frame.build tiles) book 337 1 = true :=
  by decide +kernel
theorem assemble338 : Code.test atlas 8 (frame.build tiles) book 338 1 = true :=
  by decide +kernel
theorem assemble339 : Code.test atlas 8 (frame.build tiles) book 339 1 = true :=
  by decide +kernel
theorem assemble340 : Code.test atlas 8 (frame.build tiles) book 340 1 = true :=
  by decide +kernel
theorem assemble341 : Code.test atlas 8 (frame.build tiles) book 341 1 = true :=
  by decide +kernel
theorem assemble342 : Code.test atlas 8 (frame.build tiles) book 342 1 = true :=
  by decide +kernel
theorem assemble343 : Code.test atlas 8 (frame.build tiles) book 343 1 = true :=
  by decide +kernel
theorem assemble344 : Code.test atlas 8 (frame.build tiles) book 344 1 = true :=
  by decide +kernel
theorem assemble345 : Code.test atlas 8 (frame.build tiles) book 345 1 = true :=
  by decide +kernel
theorem assemble346 : Code.test atlas 8 (frame.build tiles) book 346 1 = true :=
  by decide +kernel
theorem assemble347 : Code.test atlas 8 (frame.build tiles) book 347 1 = true :=
  by decide +kernel
theorem assemble348 : Code.test atlas 8 (frame.build tiles) book 348 1 = true :=
  by decide +kernel
theorem assemble349 : Code.test atlas 8 (frame.build tiles) book 349 1 = true :=
  by decide +kernel
theorem assemble350 : Code.test atlas 8 (frame.build tiles) book 350 1 = true :=
  by decide +kernel
theorem assemble351 : Code.test atlas 8 (frame.build tiles) book 351 1 = true :=
  by decide +kernel
theorem assemble352 : Code.test atlas 8 (frame.build tiles) book 352 1 = true :=
  by decide +kernel
theorem assemble353 : Code.test atlas 8 (frame.build tiles) book 353 1 = true :=
  by decide +kernel
theorem assemble354 : Code.test atlas 8 (frame.build tiles) book 354 1 = true :=
  by decide +kernel
theorem assemble355 : Code.test atlas 8 (frame.build tiles) book 355 1 = true :=
  by decide +kernel
theorem assemble356 : Code.test atlas 8 (frame.build tiles) book 356 1 = true :=
  by decide +kernel
theorem assemble357 : Code.test atlas 8 (frame.build tiles) book 357 1 = true :=
  by decide +kernel
theorem assemble358 : Code.test atlas 8 (frame.build tiles) book 358 1 = true :=
  by decide +kernel
theorem assemble359 : Code.test atlas 8 (frame.build tiles) book 359 1 = true :=
  by decide +kernel
theorem assemble360 : Code.test atlas 8 (frame.build tiles) book 360 1 = true :=
  by decide +kernel
theorem assemble361 : Code.test atlas 8 (frame.build tiles) book 361 1 = true :=
  by decide +kernel
theorem assemble362 : Code.test atlas 8 (frame.build tiles) book 362 1 = true :=
  by decide +kernel
theorem assemble363 : Code.test atlas 8 (frame.build tiles) book 363 1 = true :=
  by decide +kernel
theorem assemble364 : Code.test atlas 8 (frame.build tiles) book 364 1 = true :=
  by decide +kernel
theorem assemble365 : Code.test atlas 8 (frame.build tiles) book 365 1 = true :=
  by decide +kernel
theorem assemble366 : Code.test atlas 8 (frame.build tiles) book 366 1 = true :=
  by decide +kernel
theorem assemble367 : Code.test atlas 8 (frame.build tiles) book 367 1 = true :=
  by decide +kernel
theorem assemble368 : Code.test atlas 8 (frame.build tiles) book 368 1 = true :=
  by decide +kernel
theorem assemble369 : Code.test atlas 8 (frame.build tiles) book 369 1 = true :=
  by decide +kernel
theorem assemble370 : Code.test atlas 8 (frame.build tiles) book 370 1 = true :=
  by decide +kernel
theorem assemble371 : Code.test atlas 8 (frame.build tiles) book 371 1 = true :=
  by decide +kernel
theorem assemble372 : Code.test atlas 8 (frame.build tiles) book 372 1 = true :=
  by decide +kernel
theorem assemble373 : Code.test atlas 8 (frame.build tiles) book 373 1 = true :=
  by decide +kernel
theorem assemble374 : Code.test atlas 8 (frame.build tiles) book 374 1 = true :=
  by decide +kernel
theorem assemble375 : Code.test atlas 8 (frame.build tiles) book 375 1 = true :=
  by decide +kernel
theorem assemble376 : Code.test atlas 8 (frame.build tiles) book 376 1 = true :=
  by decide +kernel
theorem assemble377 : Code.test atlas 8 (frame.build tiles) book 377 1 = true :=
  by decide +kernel
theorem assemble378 : Code.test atlas 8 (frame.build tiles) book 378 1 = true :=
  by decide +kernel
theorem assemble379 : Code.test atlas 8 (frame.build tiles) book 379 1 = true :=
  by decide +kernel
theorem assemble380 : Code.test atlas 8 (frame.build tiles) book 380 1 = true :=
  by decide +kernel
theorem assemble381 : Code.test atlas 8 (frame.build tiles) book 381 1 = true :=
  by decide +kernel
theorem assemble382 : Code.test atlas 8 (frame.build tiles) book 382 1 = true :=
  by decide +kernel
theorem assemble383 : Code.test atlas 8 (frame.build tiles) book 383 1 = true :=
  by decide +kernel
theorem assemble384 : Code.test atlas 8 (frame.build tiles) book 384 1 = true :=
  by decide +kernel
theorem assemble385 : Code.test atlas 8 (frame.build tiles) book 385 1 = true :=
  by decide +kernel
theorem assemble386 : Code.test atlas 8 (frame.build tiles) book 386 1 = true :=
  by decide +kernel
theorem assemble387 : Code.test atlas 8 (frame.build tiles) book 387 1 = true :=
  by decide +kernel
theorem assemble388 : Code.test atlas 8 (frame.build tiles) book 388 1 = true :=
  by decide +kernel
theorem assemble389 : Code.test atlas 8 (frame.build tiles) book 389 1 = true :=
  by decide +kernel
theorem assemble390 : Code.test atlas 8 (frame.build tiles) book 390 1 = true :=
  by decide +kernel
theorem assemble391 : Code.test atlas 8 (frame.build tiles) book 391 1 = true :=
  by decide +kernel
theorem assemble392 : Code.test atlas 8 (frame.build tiles) book 392 1 = true :=
  by decide +kernel
theorem assemble393 : Code.test atlas 8 (frame.build tiles) book 393 1 = true :=
  by decide +kernel
theorem assemble394 : Code.test atlas 8 (frame.build tiles) book 394 1 = true :=
  by decide +kernel
theorem assemble395 : Code.test atlas 8 (frame.build tiles) book 395 1 = true :=
  by decide +kernel
theorem assemble396 : Code.test atlas 8 (frame.build tiles) book 396 1 = true :=
  by decide +kernel
theorem assemble397 : Code.test atlas 8 (frame.build tiles) book 397 1 = true :=
  by decide +kernel
theorem assemble398 : Code.test atlas 8 (frame.build tiles) book 398 1 = true :=
  by decide +kernel
theorem assemble399 : Code.test atlas 8 (frame.build tiles) book 399 1 = true :=
  by decide +kernel
theorem assemble400 : Code.test atlas 8 (frame.build tiles) book 400 1 = true :=
  by decide +kernel
theorem assemble401 : Code.test atlas 8 (frame.build tiles) book 401 1 = true :=
  by decide +kernel
theorem assemble402 : Code.test atlas 8 (frame.build tiles) book 402 1 = true :=
  by decide +kernel
theorem assemble403 : Code.test atlas 8 (frame.build tiles) book 403 1 = true :=
  by decide +kernel
theorem assemble404 : Code.test atlas 8 (frame.build tiles) book 404 1 = true :=
  by decide +kernel
theorem assemble405 : Code.test atlas 8 (frame.build tiles) book 405 1 = true :=
  by decide +kernel
theorem assemble406 : Code.test atlas 8 (frame.build tiles) book 406 1 = true :=
  by decide +kernel
theorem assemble407 : Code.test atlas 8 (frame.build tiles) book 407 1 = true :=
  by decide +kernel
theorem assemble408 : Code.test atlas 8 (frame.build tiles) book 408 1 = true :=
  by decide +kernel
theorem assemble409 : Code.test atlas 8 (frame.build tiles) book 409 1 = true :=
  by decide +kernel
theorem assemble410 : Code.test atlas 8 (frame.build tiles) book 410 1 = true :=
  by decide +kernel
theorem assemble411 : Code.test atlas 8 (frame.build tiles) book 411 1 = true :=
  by decide +kernel
theorem assemble412 : Code.test atlas 8 (frame.build tiles) book 412 1 = true :=
  by decide +kernel
theorem assemble413 : Code.test atlas 8 (frame.build tiles) book 413 1 = true :=
  by decide +kernel
theorem assemble414 : Code.test atlas 8 (frame.build tiles) book 414 1 = true :=
  by decide +kernel
theorem assemble415 : Code.test atlas 8 (frame.build tiles) book 415 1 = true :=
  by decide +kernel
theorem assemble416 : Code.test atlas 8 (frame.build tiles) book 416 1 = true :=
  by decide +kernel
theorem assemble417 : Code.test atlas 8 (frame.build tiles) book 417 1 = true :=
  by decide +kernel
theorem assemble418 : Code.test atlas 8 (frame.build tiles) book 418 1 = true :=
  by decide +kernel
theorem assemble419 : Code.test atlas 8 (frame.build tiles) book 419 1 = true :=
  by decide +kernel
theorem assemble420 : Code.test atlas 8 (frame.build tiles) book 420 1 = true :=
  by decide +kernel
theorem assemble421 : Code.test atlas 8 (frame.build tiles) book 421 1 = true :=
  by decide +kernel
theorem assemble422 : Code.test atlas 8 (frame.build tiles) book 422 1 = true :=
  by decide +kernel
theorem assemble423 : Code.test atlas 8 (frame.build tiles) book 423 1 = true :=
  by decide +kernel
theorem assemble424 : Code.test atlas 8 (frame.build tiles) book 424 1 = true :=
  by decide +kernel
theorem assemble425 : Code.test atlas 8 (frame.build tiles) book 425 1 = true :=
  by decide +kernel
theorem assemble426 : Code.test atlas 8 (frame.build tiles) book 426 1 = true :=
  by decide +kernel
theorem assemble427 : Code.test atlas 8 (frame.build tiles) book 427 1 = true :=
  by decide +kernel
theorem assemble428 : Code.test atlas 8 (frame.build tiles) book 428 1 = true :=
  by decide +kernel
theorem assemble429 : Code.test atlas 8 (frame.build tiles) book 429 1 = true :=
  by decide +kernel
theorem assemble430 : Code.test atlas 8 (frame.build tiles) book 430 1 = true :=
  by decide +kernel
theorem assemble431 : Code.test atlas 8 (frame.build tiles) book 431 1 = true :=
  by decide +kernel
theorem assemble432 : Code.test atlas 8 (frame.build tiles) book 432 1 = true :=
  by decide +kernel

theorem block3 : Code.Part atlas 8 (frame.build tiles) book 324 433 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble324) (Code.parts
    (Code.certify assemble325)
    (Code.certify assemble326))) (Code.parts
    (Code.certify assemble327) (Code.parts
    (Code.certify assemble328)
    (Code.certify assemble329)))) (Code.parts (Code.parts
    (Code.certify assemble330) (Code.parts
    (Code.certify assemble331)
    (Code.certify assemble332))) (Code.parts (Code.parts
    (Code.certify assemble333)
    (Code.certify assemble334)) (Code.parts
    (Code.certify assemble335)
    (Code.certify assemble336))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble337) (Code.parts
    (Code.certify assemble338)
    (Code.certify assemble339))) (Code.parts (Code.parts
    (Code.certify assemble340)
    (Code.certify assemble341)) (Code.parts
    (Code.certify assemble342)
    (Code.certify assemble343)))) (Code.parts (Code.parts
    (Code.certify assemble344) (Code.parts
    (Code.certify assemble345)
    (Code.certify assemble346))) (Code.parts (Code.parts
    (Code.certify assemble347)
    (Code.certify assemble348)) (Code.parts
    (Code.certify assemble349)
    (Code.certify assemble350)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble351) (Code.parts
    (Code.certify assemble352)
    (Code.certify assemble353))) (Code.parts
    (Code.certify assemble354) (Code.parts
    (Code.certify assemble355)
    (Code.certify assemble356)))) (Code.parts (Code.parts
    (Code.certify assemble357) (Code.parts
    (Code.certify assemble358)
    (Code.certify assemble359))) (Code.parts (Code.parts
    (Code.certify assemble360)
    (Code.certify assemble361)) (Code.parts
    (Code.certify assemble362)
    (Code.certify assemble363))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble364) (Code.parts
    (Code.certify assemble365)
    (Code.certify assemble366))) (Code.parts (Code.parts
    (Code.certify assemble367)
    (Code.certify assemble368)) (Code.parts
    (Code.certify assemble369)
    (Code.certify assemble370)))) (Code.parts (Code.parts
    (Code.certify assemble371) (Code.parts
    (Code.certify assemble372)
    (Code.certify assemble373))) (Code.parts (Code.parts
    (Code.certify assemble374)
    (Code.certify assemble375)) (Code.parts
    (Code.certify assemble376)
    (Code.certify assemble377))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble378) (Code.parts
    (Code.certify assemble379)
    (Code.certify assemble380))) (Code.parts
    (Code.certify assemble381) (Code.parts
    (Code.certify assemble382)
    (Code.certify assemble383)))) (Code.parts (Code.parts
    (Code.certify assemble384) (Code.parts
    (Code.certify assemble385)
    (Code.certify assemble386))) (Code.parts (Code.parts
    (Code.certify assemble387)
    (Code.certify assemble388)) (Code.parts
    (Code.certify assemble389)
    (Code.certify assemble390))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble391) (Code.parts
    (Code.certify assemble392)
    (Code.certify assemble393))) (Code.parts (Code.parts
    (Code.certify assemble394)
    (Code.certify assemble395)) (Code.parts
    (Code.certify assemble396)
    (Code.certify assemble397)))) (Code.parts (Code.parts
    (Code.certify assemble398) (Code.parts
    (Code.certify assemble399)
    (Code.certify assemble400))) (Code.parts (Code.parts
    (Code.certify assemble401)
    (Code.certify assemble402)) (Code.parts
    (Code.certify assemble403)
    (Code.certify assemble404)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble405) (Code.parts
    (Code.certify assemble406)
    (Code.certify assemble407))) (Code.parts (Code.parts
    (Code.certify assemble408)
    (Code.certify assemble409)) (Code.parts
    (Code.certify assemble410)
    (Code.certify assemble411)))) (Code.parts (Code.parts
    (Code.certify assemble412) (Code.parts
    (Code.certify assemble413)
    (Code.certify assemble414))) (Code.parts (Code.parts
    (Code.certify assemble415)
    (Code.certify assemble416)) (Code.parts
    (Code.certify assemble417)
    (Code.certify assemble418))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble419) (Code.parts
    (Code.certify assemble420)
    (Code.certify assemble421))) (Code.parts (Code.parts
    (Code.certify assemble422)
    (Code.certify assemble423)) (Code.parts
    (Code.certify assemble424)
    (Code.certify assemble425)))) (Code.parts (Code.parts
    (Code.certify assemble426) (Code.parts
    (Code.certify assemble427)
    (Code.certify assemble428))) (Code.parts (Code.parts
    (Code.certify assemble429)
    (Code.certify assemble430)) (Code.parts
    (Code.certify assemble431)
    (Code.certify assemble432))))))))

end Tile.Patches.Square
end Nematic
