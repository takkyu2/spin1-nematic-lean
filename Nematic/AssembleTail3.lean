module

public import Nematic.AtlasTail
public import Nematic.FastRows

/-!
# Reconstruction of the tail rows 429 through 571
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble429 : Code.test atlas 4 (frame.build tiles) book 429 2 = true :=
  by decide +kernel
theorem assemble431 : Code.test atlas 4 (frame.build tiles) book 431 2 = true :=
  by decide +kernel
theorem assemble433 : Code.test atlas 4 (frame.build tiles) book 433 2 = true :=
  by decide +kernel
theorem assemble435 : Code.test atlas 4 (frame.build tiles) book 435 2 = true :=
  by decide +kernel
theorem assemble437 : Code.test atlas 4 (frame.build tiles) book 437 2 = true :=
  by decide +kernel
theorem assemble439 : Code.test atlas 4 (frame.build tiles) book 439 2 = true :=
  by decide +kernel
theorem assemble441 : Code.test atlas 4 (frame.build tiles) book 441 2 = true :=
  by decide +kernel
theorem assemble443 : Code.test atlas 4 (frame.build tiles) book 443 2 = true :=
  by decide +kernel
theorem assemble445 : Code.test atlas 4 (frame.build tiles) book 445 2 = true :=
  by decide +kernel
theorem assemble447 : Code.test atlas 4 (frame.build tiles) book 447 2 = true :=
  by decide +kernel
theorem assemble449 : Code.test atlas 4 (frame.build tiles) book 449 2 = true :=
  by decide +kernel
theorem assemble451 : Code.test atlas 4 (frame.build tiles) book 451 2 = true :=
  by decide +kernel
theorem assemble453 : Code.test atlas 4 (frame.build tiles) book 453 2 = true :=
  by decide +kernel
theorem assemble455 : Code.test atlas 4 (frame.build tiles) book 455 2 = true :=
  by decide +kernel
theorem assemble457 : Code.test atlas 4 (frame.build tiles) book 457 2 = true :=
  by decide +kernel
theorem assemble459 : Code.test atlas 4 (frame.build tiles) book 459 2 = true :=
  by decide +kernel
theorem assemble461 : Code.test atlas 4 (frame.build tiles) book 461 2 = true :=
  by decide +kernel
theorem assemble463 : Code.test atlas 4 (frame.build tiles) book 463 2 = true :=
  by decide +kernel
theorem assemble465 : Code.test atlas 4 (frame.build tiles) book 465 2 = true :=
  by decide +kernel
theorem assemble467 : Code.test atlas 4 (frame.build tiles) book 467 2 = true :=
  by decide +kernel
theorem assemble469 : Code.test atlas 4 (frame.build tiles) book 469 2 = true :=
  by decide +kernel
theorem assemble471 : Code.test atlas 4 (frame.build tiles) book 471 2 = true :=
  by decide +kernel
theorem assemble473 : Code.test atlas 4 (frame.build tiles) book 473 2 = true :=
  by decide +kernel
theorem assemble475 : Code.test atlas 4 (frame.build tiles) book 475 2 = true :=
  by decide +kernel
theorem assemble477 : Code.test atlas 4 (frame.build tiles) book 477 2 = true :=
  by decide +kernel
theorem assemble479 : Code.test atlas 4 (frame.build tiles) book 479 2 = true :=
  by decide +kernel
theorem assemble481 : Code.test atlas 4 (frame.build tiles) book 481 2 = true :=
  by decide +kernel
theorem assemble483 : Code.test atlas 4 (frame.build tiles) book 483 2 = true :=
  by decide +kernel
theorem assemble485 : Code.test atlas 4 (frame.build tiles) book 485 2 = true :=
  by decide +kernel
theorem assemble487 : Code.test atlas 4 (frame.build tiles) book 487 2 = true :=
  by decide +kernel
theorem assemble489 : Code.test atlas 4 (frame.build tiles) book 489 2 = true :=
  by decide +kernel
theorem assemble491 : Code.test atlas 4 (frame.build tiles) book 491 2 = true :=
  by decide +kernel
theorem assemble493 : Code.test atlas 4 (frame.build tiles) book 493 2 = true :=
  by decide +kernel
theorem assemble495 : Code.test atlas 4 (frame.build tiles) book 495 2 = true :=
  by decide +kernel
theorem assemble497 : Code.test atlas 4 (frame.build tiles) book 497 2 = true :=
  by decide +kernel
theorem assemble499 : Code.test atlas 4 (frame.build tiles) book 499 2 = true :=
  by decide +kernel
theorem assemble501 : Code.test atlas 4 (frame.build tiles) book 501 2 = true :=
  by decide +kernel
theorem assemble503 : Code.test atlas 4 (frame.build tiles) book 503 2 = true :=
  by decide +kernel
theorem assemble505 : Code.test atlas 4 (frame.build tiles) book 505 2 = true :=
  by decide +kernel
theorem assemble507 : Code.test atlas 4 (frame.build tiles) book 507 2 = true :=
  by decide +kernel
theorem assemble509 : Code.test atlas 4 (frame.build tiles) book 509 2 = true :=
  by decide +kernel
theorem assemble511 : Code.test atlas 4 (frame.build tiles) book 511 2 = true :=
  by decide +kernel
theorem assemble513 : Code.test atlas 4 (frame.build tiles) book 513 2 = true :=
  by decide +kernel
theorem assemble515 : Code.test atlas 4 (frame.build tiles) book 515 2 = true :=
  by decide +kernel
theorem assemble517 : Code.test atlas 4 (frame.build tiles) book 517 2 = true :=
  by decide +kernel
theorem assemble519 : Code.test atlas 4 (frame.build tiles) book 519 2 = true :=
  by decide +kernel
theorem assemble521 : Code.test atlas 4 (frame.build tiles) book 521 2 = true :=
  by decide +kernel
theorem assemble523 : Code.test atlas 4 (frame.build tiles) book 523 2 = true :=
  by decide +kernel
theorem assemble525 : Code.test atlas 4 (frame.build tiles) book 525 2 = true :=
  by decide +kernel
theorem assemble527 : Code.test atlas 4 (frame.build tiles) book 527 2 = true :=
  by decide +kernel
theorem assemble529 : Code.test atlas 4 (frame.build tiles) book 529 2 = true :=
  by decide +kernel
theorem assemble531 : Code.test atlas 4 (frame.build tiles) book 531 2 = true :=
  by decide +kernel
theorem assemble533 : Code.test atlas 4 (frame.build tiles) book 533 2 = true :=
  by decide +kernel
theorem assemble535 : Code.test atlas 4 (frame.build tiles) book 535 2 = true :=
  by decide +kernel
theorem assemble537 : Code.test atlas 4 (frame.build tiles) book 537 2 = true :=
  by decide +kernel
theorem assemble539 : Code.test atlas 4 (frame.build tiles) book 539 2 = true :=
  by decide +kernel
theorem assemble541 : Code.test atlas 4 (frame.build tiles) book 541 2 = true :=
  by decide +kernel
theorem assemble543 : Code.test atlas 4 (frame.build tiles) book 543 2 = true :=
  by decide +kernel
theorem assemble545 : Code.test atlas 4 (frame.build tiles) book 545 2 = true :=
  by decide +kernel
theorem assemble547 : Code.test atlas 4 (frame.build tiles) book 547 2 = true :=
  by decide +kernel
theorem assemble549 : Code.test atlas 4 (frame.build tiles) book 549 2 = true :=
  by decide +kernel
theorem assemble551 : Code.test atlas 4 (frame.build tiles) book 551 2 = true :=
  by decide +kernel
theorem assemble553 : Code.test atlas 4 (frame.build tiles) book 553 2 = true :=
  by decide +kernel
theorem assemble555 : Code.test atlas 4 (frame.build tiles) book 555 2 = true :=
  by decide +kernel
theorem assemble557 : Code.test atlas 4 (frame.build tiles) book 557 2 = true :=
  by decide +kernel
theorem assemble559 : Code.test atlas 4 (frame.build tiles) book 559 2 = true :=
  by decide +kernel
theorem assemble561 : Code.test atlas 4 (frame.build tiles) book 561 2 = true :=
  by decide +kernel
theorem assemble563 : Code.test atlas 4 (frame.build tiles) book 563 2 = true :=
  by decide +kernel
theorem assemble565 : Code.test atlas 4 (frame.build tiles) book 565 2 = true :=
  by decide +kernel
theorem assemble567 : Code.test atlas 4 (frame.build tiles) book 567 2 = true :=
  by decide +kernel
theorem assemble569 : Code.test atlas 4 (frame.build tiles) book 569 2 = true :=
  by decide +kernel
theorem assemble571 : Code.test atlas 4 (frame.build tiles) book 571 1 = true :=
  by decide +kernel

theorem block3 : Code.Part atlas 4 (frame.build tiles) book 429 572 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble429)
    (Code.certify assemble431)) (Code.parts
    (Code.certify assemble433)
    (Code.certify assemble435))) (Code.parts (Code.parts
    (Code.certify assemble437)
    (Code.certify assemble439)) (Code.parts
    (Code.certify assemble441) (Code.parts
    (Code.certify assemble443)
    (Code.certify assemble445))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble447)
    (Code.certify assemble449)) (Code.parts
    (Code.certify assemble451)
    (Code.certify assemble453))) (Code.parts (Code.parts
    (Code.certify assemble455)
    (Code.certify assemble457)) (Code.parts
    (Code.certify assemble459) (Code.parts
    (Code.certify assemble461)
    (Code.certify assemble463)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble465)
    (Code.certify assemble467)) (Code.parts
    (Code.certify assemble469)
    (Code.certify assemble471))) (Code.parts (Code.parts
    (Code.certify assemble473)
    (Code.certify assemble475)) (Code.parts
    (Code.certify assemble477) (Code.parts
    (Code.certify assemble479)
    (Code.certify assemble481))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble483)
    (Code.certify assemble485)) (Code.parts
    (Code.certify assemble487)
    (Code.certify assemble489))) (Code.parts (Code.parts
    (Code.certify assemble491)
    (Code.certify assemble493)) (Code.parts
    (Code.certify assemble495) (Code.parts
    (Code.certify assemble497)
    (Code.certify assemble499))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble501)
    (Code.certify assemble503)) (Code.parts
    (Code.certify assemble505)
    (Code.certify assemble507))) (Code.parts (Code.parts
    (Code.certify assemble509)
    (Code.certify assemble511)) (Code.parts
    (Code.certify assemble513) (Code.parts
    (Code.certify assemble515)
    (Code.certify assemble517))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble519)
    (Code.certify assemble521)) (Code.parts
    (Code.certify assemble523)
    (Code.certify assemble525))) (Code.parts (Code.parts
    (Code.certify assemble527)
    (Code.certify assemble529)) (Code.parts
    (Code.certify assemble531) (Code.parts
    (Code.certify assemble533)
    (Code.certify assemble535)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble537)
    (Code.certify assemble539)) (Code.parts
    (Code.certify assemble541)
    (Code.certify assemble543))) (Code.parts (Code.parts
    (Code.certify assemble545)
    (Code.certify assemble547)) (Code.parts
    (Code.certify assemble549) (Code.parts
    (Code.certify assemble551)
    (Code.certify assemble553))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble555)
    (Code.certify assemble557)) (Code.parts
    (Code.certify assemble559)
    (Code.certify assemble561))) (Code.parts (Code.parts
    (Code.certify assemble563)
    (Code.certify assemble565)) (Code.parts
    (Code.certify assemble567) (Code.parts
    (Code.certify assemble569)
    (Code.certify assemble571))))))))

end Tile.Patches.Tail
end Nematic
