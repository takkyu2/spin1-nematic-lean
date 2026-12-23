module

public import Nematic.ShortRow

/-!
# Four-site actions for rect
-/

@[expose] public section
noncomputable section
namespace Nematic.Tile.Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def rect0 : Block where
  ops := [
    ⟨183267740000,[(false,2,0),(false,3,1),(true,3,2)],30,true,true,true,(1,1)⟩,
    ⟨-1965704422611,[(false,3,2),(true,3,1),(false,1,0)],31,false,true,true,(1,1)⟩,
    ⟨1782436682611,[(false,3,1),(true,3,2),(false,2,0)],31,true,true,true,(1,1)⟩,
    ⟨183267740000,[(false,2,0),(false,3,2),(true,3,1)],34,false,true,true,(1,1)⟩,
    ⟨-183267740000,[(false,3,1),(true,3,2),(false,1,0)],35,true,true,true,(1,1)⟩,
    ⟨-183267740000,[(true,1,0),(false,3,2),(true,3,1)],50,false,true,true,(1,1)⟩,
    ⟨183267740000,[(false,0,1),(true,0,2),(true,2,3)],51,false,false,false,(0,0)⟩,
    ⟨-183267740000,[(true,1,0),(false,3,1),(true,3,2)],54,true,true,true,(1,1)⟩,
    ⟨73286082793,[(false,3,2),(true,3,1),(true,2,0)],55,false,true,true,(1,1)⟩,
    ⟨109981657207,[(false,3,1),(true,3,2),(true,1,0)],55,true,true,true,(1,1)⟩,
    ⟨183267740000,[(false,0,2),(false,0,1),(true,0,2)],24,false,false,false,(0,0)⟩,
    ⟨-3101642727452,[(false,0,1),(true,0,2),(false,0,2)],25,false,false,false,(0,0)⟩,
    ⟨-183267740000,[(false,2,0),(true,2,3),(false,2,0)],27,true,true,false,(0,1)⟩,
    ⟨-183267740000,[(true,0,1),(false,0,1),(true,0,2)],46,false,false,false,(0,0)⟩,
    ⟨-5900875065428,[(false,2,0)],2,true,true,true,(0,1)⟩,
    ⟨-2457255231525,[(true,2,0)],3,true,true,true,(0,1)⟩,
    ⟨4986851751885,[(true,3,0)],5,true,true,true,(1,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xf54430e02f58001 else
                0xf54430e02f58121) else
              (if s < 3 then
                0x108bcd7d65cda6d08bcd7d65cda38edcf1d4dc59224fd032c14168418fb87c0597fb614fd032c1416840d0444982fdc90047 else
                (if s < 4 then
                  0xf54430e02f58061 else
                  0xf54430e02f58181))) else
            (if s < 7 then
              (if s < 6 then
                0x108bcd7d65cda73019f01815b735b019f01815b734f019f01815b734308bcd7d65cda3ef0cbf139af0e2afb642a92bb1126f6ebeaec3ac71afb642a92bb110f0444982fdc900aa else
                0xffd5546436a06cffd5546436a038fd2dd7afdfe424fd2dd7afdfe414f54430e02f580cfd032c141684046) else
              (if s < 8 then
                0x1019f01815b737efe3652e2db2d73019f01815b734afe3652e2db2d3efd2dd7afdfe42af54430e02f581efd2dd7afdfe41b019f01815b7316fb642a92bb110a9 else
                (if s < 9 then
                  0x10360236478b89101b011b23c5c8500111030e0e98108bcd7d65cda7900199b6ae87775002aab9bc9607100111030e0e96101b011b23c5c5d00199b6ae87755003bbbccaa495100199b6ae8774d07043aea18f04500111030e0e940ee24748558523100199b6ae8772cfd2dd7afdfe428f8c6a83a408320fb753ac39bfa1cfb2f0db71484113 else
                  0xf54430e02f58021)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xf8b598095f9a24fd2dd7afdfe418f0cbf139af0e14fd2dd7afdfe40cfb87c0597fb6045 else
                0x108bcd7d65cda7efe3652e2db2d5afe3652e2db2d4f08bcd7d65cda4afe3652e2db2d42f6e332618acb27019f01815b731b08bcd7d65cda17019f01815b730e9) else
              (if s < 13 then
                0xffd5546436a06cffd5546436a038fd2dd7afdfe424fd2dd7afdfe414f54430e02f5808fd032c141684046 else
                (if s < 14 then
                  0x1019f01815b737efe3652e2db2d73019f01815b734afe3652e2db2d3ef8b598095f9a2afd2dd7afdfe426eb27a0996ed61b019f01815b7316fd2dd7afdfe40ef6ebeaec3ac70aa else
                  0x101b011b23c5c9108bcd7d65cda8500111030e0e980fe4fee4dc3a47900199b6ae87775002aab9bc9607100111030e0e961017455e592135d00199b6ae8775508bcd7d65cda5100199b6ae8774cfe0ba74711cd4500111030e0e940fd58834ba94430f55dcc4b17cf2d01b89cec43ea28fd3ee7e0c0cd2108bcd7d65cda1cfb753ac39bfa113))) else
            (if s < 17 then
              (if s < 16 then
                0xf54430e02f580e1 else
                0x100111030e0e99100111030e0e98500111030e0e97900111030e0e95d00111030e0e95100111030e0e944fb87c0597fb630fd3ee7e0c0cd28f0cbf139af0e20fd3ee7e0c0cd1cf8c6a83a408310b) else
              (if s < 18 then
                0x1019f01815b739308bcd7d65cda8b019f01815b7387019f01815b737afe3652e2db2d5f08bcd7d65cda56fe3652e2db2d52fe3652e2db2d46f54430e02f583308bcd7d65cda22a else
                (if s < 19 then
                  0xffd5546436a06cffd5546436a038f5e36fb93f7e24fd2dd7afdfe418f8b598095f9a14fd2dd7afdfe40cedcf1d4dc592047 else
                  0x1019f01815b737efe3652e2db2d73019f01815b734afe3652e2db2d3efd2dd7afdfe42afd2dd7afdfe41af6e332618acb16fb642a92bb110a8))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x108bcd7d65cda90fe4fee4dc3a48500111030e0e980fc9fdc9b87487900199b6ae87775002aab9bc9607100111030e0e9610a7574c2a0c45d00199b6ae8775500444706b1d75100199b6ae8774cfe4fee4dc3a44500111030e0e940fd58834ba9443100199b6ae8772d0172428f140628fd3ee7e0c0cd2101b89cec43ea1cfd2dd7afdfe4113 else
                0xfb87c0597fb62afd2dd7afdfe426f8b598095f9a1afd2dd7afdfe40ef0cbf139af0e0a5) else
              (if s < 23 then
                0x100199b6ae8779100199b6ae8778500199b6ae8777900199b6ae8775d00199b6ae8775100199b6ae8774500199b6ae87728f55dcc4b17cf1d00199b6ae877109 else
                (if s < 24 then
                  0x108bcd7d65cda96fe3652e2db2d92fe3652e2db2d86fe3652e2db2d7b08bcd7d65cda63019f01815b735f019f01815b7353019f01815b7346fe0108b68c322e9 else
                  0x1002aab9bc96091002aab9bc96085002aab9bc96079002aab9bc9605d002aab9bc96051002aab9bc96044fb87c0597fb630fd58834ba94428fb87c0597fb620fd58834ba9441cee247485585210b))) else
            (if s < 27 then
              (if s < 26 then
                0xf54430e02f58221 else
                0x108bcd7d65cda9cffd5546436a094ffd5546436a088ffd5546436a07d08bcd7d65cda68fe0108b68c32346) else
              (if s < 28 then
                0xf54430e02f58361 else
                (if s < 29 then
                  0x108bcd7d65cda6cf54430e02f584908bcd7d65cda38ffd5546436a024ffd5546436a018ffd5546436a00d08bcd7d65cda047 else
                  0xedf9c8e98ef25afd2dd7afdfe44efb87c0597fb64afd2dd7afdfe442fb87c0597fb63a5)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xf54430e02f583c1 else
                0x108bcd7d65cda73019f01815b735af6e332618acb4f019f01815b734308bcd7d65cda3efe3652e2db2d26fe3652e2db2d1afe3652e2db2d0f08bcd7d65cda0a9) else
              (if s < 33 then
                0x100111030e0e99100111030e0e98500111030e0e978f0cbf139af0e60fd3ee7e0c0cd5cf8c6a83a408350fd3ee7e0c0cd44fb87c0597fb64100111030e0e92900111030e0e91d00111030e0e910b else
                (if s < 34 then
                  0xfe3652e2db2d7f019f01815b7372fd2dd7afdfe45afb642a92bb114af54430e02f5843019f01815b733efd2dd7afdfe43afe3652e2db2d17019f01815b730a9 else
                  0x101b011b23c5c91017455e592138500111030e0e9810a7574c2a0c47900199b6ae87775002aab9bc96070fd3ee7e0c0cd60f55dcc4b17cf54fd2dd7afdfe45100199b6ae8774d08bcd7d65cda44fd3ee7e0c0cd41002aab9bc9603100199b6ae8772cfe4fee4dc3a42900111030e0e920fe0ba74711cd1d07043aea18f0112))) else
            (if s < 37 then
              (if s < 36 then
                0x1019f01815b7396fe3652e2db2d8aedf9c8e98ef267019f01815b7362fd2dd7afdfe45ef6ebeaec3ac756fd2dd7afdfe452f5e36fb93f7e47019f01815b732efe3652e2db2d22a else
                0xf54430e02f58381) else
              (if s < 38 then
                0x108bcd7d65cda7ef6ebeaec3ac75afb642a92bb114ef988c9100be84afb642a92bb1142fb87c0597fb63b019f01815b7327019f01815b731b08bcd7d65cda17019f01815b730ea else
                (if s < 39 then
                  0x100199b6ae8779100199b6ae8778500199b6ae87778f55dcc4b17cf5d00199b6ae8775100199b6ae8774500199b6ae8772900199b6ae8771d00199b6ae877109 else
                  0xfe3652e2db2d7f019f01815b7372fd2dd7afdfe45afb642a92bb114af6e332618acb3efd2dd7afdfe43afe3652e2db2d17019f01815b730a8)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1003bbbccaa499108bcd7d65cda8500111030e0e98100444706b1d77900199b6ae87775002aab9bc96070f8c6a83a408360fd2dd7afdfe45d00199b6ae87754f3e4786fcbb05100199b6ae8774cfd2dd7afdfe444f8c6a83a408341002aab9bc9603100199b6ae8772d00444706b1d72900111030e0e92108bcd7d65cda1d003bbbccaa49113 else
                0x1019f01815b7396fe3652e2db2d8afd2dd7afdfe466f6e332618acb62fb642a92bb1156fd2dd7afdfe447019f01815b732efe3652e2db2d228) else
              (if s < 43 then
                0x100199b6ae8779100199b6ae8778500199b6ae8777900199b6ae8775d00199b6ae87750f55dcc4b17cf4500199b6ae8772900199b6ae8771d00199b6ae877109 else
                (if s < 44 then
                  0x1019f01815b739308bcd7d65cda8b019f01815b7387019f01815b737afb87c0597fb666fb642a92bb115ef988c9100be856fb642a92bb1152f6ebeaec3ac74708bcd7d65cda22a else
                  0xf54430e02f58681))) else
            (if s < 47 then
              (if s < 46 then
                0xfe3652e2db2d7f019f01815b7372f5e36fb93f7e5afd2dd7afdfe44ef6ebeaec3ac74afd2dd7afdfe443019f01815b733eedf9c8e98ef23afe3652e2db2d17019f01815b730aa else
                0x107043aea18f090fe0ba74711cd8500111030e0e980fe4fee4dc3a47900199b6ae87775002aab9bc96070fd3ee7e0c0cd6108bcd7d65cda5d00199b6ae87754fd2dd7afdfe450f55dcc4b17cf4cfd3ee7e0c0cd41002aab9bc9603100199b6ae8772d0a7574c2a0c42900111030e0e921017455e592131d01b011b23c5c112) else
              (if s < 48 then
                0x1019f01815b7396fe3652e2db2d8afd2dd7afdfe467019f01815b7362f54430e02f585efb642a92bb1156fd2dd7afdfe447019f01815b732efe3652e2db2d229 else
                (if s < 49 then
                  0x100111030e0e99100111030e0e98500111030e0e978fb87c0597fb660fd3ee7e0c0cd5cf8c6a83a408350fd3ee7e0c0cd44f0cbf139af0e4100111030e0e92900111030e0e91d00111030e0e910b else
                  0x108bcd7d65cda96fe3652e2db2d92fe3652e2db2d86fe3652e2db2d7b08bcd7d65cda63019f01815b735ef6e332618acb53019f01815b734708bcd7d65cda2e9)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xf54430e02f58641 else
                0xfb87c0597fb666fd2dd7afdfe45efb87c0597fb656fd2dd7afdfe452edf9c8e98ef2465) else
              (if s < 53 then
                0x108bcd7d65cda9cffd5546436a094ffd5546436a088ffd5546436a07d08bcd7d65cda68f54430e02f585908bcd7d65cda347 else
                (if s < 54 then
                  0xf54430e02f586a1 else
                  0xfe0108b68c326d08bcd7d65cda38ffd5546436a024ffd5546436a018ffd5546436a00d08bcd7d65cda046))) else
            (if s < 57 then
              (if s < 56 then
                0xf54430e02f587e1 else
                0xee247485585290fd58834ba94484fb87c0597fb680fd58834ba94478fb87c0597fb671002aab9bc9605d002aab9bc96051002aab9bc96045002aab9bc96029002aab9bc9601d002aab9bc96010b) else
              (if s < 58 then
                0xfe0108b68c3273019f01815b735b019f01815b734f019f01815b734308bcd7d65cda3efe3652e2db2d26fe3652e2db2d1afe3652e2db2d0f08bcd7d65cda0a9 else
                (if s < 59 then
                  0x100199b6ae87790f55dcc4b17cf8500199b6ae8777900199b6ae8775d00199b6ae8775100199b6ae8774500199b6ae8772900199b6ae8771d00199b6ae877109 else
                  0xf0cbf139af0e96fd2dd7afdfe492f8b598095f9a86fd2dd7afdfe47afb87c0597fb6765))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfd2dd7afdfe49101b89cec43ea84fd3ee7e0c0cd810172428f14067900199b6ae87774fd58834ba9447100111030e0e960fe4fee4dc3a45d00199b6ae8775500444706b1d75100199b6ae8774d0a7574c2a0c44500111030e0e941002aab9bc9603100199b6ae8772cfc9fdc9b87482900111030e0e920fe4fee4dc3a41d08bcd7d65cda113 else
                0xfb642a92bb1196f6e332618acb8afd2dd7afdfe486fd2dd7afdfe476fe3652e2db2d63019f01815b7356fe3652e2db2d2f019f01815b73228) else
              (if s < 63 then
                0xedcf1d4dc5929cfd2dd7afdfe494f8b598095f9a8cfd2dd7afdfe488f5e36fb93f7e7cffd5546436a068ffd5546436a0347 else
                (if s < 64 then
                  0x108bcd7d65cda7ef54430e02f586efe3652e2db2d5afe3652e2db2d4f08bcd7d65cda4afe3652e2db2d43019f01815b7327019f01815b731b08bcd7d65cda17019f01815b730ea else
                  0xf8c6a83a408390fd3ee7e0c0cd84f0cbf139af0e80fd3ee7e0c0cd78fb87c0597fb67100111030e0e95d00111030e0e95100111030e0e94500111030e0e92900111030e0e91d00111030e0e910b))) else
            (if s < 67 then
              (if s < 66 then
                0xf54430e02f58921 else
                0xfb753ac39bfa9108bcd7d65cda84fd3ee7e0c0cd8101b89cec43ea78f55dcc4b17cf74fd58834ba9447100111030e0e960fe0ba74711cd5d00199b6ae8775508bcd7d65cda5100199b6ae8774d017455e592134500111030e0e941002aab9bc9603100199b6ae8772cfe4fee4dc3a42900111030e0e92108bcd7d65cda1d01b011b23c5c113) else
              (if s < 68 then
                0xf6ebeaec3ac796fd2dd7afdfe493019f01815b738aeb27a0996ed686fd2dd7afdfe47af8b598095f9a76fe3652e2db2d63019f01815b7356fe3652e2db2d2f019f01815b7322a else
                (if s < 69 then
                  0xfd032c1416849cf54430e02f5898fd2dd7afdfe48cfd2dd7afdfe47cffd5546436a068ffd5546436a0346 else
                  0x1019f01815b739308bcd7d65cda8b019f01815b7386f6e332618acb7afe3652e2db2d5f08bcd7d65cda56fe3652e2db2d52fe3652e2db2d4708bcd7d65cda229)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfb87c0597fb69cfd2dd7afdfe494f0cbf139af0e8cfd2dd7afdfe488f8b598095f9a7c5 else
                0xf54430e02f589e1) else
              (if s < 73 then
                0xfb2f0db7148490fb753ac39bfa84f8c6a83a408380fd2dd7afdfe47900199b6ae87774ee24748558527100111030e0e96107043aea18f05d00199b6ae87755003bbbccaa495100199b6ae8774d01b011b23c5c4500111030e0e941002aab9bc9603100199b6ae8772d08bcd7d65cda2900111030e0e92101b011b23c5c1d0360236478b8113 else
                (if s < 74 then
                  0xfb642a92bb1197019f01815b738afd2dd7afdfe486f54430e02f5882fd2dd7afdfe476fe3652e2db2d63019f01815b7356fe3652e2db2d2f019f01815b73229 else
                  0xfd032c1416849cf54430e02f5894fd2dd7afdfe48cfd2dd7afdfe47cffd5546436a068ffd5546436a0346))) else
            (if s < 78 then
              (if s < 76 then
                0x10444982fdc9096fb642a92bb1192f6ebeaec3ac786fb642a92bb117af0cbf139af0e7708bcd7d65cda63019f01815b735f019f01815b7353019f01815b734708bcd7d65cda2ea else
                (if s < 77 then
                  0xf54430e02f58881 else
                  0xf54430e02f589a1)) else
              (if s < 79 then
                0x10444982fdc909cfd032c14168494fb87c0597fb68cfd032c14168488edcf1d4dc5927d08bcd7d65cda6908bcd7d65cda347 else
                (if s < 80 then
                  0xf54430e02f588e1 else
                  0xf54430e02f58a01)))))))

theorem rect0_valid : rect0.valid = true := by decide +kernel

def rect1 : Block where
  ops := [
    ⟨-746883289528,[(false,0,1),(false,1,2),(true,1,3)],18,false,false,false,(1,0)⟩,
    ⟨289862088742,[(false,1,2),(true,1,3),(false,0,1)],19,false,false,false,(1,0)⟩,
    ⟨1500300405018,[(false,2,1),(false,1,3),(true,1,0)],22,true,false,true,(1,0)⟩,
    ⟨2158506398603,[(false,1,3),(true,1,2),(false,0,1)],23,true,false,false,(1,0)⟩,
    ⟨1815357993,[(true,0,1),(false,1,2),(true,1,3)],38,false,false,false,(1,0)⟩,
    ⟨-990183724597,[(false,1,0),(true,1,3),(true,2,1)],39,false,true,false,(1,0)⟩,
    ⟨-34782960790,[(true,0,1),(false,1,3),(true,1,2)],42,true,false,false,(1,0)⟩,
    ⟨674508796434,[(false,1,3),(true,1,2),(true,0,1)],43,true,false,false,(1,0)⟩,
    ⟨1655378111824,[(false,3,1),(false,1,2),(true,1,0)],66,false,false,true,(1,0)⟩,
    ⟨-158116980000,[(false,1,0),(true,1,2),(false,3,1)],67,false,true,true,(1,0)⟩,
    ⟨158116980000,[(false,1,3),(false,1,2),(true,1,0)],68,false,false,false,(1,0)⟩,
    ⟨-158116980000,[(false,1,0),(true,1,2),(false,1,3)],69,false,true,false,(1,0)⟩,
    ⟨-158116980000,[(true,3,1),(false,1,2),(true,1,0)],86,false,false,true,(1,0)⟩,
    ⟨-428422211309,[(false,1,0),(true,1,2),(true,3,1)],87,false,true,true,(1,0)⟩,
    ⟨-158116980000,[(true,1,3),(false,1,2),(true,1,0)],88,false,false,false,(1,0)⟩,
    ⟨158116980000,[(false,1,0),(true,1,2),(true,1,3)],89,false,true,false,(1,0)⟩,
    ⟨-158116980000,[(true,0,1),(false,1,2),(true,1,0)],84,false,false,true,(1,0)⟩,
    ⟨158116980000,[(false,1,2),(true,1,0),(true,1,2)],91,false,false,true,(1,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x0 else
                0x0) else
              (if s < 3 then
                0x103abda675ad06d028d78fa738348ffc1108d7e333d015d50df691a390371faaa94de24ff3e44f50eeb1901a63cbb12701501b94219be680d02b9ec97314a0905bd7a31acd404a else
                (if s < 4 then
                  0x0 else
                  0x101fa5cbadb2c6d009d0bdb721249015d50df691a390243489684822501a63cbb127014ffb65efcb5c00cffb65efcb5c00902b9ec97314a048))) else
            (if s < 7 then
              (if s < 6 then
                0x101b17dac7fa46f01f06d1f01714b01a63cbb12704301674d4890a33f01a63cbb12703b012eb214105c27015d50df691a1f009b95d478051b015d50df691a16feff55828d1e0ea else
                0x10065eb77b33f6cffef2624e05a490076c552d2e539017b43ef161d25018c1dca35c314ffb65efcb5c00cffb65efcb5c00901b94219be68048) else
              (if s < 8 then
                0xfe6b8ebcd81372ff521a496e484eff19747369cb3eff37fb58919b2affe5e10f23531afeff55828d1e0a6 else
                (if s < 9 then
                  0xffc07d6eedd6790154eeb215c37503066c5e956770ff00cc40719b54ffaeb1f7035351019f1f1604c44cff19747369cb44ffc1108d7e33410043fe2efe0831010c02d66c6d2d023ab4ea7cc928ffe5e10f235320ff3e44f50eeb1cfdfeab051a3c10e else
                  0x0)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1016e008c077e6d01aceffe894b48ffc1108d7e333d01d1c0802e6b250024d081a52019018c1dca35c30d01a63cbb12700901a63cbb1270048 else
                0x101a0cdffe14073009d0bdb72126f00bfb12e7c3b5aff5cf193e1f14f0243489684824b0076c552d2e54302baa1bed2343f03038d9a7b8a3b00437d2078262b009d0bdb721226ffb65efcb5c01effb65efcb5c01affb65efcb5c017015d50df691a0ae) else
              (if s < 13 then
                0xff19747369cb6cff19747369cb390024d081a520250024d081a52014ff3e44f50eeb045 else
                (if s < 14 then
                  0x10076c552d2e573020b0c6779906f01a63cbb12705b03f038950dcd4b01a63cbb12704301de129b63883f034c797624e03b0024d081a5202b026ecc5ba07d26ffb65efcb5c01effb65efcb5c016ffe5e10f23530f009b95d478050ad else
                  0xff115b398d3579003b63e69b9074fff7e6c6236a70ff19747369cb5d015537a58c845500b229396e7551015537a58c844cfe32e8e6d39645001cb747c88a31003b63e69b902cfff7e6c6236a290024d081a52020ff3e44f50eeb10d))) else
            (if s < 17 then
              (if s < 16 then
                0x1015d50df691a72ffef2624e05a6f01674d4890a35b0156736d70fd4b015d50df691a3f01674d4890a33affef2624e05a26ffb65efcb5c01effb65efcb5c01affb65efcb5c017015d50df691a0ab else
                0x1015d07ebf2597900af223560a17502cb0877f9d770ffc1108d7e3360ffb6cb30dfe954fec9f607cc64510163bb2f69344cff82211afc6640ffb6cb30dfe930ff08e57a4e312d01888bb10e54290024d081a5201cffe5e10f235310d) else
              (if s < 18 then
                0xff521a496e487b00437d20782677011e616ce74d67015d50df691a630076c552d2e55eff132ad6ec7b56ff5cf193e1f152feda8500e7fe46ff521a496e483300437d2078262ea else
                (if s < 19 then
                  0x1001d0c6957b76d01aceffe894b48ff132ad6ec7b3cff5cf193e1f13903a381005cd6250024d081a5201901d1c0802e6b15017b43ef161d0d024348968482090371faaa94de04a else
                  0xff521a496e487eff5cf193e1f172ff521a496e484eff5cf193e1f13f01d1c0802e6b2affef2624e05a1f026ecc5ba07d1b009d0bdb721217012eb214105c0a9))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xffc07d6eedd690ff115b398d3585015d07ebf2598101645272dcea79015537a58c8475034f4b6cf0ef70ff08e57a4e3160fff7e6c6236a5d003b63e69b9054ffa698bd26bd510094f2a1957c4d00b229396e7544ffb6cb30dfe941016974b93ffe31004b519e4b3c2d00e0443fe0b82901888bb10e5420fff7e6c6236a1d023ab4ea7cc9113 else
                0x100437d2078267f00c01ad575c66f01aceffe894b5b039d5d1d8abc4b024348968482430156736d70fd3f03f038950dcd3b01d1c0802e6b270024d081a5201b00437d20782616ff37fb58919b0eb) else
              (if s < 23 then
                0x10154eeb215c391003b63e69b908500af223560a181015537a58c847901fa13c7646b710163bb2f693460fff7e6c6236a5d009d0bdb721255018e453ae51e51013a17b6e4244d015537a58c84450163bb2f693440ff6d2a2d95a930ffb65efcb5c02d004b519e4b3c28ff08e57a4e3121003b63e69b901d010c02d66c6d112 else
                (if s < 24 then
                  0xfe6b8ebcd8139301a0cdffe1408b0076c552d2e587015d50df691a82ff5cf193e1f17b0249fbd9fb5d66ffef2624e05a63009d0bdb72125f0233ea3f79975701aceffe894b46ff959769e66e3300437d20782622c else
                  0x103066c5e956790fff7e6c6236a8502cb0877f9d781034f4b6cf0ef7901fa13c7646b7505745d39b46270ffb6cb30dfe961003b63e69b905cffb6cb30dfe954ff657d27e33c510152e154498e4d015537a58c8444fec9f607cc6440ff23f55e759230ff6d2a2d95a92d016974b93ffe28ffb6cb30dfe921001cb747c88a1d0043fe2efe08113))) else
            (if s < 27 then
              (if s < 26 then
                0x101b17dac7fa497009d0bdb72128b020b0c67799086ffef2624e05a8300c01ad575c67700437d20782662fea43492dc9052ff959769e66e2eff521a496e48229 else
                0x103abda675ad09d01fa5cbadb2c990065eb77b33f95016e008c077e8cff19747369cb89001d0c6957b77d00437d20782668ff521a496e4864ff959769e66e58ff2b2ed3ccdc34a) else
              (if s < 28 then
                0x0 else
                (if s < 29 then
                  0x100437d2078266d00437d20782648ff5cf193e1f124ff19747369cb190076c552d2e50d015d50df691a09015d50df691a047 else
                  0x1011e616ce74d7f0249fbd9fb5d730024d081a5205b022fdce91eb04f015d50df691a4affdb2f7e5ae042ffb65efcb5c03effb65efcb5c03b03f038950dcd2b01674d4890a31f034c797624e01b03038d9a7b8a1701a63cbb12700ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xff521a496e486cff521a496e4848ff132ad6ec7b24ffc1108d7e3314ffc1108d7e33045 else
                0x1015d50df691a7effef2624e05a7300437d2078266effef2624e05a4f01a0cdffe1404affb65efcb5c042ffb65efcb5c03effb65efcb5c03b0156736d70fd2aff5cf193e1f127015d50df691a1f01de129b63881b02baa1bed23416ff19747369cb0f01674d4890a30af) else
              (if s < 33 then
                0xffc1108d7e3380ff08e57a4e31790163bb2f693474ffb6cb30dfe9710024d081a5205d00af223560a15502efd8f99ef751015d07ebf2594d0024d081a52044fec9f607cc64310163bb2f69342cffb6cb30dfe928ff82211afc6620ffc1108d7e3310e else
                (if s < 34 then
                  0x10076c552d2e57f009d0bdb7212730024d081a5205b009d0bdb72124f009b95d478054affb65efcb5c042ffb65efcb5c03effdb2f7e5ae03b0243489684822b01a63cbb12701b0076c552d2e51701a63cbb12700ac else
                  0xff19747369cb84fff7e6c6236a78fff7e6c6236a75003b63e69b90710024d081a52060fff7e6c6236a54ff362bbb325551003b63e69b904d0024d081a52041015537a58c8431015537a58c842d00b229396e7528fe32e8e6d3961cff19747369cb10e))) else
            (if s < 37 then
              (if s < 36 then
                0x100bfb12e7c3b8b01a63cbb12708701674d4890a38301aceffe894b770024d081a520670024d081a5205eff3e44f50eeb570192d10dac9e530049a1034a404701aceffe894b2efeda8500e7fe22b else
                0xff959769e66e6cff521a496e483d00437d2078263901aceffe894b2501aceffe894b14ffef2624e05a0d009d0bdb721209028d78fa7383048) else
              (if s < 38 then
                0xff132ad6ec7b7f0233ea3f799772ff3e44f50eeb5b0041dceafcd74f009b95d478054301a0cdffe1403f015d50df691a3b039d5d1d8abc2b0156736d70fd1f03f038950dcd1b0243489684821701f06d1f01710ac else
                (if s < 39 then
                  0xff00cc40719b91015537a58c8484ffb6cb30dfe981003b63e69b9079009d0bdb721274ffb6cb30dfe97100af223560a160fff7e6c6236a5cffb65efcb5c0550305aa69a6af50ffb65efcb5c04d003b63e69b9045015d07ebf259410152e154498e31013a17b6e4242d0094f2a1957c290163bb2f693421015537a58c841d019f1f1604c4113 else
                  0xff5cf193e1f17efea43492dc906f0192d10dac9e5b0041dceafcd74b009d0bdb721242ffef2624e05a3f022fdce91eb03aff521a496e4826ff5cf193e1f116ff521a496e480ea)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffaeb1f703539100b229396e7584fec9f607cc6480ffa698bd26bd79018e453ae51e74ff657d27e33c7102efd8f99ef760ff362bbb32555d0305aa69a6af5506d8afac914c510305aa69a6af4cff362bbb32554502efd8f99ef740ff657d27e33c31018e453ae51e2cffa698bd26bd28fec9f607cc642100b229396e751cffaeb1f70353113 else
                0xff521a496e4892ff5cf193e1f18aff521a496e487b022fdce91eb066ffef2624e05a63009d0bdb72125f0041dceafcd7570192d10dac9e46fea43492dc9032ff5cf193e1f122a) else
              (if s < 43 then
                0x1019f1f1604c491015537a58c84850163bb2f6934810094f2a1957c79013a17b6e424750152e154498e71015d07ebf25961003b63e69b905cffb65efcb5c0550305aa69a6af50ffb65efcb5c04cfff7e6c6236a4500af223560a140ffb6cb30dfe931009d0bdb72122d003b63e69b9028ffb6cb30dfe921015537a58c841cff00cc40719b113 else
                (if s < 44 then
                  0x101f06d1f0171970243489684828b03f038950dcd870156736d70fd83039d5d1d8abc77015d50df691a6701a0cdffe14063009b95d478055f0041dceafcd752ff3e44f50eeb470233ea3f79972eff132ad6ec7b22c else
                  0x1028d78fa73839d009d0bdb721298ffef2624e05a9501aceffe894b8d01aceffe894b7d00437d20782668ff521a496e4864ff959769e66e348))) else
            (if s < 47 then
              (if s < 46 then
                0xfeda8500e7fe7f01aceffe894b730049a1034a405b0192d10dac9e4eff3e44f50eeb4b0024d081a520430024d081a5203b01aceffe894b2b01674d4890a31f01a63cbb12701b00bfb12e7c3b16b else
                0xff19747369cb90fe32e8e6d3968500b229396e7579015537a58c8475015537a58c84710024d081a52061003b63e69b9054ff362bbb325550fff7e6c6236a4d0024d081a52041003b63e69b9030fff7e6c6236a2cfff7e6c6236a28ff19747369cb1ce) else
              (if s < 48 then
                0x101a63cbb1270970076c552d2e58b01a63cbb12708702434896848276ffdb2f7e5ae066ffb65efcb5c062ffb65efcb5c05f009b95d4780557009d0bdb7212530024d081a52047009d0bdb72122f0076c552d2e522c else
                (if s < 49 then
                  0xffc1108d7e3390ff82211afc6680ffb6cb30dfe9790163bb2f693474fec9f607cc64710024d081a5205d015d07ebf2595502efd8f99ef75100af223560a14d0024d081a52044ffb6cb30dfe9310163bb2f69342cff08e57a4e3128ffc1108d7e3320e else
                  0x101674d4890a396ff19747369cb9302baa1bed2348b01de129b638887015d50df691a82ff5cf193e1f17b0156736d70fd76ffb65efcb5c066ffb65efcb5c062ffb65efcb5c05f01a0cdffe14056ffef2624e05a5300437d20782632ffef2624e05a2f015d50df691a22f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffc1108d7e339cffc1108d7e338cff132ad6ec7b7cff521a496e4858ff521a496e48345 else
                0x101a63cbb12709703038d9a7b8a8b034c797624e08701674d4890a38303f038950dcd76ffb65efcb5c066ffb65efcb5c062ffdb2f7e5ae05f015d50df691a57022fdce91eb0530024d081a520470249fbd9fb5d2f011e616ce74d22d) else
              (if s < 53 then
                0x1015d50df691a9d015d50df691a990076c552d2e594ff19747369cb88ff5cf193e1f17d00437d2078265900437d207826347 else
                (if s < 54 then
                  0x0 else
                  0xff2b2ed3ccdc6cff959769e66e48ff521a496e483d00437d20782639001d0c6957b724ff19747369cb19016e008c077e150065eb77b33f0d01fa5cbadb2c0903abda675ad004a))) else
            (if s < 57 then
              (if s < 56 then
                0xff521a496e487eff959769e66e72fea43492dc904f00437d2078263f00c01ad575c62affef2624e05a1f020b0c6779901b009d0bdb72121701b17dac7fa40a9 else
                0x10043fe2efe0891001cb747c88a84ffb6cb30dfe981016974b93ffe78ff6d2a2d95a974ff23f55e759270fec9f607cc6461015537a58c845d0152e154498e54ff657d27e33c50ffb6cb30dfe94d003b63e69b9044ffb6cb30dfe94105745d39b4623101fa13c7646b2d034f4b6cf0ef2902cb0877f9d720fff7e6c6236a1d03066c5e9567113) else
              (if s < 58 then
                0x100437d2078267eff959769e66e6f01aceffe894b5b0233ea3f79974b009d0bdb721242ffef2624e05a3f0249fbd9fb5d3aff5cf193e1f127015d50df691a1f0076c552d2e51b01a0cdffe14016fe6b8ebcd8130ec else
                (if s < 59 then
                  0x1010c02d66c6d91003b63e69b9084ff08e57a4e3181004b519e4b3c78ffb65efcb5c074ff6d2a2d95a9710163bb2f693461015537a58c845d013a17b6e42455018e453ae51e51009d0bdb72124cfff7e6c6236a450163bb2f69344101fa13c7646b31015537a58c842900af223560a121003b63e69b901d0154eeb215c3112 else
                  0xff37fb58919b9300437d2078268b0024d081a5208701d1c0802e6b7b03f038950dcd670156736d70fd630243489684825f039d5d1d8abc5701aceffe894b4700c01ad575c63300437d20782622b))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1023ab4ea7cc990fff7e6c6236a8501888bb10e548100e0443fe0b879004b519e4b3c75016974b93ffe70ffb6cb30dfe96100b229396e755d0094f2a1957c54ffa698bd26bd51003b63e69b904cfff7e6c6236a44ff08e57a4e3141034f4b6cf0ef31015537a58c842d01645272dcea29015d07ebf25920ff115b398d351cffc07d6eedd6113 else
                0x1012eb214105c97009d0bdb72128b026ecc5ba07d86ffef2624e05a8301d1c0802e6b76ff5cf193e1f162ff521a496e4852ff5cf193e1f12eff521a496e48229) else
              (if s < 63 then
                0x10371faaa94de9d02434896848299017b43ef161d9501d1c0802e6b8d0024d081a5208903a381005cd67cff5cf193e1f168ff132ad6ec7b6501aceffe894b59001d0c6957b734a else
                (if s < 64 then
                  0x100437d20782672ff521a496e486efeda8500e7fe5aff5cf193e1f14eff132ad6ec7b4b0076c552d2e543015d50df691a3f011e616ce74d3b00437d2078262aff521a496e4826a else
                  0xffe5e10f2353910024d081a5208501888bb10e5478ff08e57a4e3174ffb6cb30dfe970ff82211afc66610163bb2f693454fec9f607cc6450ffb6cb30dfe94cffc1108d7e334102cb0877f9d73100af223560a12d015d07ebf25928d))) else
            (if s < 67 then
              (if s < 66 then
                0x1015d50df691a96ffb65efcb5c08affb65efcb5c086ffb65efcb5c082ffef2624e05a7b01674d4890a367015d50df691a630156736d70fd5701674d4890a346ffef2624e05a33015d50df691a2eb else
                0xff3e44f50eeb910024d081a52080fff7e6c6236a79003b63e69b9075001cb747c88a70fe32e8e6d3965d015537a58c845500b229396e7551015537a58c844cff19747369cb44fff7e6c6236a31003b63e69b902cff115b398d3528d) else
              (if s < 68 then
                0x1009b95d4780596ffe5e10f235392ffb65efcb5c08affb65efcb5c083026ecc5ba07d7b0024d081a52077034c797624e06701de129b63886301a63cbb12705f03f038950dcd5701a63cbb127047020b0c677990330076c552d2e52ed else
                (if s < 69 then
                  0xff3e44f50eeb9d0024d081a5208d0024d081a5207cff19747369cb68ff19747369cb345 else
                  0x1015d50df691a96ffb65efcb5c08affb65efcb5c086ffb65efcb5c083009d0bdb72127b00437d2078267703038d9a7b8a6702baa1bed234630076c552d2e55f02434896848256ff5cf193e1f15300bfb12e7c3b47009d0bdb72123301a0cdffe1402ee)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x101a63cbb12709d01a63cbb127099018c1dca35c3950024d081a5208901d1c0802e6b7cffc1108d7e336501aceffe894b59016e008c077e348 else
                0x0) else
              (if s < 73 then
                0xfdfeab051a3c90ff3e44f50eeb84ffe5e10f235381023ab4ea7cc979010c02d66c6d750043fe2efe0870ffc1108d7e3360ff19747369cb5d019f1f1604c454ffaeb1f7035350ff00cc40719b4d03066c5e9567310154eeb215c32cffc07d6eedd628e else
                (if s < 74 then
                  0xfeff55828d1e96ffe5e10f235386ff37fb58919b76ff19747369cb62ff521a496e4852fe6b8ebcd8132e6 else
                  0x101b94219be689cffb65efcb5c098ffb65efcb5c095018c1dca35c38d017b43ef161d7d0076c552d2e568ffef2624e05a590065eb77b33f348))) else
            (if s < 78 then
              (if s < 76 then
                0xfeff55828d1e93015d50df691a8b009b95d4780587015d50df691a83012eb214105c7b01a63cbb12706701674d4890a36301a63cbb12705f01f06d1f01715701b17dac7fa432a else
                (if s < 77 then
                  0x102b9ec97314a9cffb65efcb5c098ffb65efcb5c09501a63cbb12708d0243489684827d015d50df691a69009d0bdb72125901fa5cbadb2c348 else
                  0x0)) else
              (if s < 79 then
                0x105bd7a31acd49d02b9ec97314a9901b94219be689501a63cbb12708cff3e44f50eeb890371faaa94de7d015d50df691a68ffc1108d7e3365028d78fa73835903abda675ad034a else
                (if s < 80 then
                  0x0 else
                  0x0)))))))

theorem rect1_valid : rect1.valid = true := by decide +kernel

def rect2 : Block where
  ops := [
    ⟨-3572232345054,[(false,2,3),(true,2,1),(false,1,0)],29,true,false,true,(2,0)⟩,
    ⟨5309405666323,[(false,2,1),(true,2,3),(false,1,0)],37,false,true,false,(2,0)⟩,
    ⟨-182145330733,[(true,1,0),(false,2,3),(true,2,1)],48,true,false,true,(2,0)⟩,
    ⟨-1206921803911,[(false,2,3),(true,2,1),(true,1,0)],49,true,false,true,(2,0)⟩,
    ⟨588119620546,[(true,1,0),(false,2,1),(true,2,3)],56,false,true,false,(2,0)⟩,
    ⟨-37615553685,[(false,2,1),(true,2,3),(true,1,0)],57,false,true,false,(2,0)⟩,
    ⟨-158116980000,[(false,1,0),(true,1,2),(false,3,2)],61,false,true,true,(1,0)⟩,
    ⟨-158116980000,[(false,1,0),(true,1,2),(false,2,3)],63,false,true,false,(1,0)⟩,
    ⟨130662175339,[(false,1,2),(true,1,0),(false,3,2)],73,false,false,true,(1,0)⟩,
    ⟨-158116980000,[(false,1,2),(true,1,0),(false,2,3)],75,false,false,false,(1,0)⟩,
    ⟨1558415338344,[(false,1,0),(true,1,2),(true,3,2)],81,false,true,true,(1,0)⟩,
    ⟨158116980000,[(false,1,0),(true,1,2),(true,2,3)],83,false,true,false,(1,0)⟩,
    ⟨158116980000,[(false,1,2),(true,1,0),(true,3,2)],93,false,false,true,(1,0)⟩,
    ⟨158116980000,[(false,1,2),(true,1,0),(true,2,3)],95,false,false,false,(1,0)⟩,
    ⟨158116980000,[(false,2,1),(false,1,0),(true,1,2)],64,false,true,true,(1,0)⟩,
    ⟨158116980000,[(false,1,2),(false,1,2),(true,1,0)],70,false,false,true,(1,0)⟩,
    ⟨158116980000,[(false,1,0),(true,1,2),(true,2,1)],85,false,true,true,(1,0)⟩,
    ⟨1657619104392,[(true,2,0)],7,false,true,true,(2,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x0 else
                0x0) else
              (if s < 3 then
                0xfd763b2973a56d021897f5cc4a48fb5da333a75b3d057ef070a4f8250068d95166531902fd7f29725b14fc09b91945390d00433c94378b090340bbbda9e6049 else
                (if s < 4 then
                  0x0 else
                  0xff6fec84033b6d0088eea93bc248fee6fddac7793d007cf206a00024fffa67cc76f318fff99b90ed4b14ff2b06aa88ac0d0049a1034a400900433c94378b049))) else
            (if s < 7 then
              (if s < 6 then
                0xfe064ea5706a6f018fa94c90884afff99b90ed4b42fc7040e9cd2d3efff99b90ed4b3b0303e39885102b01fe1ad17fe8270372551d74701afce516ddcf420f0303e39885100aa else
                0x104441dc11f4e6d055d1fe657d548fee6fddac7793d02363a218b5524fffa67cc76f318fcdeb26ebc8d14fe0c6c51c7180cff2b06aa88ac08fc09b9194539049) else
              (if s < 8 then
                0x104d4313d1c137304d4313d1c134effd5974ad1d342ffd5974ad1d33effd5974ad1d33b01b9481aeb552aff0bce5c6c991efbf0e53a3bdb1aff0bce5c6c9916fce516ddcf420aa else
                (if s < 9 then
                  0x104e4430c58dc79001011cf3cc974fe166074ad33710515103099be550040def37dab5101d088400e334cfc76a558dfe2410409d9035aa930ff4cad4fea442d014ac8216a2c28ffe8fa76545221006e7184ef601cfcce1154239410d else
                  0x0)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xfe064ea5706a6d018fa94c908848fc76a558dfe23d0501fe6a04f825006e7184ef60190303e398851014fcdeb26ebc8d0cfff99b90ed4b0902fd7f29725b049 else
                0x10088eea93bc272fee6fddac7796effcf32dbbf1e5b005e85f40d954efff99b90ed4b4affd5974ad1d342fee6fddac7793efff99b90ed4b3b0088eea93bc22b0024d081a520270049a1034a401f006e7184ef601b0049a1034a4016ff0bce5c6c990ee) else
              (if s < 13 then
                0x1006e7184ef6025006e7184ef6014fffa67cc76f30cfffa67cc76f3090068d9516653045 else
                (if s < 14 then
                  0x10088eea93bc272fced4c8037e36effcf32dbbf1e5b005e85f40d954f018944dd7dd34affa4ca2690f142fb2cd60f66793effc8ce6cac693b03fb43c6b0322b0222eb53250827006e7184ef601f047408a8f8501b006e7184ef6016fbf0e53a3bdb0f0372551d74700af else
                  0xffd5974ad1d378ffd5974ad1d374ffd5974ad1d371009342069480310024d081a5202d0024d081a52029006e7184ef6021006e7184ef60108))) else
            (if s < 17 then
              (if s < 16 then
                0x10088eea93bc27303bb2f17e38c6efc45d8349f005b005e85f40d954f01447226e9404afebc9525994c42fdcdfbb58ef23efb573ec494a63b0088eea93bc22b04f901bec133270049a1034a401f006e7184ef601b0049a1034a4016ff0bce5c6c990ee else
                0x1003a7a846af679050eabc1870974fe40c929db6070fc76a558dfe260ff27dcce4524550072b36441195100b7861ad5ac4cf8ed4ab1bfc4410344c28c02bb310515103099be2d023ef9c4fd93290303e398851021006e7184ef601cffe8fa76545210e) else
              (if s < 18 then
                0x104d4313d1c137afb5da333a75b66fee6fddac77962fee6fddac7795f014ad695fbf556fc76a558dfe24704d4313d1c13327 else
                (if s < 19 then
                  0x102da7fe28c7d6d018fa94c908849014ad695fbf53d0700193b84e025006e7184ef60190501fe6a04f81502363a218b550d007cf206a00009057ef070a4f8049 else
                  0x104d4313d1c137f04d4313d1c134f005e85f40d9543005e85f40d953f005e85f40d953b01fe1ad17fe82b04f901bec1331f0222eb5325081b0024d081a5201701fe1ad17fe80aa))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x104e4430c58dc90ffd5974ad1d385003a7a846af68100bd0be81b2a79005e85f40d9574ff7ffe534004710515103099be610088eea93bc2550040def37dab50ff27dcce452441080a8b3044c831006e7184ef602d00934206948029023ef9c4fd93210024d081a5201d014ac8216a2c110 else
                0x102da7fe28c7d6f018fa94c90885b031f529921104afff99b90ed4b4301447226e9403f018944dd7dd33b0303e39885102b01fe1ad17fe8270088eea93bc21f03fb43c6b0321b0088eea93bc21701b9481aeb550f0303e39885100ad) else
              (if s < 23 then
                0x1001011cf3cc990ffd5974ad1d385050eabc1870981005e85f40d9578ff21785f326f7101d088400e33610111dd52778455072da8266608510088eea93bc24d00b7861ad5ac4101136ea003ad310049a1034a402d006e7184ef60290515103099be210024d081a5201cff4cad4fea44110 else
                (if s < 24 then
                  0x104d4313d1c13930088eea93bc28b0088eea93bc2870088eea93bc283018fa94c90886704d4313d1c1363018fa94c908857018fa94c90884704d4313d1c13329 else
                  0xfe166074ad3390ffd5974ad1d384fe40c929db6080ff7ffe53400478ff21785f326f7503f7f0837dd8710040def37dab6100c9cd9cb96d550081bde6fb565106a4b97d2a464d0072b36441194104e11fd5422a3101136ea003ad2d080a8b3044c8290344c28c02bb210093420694801d0409d9035aa9111))) else
            (if s < 27 then
              (if s < 26 then
                0xfe064ea5706a96fee6fddac7798afced4c8037e38703bb2f17e38c8302da7fe28c7d770088eea93bc2670088eea93bc2630088eea93bc25f09a8627a38265304d4313d1c132f04d4313d1c1322b else
                0xfd763b2973a59cff6fec84033b9904441dc11f4e94fe064ea5706a8d02da7fe28c7d7d04d4313d1c136504d4313d1c135909a8627a3826348) else
              (if s < 28 then
                0x0 else
                (if s < 29 then
                  0x0 else
                  0xfb5da333a75b7f018fa94c9088730088eea93bc26f0397259f19905afd808e86cc634f038cd241c0d24b00dce309dec0430049a1034a403f034d849bcf503b018944dd7dd32b005e85f40d9526fb573ec494a61effc8ce6cac691afff99b90ed4b16ffd5974ad1d30efff99b90ed4b0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x104d4313d1c136d04d4313d1c1349014ad695fbf524fc76a558dfe214fee6fddac7790cfee6fddac77908fb5da333a75b047 else
                0xfee6fddac7797f04d4313d1c13730088eea93bc26f0024d081a5205b03dfff9988ac4f0088eea93bc24b006e7184ef60430049a1034a403f0049a1034a403b01447226e9402b005e85f40d9526fdcdfbb58ef21efb2cd60f66791afee6fddac77916ffd5974ad1d30efc7040e9cd2d0b0) else
              (if s < 33 then
                0xfc76a558dfe2810515103099be7901d088400e33750040def37dab710303e398851061006e7184ef605d050eabc187095501b31e474fd051003a7a846af64d006e7184ef60450303e3988510410072b36441193100b7861ad5ac2cff27dcce452428f8ed4ab1bfc420fc76a558dfe2110 else
                (if s < 34 then
                  0xfee6fddac7797f0088eea93bc26f0093420694805aff0bce5c6c994f00f7602e2b224b00934206948043006e7184ef603f00dce309dec03afff99b90ed4b2b005e85f40d9526febc9525994c1effa4ca2690f11affd5974ad1d316ffd5974ad1d30efff99b90ed4b0af else
                  0x1006e7184ef6060fffa67cc76f3550068d951665350fffa67cc76f34d006e7184ef60405))) else
            (if s < 37 then
              (if s < 36 then
                0xffcf32dbbf1e8affcf32dbbf1e86fc45d8349f0083018fa94c9088770397259f1990670024d081a520630093420694805f0372551d747056fe74c02a5fca5303e0c6a263d047018fa94c90882efc76a558dfe222c else
                0x104d4313d1c136d04d4313d1c133d018fa94c908825018fa94c908815055d1fe657d50d0088eea93bc209021897f5cc4a047) else
              (if s < 38 then
                0x1014ad695fbf57f018fa94c9088730372551d74705b0348f1677bdd4f0303e39885104b00f7602e2b22430088eea93bc23f038cd241c0d23b031f529921102b01447226e9401f018944dd7dd31afff99b90ed4b17018fa94c90880ad else
                (if s < 39 then
                  0x10515103099be90ff27dcce4524810088eea93bc2790111dd5277847500c9cd9cb96d71050eabc1870960fffa67cc76f35d0049a1034a4054ffee6fd82f64510049a1034a404cfffa67cc76f345003a7a846af64106a4b97d2a46310088eea93bc22d00b7861ad5ac2101d088400e33110 else
                  0x109a8627a38266efe74c02a5fca5b0348f1677bdd4aff0bce5c6c994303dfff9988ac3efd808e86cc633b04d4313d1c1327005e85f40d951f005e85f40d951b005e85f40d951704d4313d1c130eb)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10040def37dab910072b3644119810040def37dab79072da8266608750081bde6fb567101b31e474fd0610068d95166535cffee6fd82f645509290514915250ffee6fd82f644d0068d95166534501b31e474fd0410081bde6fb5631072da82666082d0040def37dab290072b3644119210040def37dab111 else
                0x104d4313d1c1393005e85f40d958b005e85f40d9587005e85f40d958304d4313d1c137afd808e86cc636703dfff9988ac62ff0bce5c6c995f0348f1677bdd56fe74c02a5fca4709a8627a382632b) else
              (if s < 43 then
                0x101d088400e339100b7861ad5ac810088eea93bc27506a4b97d2a4671003a7a846af660fffa67cc76f35d0049a1034a4054ffee6fd82f64510049a1034a404cfffa67cc76f345050eabc187094100c9cd9cb96d310111dd5277842d0088eea93bc228ff27dcce4524210515103099be110 else
                (if s < 44 then
                  0x1018fa94c908896fff99b90ed4b8b018944dd7dd38701447226e94083031f5299211077038cd241c0d2670088eea93bc26300f7602e2b225f0303e3988510570348f1677bdd530372551d747047018fa94c90882f014ad695fbf522d else
                  0x1021897f5cc4a9d0088eea93bc299055d1fe657d595018fa94c90888d018fa94c90887d04d4313d1c136504d4313d1c13347))) else
            (if s < 47 then
              (if s < 46 then
                0xfc76a558dfe27f018fa94c90887303e0c6a263d05afe74c02a5fca4f0372551d74704b009342069480430024d081a5203f0397259f19903b018fa94c90882afc45d8349f001effcf32dbbf1e1affcf32dbbf1e16c else
                0x1006e7184ef6060fffa67cc76f3550068d951665350fffa67cc76f34d006e7184ef60405) else
              (if s < 48 then
                0xfff99b90ed4b96ffd5974ad1d392ffd5974ad1d38affa4ca2690f186febc9525994c83005e85f40d957afff99b90ed4b7700dce309dec067006e7184ef60630093420694805f00f7602e2b2256ff0bce5c6c9953009342069480470088eea93bc232fee6fddac77922f else
                (if s < 49 then
                  0xfc76a558dfe290f8ed4ab1bfc480ff27dcce45247900b7861ad5ac750072b3644119710303e398851061006e7184ef605d003a7a846af65501b31e474fd051050eabc187094d006e7184ef60450303e3988510410040def37dab3101d088400e332d0515103099be28fc76a558dfe2210 else
                  0xfc7040e9cd2d96ffd5974ad1d392fee6fddac7798afb2cd60f667986fdcdfbb58ef283005e85f40d957b01447226e940770049a1034a40670049a1034a4063006e7184ef605f0088eea93bc25703dfff9988ac530024d081a520470088eea93bc23304d4313d1c132efee6fddac779230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xfb5da333a75b9cfee6fddac77998fee6fddac77994fc76a558dfe28d014ad695fbf57d04d4313d1c135904d4313d1c13347 else
                0xfff99b90ed4b96ffd5974ad1d392fff99b90ed4b8affc8ce6cac6986fb573ec494a683005e85f40d957b018944dd7dd377034d849bcf50670049a1034a406300dce309dec05f038cd241c0d256fd808e86cc63530397259f1990470088eea93bc233018fa94c90882efb5da333a75b230) else
              (if s < 53 then
                0x0 else
                (if s < 54 then
                  0x0 else
                  0x109a8627a38266d04d4313d1c134904d4313d1c133d02da7fe28c7d24fe064ea5706a1504441dc11f4e0cff6fec84033b08fd763b2973a5048))) else
            (if s < 57 then
              (if s < 56 then
                0x104d4313d1c137f04d4313d1c137309a8627a38264f0088eea93bc2430088eea93bc23f0088eea93bc23b02da7fe28c7d2b03bb2f17e38c1efced4c8037e31afee6fddac77916fe064ea5706a0ab else
                0x10409d9035aa991009342069480850344c28c02bb81080a8b3044c87901136ea003ad7504e11fd5422a710072b36441196106a4b97d2a46550081bde6fb565100c9cd9cb96d4d0040def37dab4103f7f0837dd830ff21785f326f2cff7ffe53400428fe40c929db6020ffd5974ad1d31cfe166074ad33111) else
              (if s < 58 then
                0x104d4313d1c136f018fa94c90885b018fa94c90884b04d4313d1c133f018fa94c90883b0088eea93bc21f0088eea93bc21b0088eea93bc21704d4313d1c130e9 else
                (if s < 59 then
                  0xff4cad4fea44910024d081a520850515103099be81006e7184ef60790049a1034a407501136ea003ad7100b7861ad5ac610088eea93bc255072da8266608510111dd5277844d01d088400e3340ff21785f326f31005e85f40d9529050eabc1870920ffd5974ad1d31d001011cf3cc9110 else
                  0x10303e39885109701b9481aeb55930088eea93bc28b03fb43c6b032870088eea93bc28301fe1ad17fe87b0303e398851077018944dd7dd36701447226e94062fff99b90ed4b5f031f5299211057018fa94c90884702da7fe28c7d32d))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1014ac8216a2c910024d081a52085023ef9c4fd938100934206948079006e7184ef6075080a8b3044c870ff27dcce4524610040def37dab510088eea93bc24d0515103099be40ff7ffe53400431005e85f40d952d00bd0be81b2a29003a7a846af620ffd5974ad1d31d04e4430c58dc110 else
                0x101fe1ad17fe8970024d081a5208b0222eb5325088704f901bec1338301fe1ad17fe877005e85f40d9567005e85f40d9563005e85f40d955f04d4313d1c135304d4313d1c1322a) else
              (if s < 63 then
                0x1057ef070a4f89d007cf206a0009902363a218b55950501fe6a04f88d006e7184ef60890700193b84e07d014ad695fbf565018fa94c90885902da7fe28c7d349 else
                (if s < 64 then
                  0x104d4313d1c136efc76a558dfe25b014ad695fbf54afee6fddac77942fee6fddac7793efb5da333a75b3b04d4313d1c13267 else
                  0xffe8fa76545291006e7184ef60850303e398851081023ef9c4fd93790515103099be750344c28c02bb70f8ed4ab1bfc46100b7861ad5ac550072b364411950ff27dcce45244cfc76a558dfe240fe40c929db6031050eabc187092d003a7a846af628e))) else
            (if s < 67 then
              (if s < 66 then
                0xff0bce5c6c99930049a1034a408b006e7184ef60870049a1034a408304f901bec1337b0088eea93bc276fb573ec494a666fdcdfbb58ef262febc9525994c5f01447226e94057005e85f40d9552fc45d8349f004703bb2f17e38c330088eea93bc22ee else
                0x1006e7184ef6091006e7184ef60810024d081a520790024d081a5207500934206948070ffd5974ad1d330ffd5974ad1d32cffd5974ad1d3288) else
              (if s < 68 then
                0x10372551d747096fbf0e53a3bdb93006e7184ef608b047408a8f85087006e7184ef60830222eb5325087b03fb43c6b03276ffc8ce6cac6966fb2cd60f667962ffa4ca2690f15f018944dd7dd357005e85f40d9552ffcf32dbbf1e46fced4c8037e3330088eea93bc22ef else
                (if s < 69 then
                  0x10068d95166539cfffa67cc76f398fffa67cc76f395006e7184ef608d006e7184ef607c5 else
                  0xff0bce5c6c99930049a1034a408b006e7184ef60870049a1034a40830024d081a5207b0088eea93bc276fff99b90ed4b66fee6fddac77962ffd5974ad1d35efff99b90ed4b57005e85f40d9552ffcf32dbbf1e46fee6fddac779330088eea93bc22ee)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x102fd7f29725b9cfff99b90ed4b98fcdeb26ebc8d950303e39885108d006e7184ef60890501fe6a04f87cfc76a558dfe265018fa94c908858fe064ea5706a349 else
                0x0) else
              (if s < 73 then
                0xfcce1154239491006e7184ef6084ffe8fa76545281014ac8216a2c78ff4cad4fea44750409d9035aa970fc76a558dfe26101d088400e33550040def37dab510515103099be4cfe166074ad3331001011cf3cc92d04e4430c58dc28d else
                (if s < 74 then
                  0xfce516ddcf4296ff0bce5c6c998afbf0e53a3bdb86ff0bce5c6c998301b9481aeb5576ffd5974ad1d366ffd5974ad1d362ffd5974ad1d35f04d4313d1c135304d4313d1c132ea else
                  0xfc09b91945399cff2b06aa88ac98fe0c6c51c71894fcdeb26ebc8d8cfffa67cc76f38902363a218b557cfee6fddac77965055d1fe657d55904441dc11f4e349))) else
            (if s < 78 then
              (if s < 76 then
                0x10303e398851096fce516ddcf42930372551d74708701fe1ad17fe87b0303e398851076fff99b90ed4b66fc7040e9cd2d62fff99b90ed4b5f018fa94c908856fe064ea5706a32a else
                (if s < 77 then
                  0x100433c94378b9d0049a1034a4098ff2b06aa88ac94fff99b90ed4b8cfffa67cc76f389007cf206a0007cfee6fddac779650088eea93bc258ff6fec84033b349 else
                  0x0)) else
              (if s < 79 then
                0x10340bbbda9e69d00433c94378b98fc09b91945399502fd7f29725b8d0068d951665389057ef070a4f87cfb5da333a75b65021897f5cc4a58fd763b2973a5349 else
                (if s < 80 then
                  0x0 else
                  0x0)))))))

theorem rect2_valid : rect2.valid = true := by decide +kernel

def rect3 : Block where
  ops := [
    ⟨461272418655,[(false,1,2),(false,0,3),(true,0,1)],28,true,false,false,(0,0)⟩,
    ⟨-2344580674986,[(false,1,2),(false,0,1),(true,0,3)],36,false,false,false,(0,0)⟩,
    ⟨1148989350529,[(true,1,2),(false,0,1),(true,0,3)],56,false,false,false,(0,0)⟩,
    ⟨158116980000,[(false,3,0),(false,1,2),(true,1,0)],60,false,false,true,(1,0)⟩,
    ⟨158116980000,[(false,0,3),(false,1,2),(true,1,0)],62,false,false,false,(1,0)⟩,
    ⟨1672407054801,[(false,3,0),(false,1,0),(true,1,2)],72,false,true,true,(1,0)⟩,
    ⟨158116980000,[(false,0,3),(false,1,0),(true,1,2)],74,false,true,false,(1,0)⟩,
    ⟨1090335527150,[(true,3,0),(false,1,2),(true,1,0)],80,false,false,true,(1,0)⟩,
    ⟨-158116980000,[(true,0,3),(false,1,2),(true,1,0)],82,false,false,false,(1,0)⟩,
    ⟨-158116980000,[(true,3,0),(false,1,0),(true,1,2)],92,false,true,true,(1,0)⟩,
    ⟨-158116980000,[(true,0,3),(false,1,0),(true,1,2)],94,false,true,false,(1,0)⟩,
    ⟨-4705748648316,[(false,0,3),(true,0,1),(false,0,1)],25,true,false,false,(0,0)⟩,
    ⟨183267740000,[(false,0,1),(true,0,3),(true,0,3)],45,false,false,false,(0,0)⟩,
    ⟨183267740000,[(false,0,3),(true,0,1),(true,0,3)],47,true,false,false,(0,0)⟩,
    ⟨-4929058137285,[(false,1,0),(true,1,2),(false,2,1)],65,false,true,true,(1,0)⟩,
    ⟨-158116980000,[(false,1,0),(true,1,2),(false,1,0)],71,false,true,true,(1,0)⟩,
    ⟨-158116980000,[(true,1,0),(false,1,0),(true,1,2)],90,false,true,true,(1,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x0 else
                0x0) else
              (if s < 3 then
                0xfbcf399b2dc76cfe932317ddf548fc6309f524043d00d90c8e2bce38fa6af2e7621124fc2170d2ce5c18ffb65efcb5c014f95d87561e2e0d00d90c8e2bce09016878190d5c04a else
                (if s < 4 then
                  0x0 else
                  0xfd466f11fdf16d00b506fdd39f48fbb85b85fe843d00d90c8e2bce390090367c2e7f24ffdb2f7e5ae018fb938b0459640d00d90c8e2bce048))) else
            (if s < 7 then
              (if s < 6 then
                0xfe88ca892fd66efdde1c1a0a564b00aaae6f25803effb65efcb5c02afa245d6e7dd22700d90c8e2bce1efcd5acdf550a1b00d90c8e2bce16fcf0efc398fc0effb65efcb5c00aa else
                0x1005d35541aa36d025f3ab9f29048fbb85b85fe843d02459f14298f38fdbec775e8ab24ffdb2f7e5ae018fb845d3d9b3b14f7271608b2c80cfb938b04596408f95d87561e2e04a) else
              (if s < 8 then
                0x10316c6421cb27301aa33bc1ef14efbb85b85fe8442fd24ee0bfc453efbb85b85fe843afd2e90f9ba2c2affdb2f7e5ae01efb5f8cbbf61b1affdb2f7e5ae016fcf0efc398fc0aa else
                (if s < 9 then
                  0xfecf21c81b3678fbb85b85fe8474fa41260f2e5a7101aa33bc1ef154fdde1c1a0a564d016c9285fdc14500aaae6f258040fd992c02f69a3100b43c0c86ae2cfad8997b048028fb3abc3a50fb20fc464154737c1cf9983e83e7b810d else
                  0x0)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xfb3abc3a50fb24fb845d3d9b3b18ffb65efcb5c014fb845d3d9b3b0cffb65efcb5c0045 else
                0xfc6309f524047eff6c2fa609c37300c1e416d8415afbb81123da3a4f019af0a5040f4301b2191c579c3f00d90c8e2bce3afe932317ddf52affdb2f7e5ae026fc6309f524041effdb2f7e5ae01affdb2f7e5ae00f00d90c8e2bce0ad) else
              (if s < 13 then
                0x1026c17d2f7326d01aa33bc1ef14900c1e416d84138fd2e90f9ba2c24fb845d3d9b3b14ffdb2f7e5ae00cffdb2f7e5ae008fc2170d2ce5c048 else
                (if s < 14 then
                  0xfbb85b85fe847f03fa2b5ef69f72fe17963ff1144f019af0a5040f3efd99f6f4438b2afb5f8cbbf61b26fb938b0459641ef6757874a1f61affdb2f7e5ae016fb5f8cbbf61b0efcd5acdf550a0ab else
                  0x100aaae6f258081026c17d2f73278fdde1c1a0a567500c1e416d8415d0283404a4abf550023bb2e33e55100d90c8e2bce4d0183c82db08244fd09c078150c30fdb94b9865362cffdb2f7e5ae028fc2f0bacc0bb20fc464154737c10d))) else
            (if s < 17 then
              (if s < 16 then
                0xfc6309f524047f018e138bff6d72fc6d6283d2234f00aaae6f25804b00d90c8e2bce3f00b506fdd39f2affdb2f7e5ae026f770b70bfd081efb938b0459641afc6309f5240416ffdb2f7e5ae00f00d90c8e2bce0ac else
                0x100aaae6f258084fbb85b85fe8454fc6309f5240450fbb85b85fe844cffb65efcb5c030fb845d3d9b3b28ffb65efcb5c020fc2f0bacc0bb1cfb3abc3a50fb109) else
              (if s < 18 then
                0xfc6309f524048afbb85b85fe8486fc6309f5240482fdde1c1a0a567700d90c8e2bce6700d90c8e2bce63019af0a5040f5f00aaae6f258056ff4aaea008175300c1e416d84146fdde1c1a0a562f01555cde4b0022c else
                (if s < 19 then
                  0x1004a33ed01886d01aa33bc1ef148fea00030e29738fa1380f02a1824fd2e90f9ba2c18fb3abc3a50fb14fdbec775e8ab0d0090367c2e7f08fa6af2e76211049 else
                  0x1004a33ed01887301aa33bc1ef15b035467783de24f025f3ab9f29042ff55072eb6363f00b506fdd39f3afd2e90f9ba2c2affdb2f7e5ae01efb5f8cbbf61b1affdb2f7e5ae016fa245d6e7dd20ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xfecf21c81b3691026c17d2f7328503b08ef201ea79018e138bff6d75018e138bff6d70fc6309f5240461003d56d3fce654ff790cbf0e6544f7ffed85170530ffdb2f7e5ae02cffb65efcb5c028fb845d3d9b3b20ffdb2f7e5ae01cfad8997b048010e else
                0xfdde1c1a0a567efdde1c1a0a564affb65efcb5c02afd2e90f9ba2c2700b506fdd39f1efd99f6f4438b1afe932317ddf516fd2e90f9ba2c0effb65efcb5c00a9) else
              (if s < 23 then
                0xfbb85b85fe8490fdde1c1a0a5685018e138bff6d78fbb85b85fe846101aa33bc1ef15d016a0dfba73e55003d56d3fce65100b506fdd39f4d0283404a4abf44fc6d6283d22330ffdb2f7e5ae028fdb94b9865361d00b43c0c86ae10d else
                (if s < 24 then
                  0x10316c6421cb292ff6c2fa609c38b03fa2b5ef69f87018e138bff6d83004a33ed01887b00aaae6f258062fbbc383414ac56fe88ca892fd632fdde1c1a0a56229 else
                  0xfa41260f2e5a91018e138bff6d78fbb85b85fe8460fe88ca892fd65d00b506fdd39f5500d90c8e2bce44f89124045a0630fc6d6283d2232cf7ffed85170528ffb65efcb5c020fd09c078150c1cfd992c02f69a10c))) else
            (if s < 27 then
              (if s < 26 then
                0xfe88ca892fd696fc6d6283d22366faf62d0d01f962fe17963ff1145f01aa33bc1ef15301aa33bc1ef146fe88ca892fd62e7 else
                0xfbcf399b2dc79cfd466f11fdf199005d35541aa395026c17d2f73289004a33ed01887cfe88ca892fd66900aaae6f258064fdde1c1a0a5658fd1195125fac349) else
              (if s < 28 then
                0x0 else
                (if s < 29 then
                  0xfe88ca892fd66cfdde1c1a0a564900aaae6f25803cfea00030e2972500c1e416d8411902459f14298f0d00d90c8e2bce0900d90c8e2bce048 else
                  0x100d90c8e2bce7efc6d6283d2236efb15ebb8abdb5afb5f8cbbf61b4f01447288b52d4afb5f8cbbf61b42fbb85b85fe843effb65efcb5c03b00b506fdd39f2700d90c8e2bce16fbb85b85fe840eb)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x100aaae6f25806d00aaae6f258038fbb85b85fe840cfbb85b85fe8408fc6309f52404045 else
                0x100d90c8e2bce7f00aaae6f258072faf62d0d01f96effdb2f7e5ae05affdb2f7e5ae04eff6c2fa609c34afb938b04596442f8c613ea48083efbb85b85fe843aff55072eb6362700d90c8e2bce1f019af0a5040f1b01b2191c579c16fd24ee0bfc450f00aaae6f25800af) else
              (if s < 33 then
                0xfc6309f5240478fbb85b85fe8474fbb85b85fe8470ffb65efcb5c060fb845d3d9b3b5cfb3abc3a50fb50fc2f0bacc0bb44ffb65efcb5c04100aaae6f2580109 else
                (if s < 34 then
                  0x1019af0a5040f7efe17963ff1146efb5f8cbbf61b5affdb2f7e5ae04eff7e889c91da4affb65efcb5c042fb938b0459643efb5f8cbbf61b3b025f3ab9f29027019af0a5040f16fbb85b85fe840eb else
                  0x100c1e416d8418501aa33bc1ef174fe88ca892fd670fb845d3d9b3b60ffdb2f7e5ae054fdcba48eed4d50fdb94b9865364cfc2f0bacc0bb4100d90c8e2bce310283404a4abf2cff790cbf0e65290183c82db0821d016c9285fdc110d))) else
            (if s < 37 then
              (if s < 36 then
                0x100c1e416d8418b01aa33bc1ef17afb15ebb8abdb66ffdb2f7e5ae062fb5f8cbbf61b5efda6d40d482d56fb845d3d9b3b52f6bf1977ec364701aa33bc1ef13300c1e416d84122a else
                0xfdde1c1a0a566cfdde1c1a0a563901aa33bc1ef12501aa33bc1ef119025f3ab9f2900d00b506fdd39f08fe932317ddf5047) else
              (if s < 38 then
                0x100aaae6f25807efbbc383414ac72fda6d40d482d5afc793f99c2434effb65efcb5c04aff7e889c91da42ff6c2fa609c33f01447288b52d3afdde1c1a0a562b00aaae6f25801efdde1c1a0a560ab else
                (if s < 39 then
                  0x101aa33bc1ef1910283404a4abf84fbb85b85fe8481003d56d3fce679016a0dfba73e7500b506fdd39f70ffdb2f7e5ae05cfd219e9058d150fdb94b9865364500b506fdd39f2cfbb85b85fe842100d90c8e2bce1cfdde1c1a0a5610d else
                  0xff4aaea008177f01aa33bc1ef16efb845d3d9b3b5afc793f99c2434affdb2f7e5ae042ffdb2f7e5ae03efb5f8cbbf61b3b035467783de226fc6d6283d2231efe17963ff1141afbb81123da3a1701aa33bc1ef10ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10023bb2e33e584fc6309f5240481003d56d3fce674fb3abc3a50fb60fdcba48eed4d5cfd219e9058d154f2ec1b50ebe850fd219e9058d14cfdcba48eed4d44fb3abc3a50fb41003d56d3fce62cfc6309f52404210023bb2e33e51cd else
                0x101aa33bc1ef192fbb81123da3a8afe17963ff11486fc6d6283d22383035467783de27afb5f8cbbf61b66ffdb2f7e5ae062ffdb2f7e5ae05efc793f99c24356fb845d3d9b3b4701aa33bc1ef132ff4aaea0081722c) else
              (if s < 43 then
                0xfdde1c1a0a569100d90c8e2bce84fbb85b85fe848100b506fdd39f74fdb94b9865365cfd219e9058d150ffdb2f7e5ae04500b506fdd39f31016a0dfba73e2d003d56d3fce628fbb85b85fe84210283404a4abf1d01aa33bc1ef110d else
                (if s < 44 then
                  0xfdde1c1a0a569700aaae6f258082fdde1c1a0a567701447288b52d66ff6c2fa609c362ff7e889c91da5effb65efcb5c056fc793f99c24352fda6d40d482d46fbbc383414ac2f00aaae6f258022b else
                  0xfe932317ddf59d00b506fdd39f99025f3ab9f2909501aa33bc1ef18901aa33bc1ef17cfdde1c1a0a5668fdde1c1a0a56347))) else
            (if s < 47 then
              (if s < 46 then
                0x100c1e416d8417f01aa33bc1ef16ef6bf1977ec365afb845d3d9b3b4efda6d40d482d4afb5f8cbbf61b42ffdb2f7e5ae03efb15ebb8abdb3b01aa33bc1ef12700c1e416d84116a else
                0x1016c9285fdc1910183c82db08284ff790cbf0e65790283404a4abf7500d90c8e2bce70fc2f0bacc0bb60fdb94b98653654fdcba48eed4d50ffdb2f7e5ae04cfb845d3d9b3b40fe88ca892fd63101aa33bc1ef12d00c1e416d8411cd) else
              (if s < 48 then
                0xfbb85b85fe8493019af0a5040f8b025f3ab9f2907afb5f8cbbf61b66fb938b04596462ffb65efcb5c05eff7e889c91da56ffdb2f7e5ae052fb5f8cbbf61b46fe17963ff11433019af0a5040f22b else
                (if s < 49 then
                  0x100aaae6f258090ffb65efcb5c060fc2f0bacc0bb5cfb3abc3a50fb50fb845d3d9b3b44ffb65efcb5c040fbb85b85fe8430fbb85b85fe842cfc6309f52404289 else
                  0x100aaae6f258096fd24ee0bfc459301b2191c579c8b019af0a5040f8700d90c8e2bce82ff55072eb6367afbb85b85fe8466f8c613ea480862fb938b0459645eff6c2fa609c356ffdb2f7e5ae052ffdb2f7e5ae046faf62d0d01f93300aaae6f25802f00d90c8e2bce22f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xfc6309f524049cfbb85b85fe8498fbb85b85fe849500aaae6f25806900aaae6f2580345 else
                0xfbb85b85fe849300d90c8e2bce8b00b506fdd39f7affb65efcb5c066fbb85b85fe8462fb5f8cbbf61b5f01447288b52d56fb5f8cbbf61b52fb15ebb8abdb46fc6d6283d2233300d90c8e2bce22b) else
              (if s < 53 then
                0x100d90c8e2bce9d00d90c8e2bce9902459f14298f9500c1e416d84188fea00030e2977d00aaae6f258064fdde1c1a0a5658fe88ca892fd6348 else
                (if s < 54 then
                  0x0 else
                  0xfd1195125fac6cfdde1c1a0a564900aaae6f25803cfe88ca892fd639004a33ed018825026c17d2f73219005d35541aa30cfd466f11fdf108fbcf399b2dc7049))) else
            (if s < 57 then
              (if s < 56 then
                0xfe88ca892fd67301aa33bc1ef15b01aa33bc1ef14efe17963ff11442faf62d0d01f93efc6d6283d2233afe88ca892fd60a7 else
                0xfd992c02f69a90fd09c078150c84ffb65efcb5c080f7ffed85170578fc6d6283d22374f89124045a067100d90c8e2bce5d00b506fdd39f4cfe88ca892fd644fbb85b85fe8441018e138bff6d28fa41260f2e5a10c) else
              (if s < 58 then
                0xfdde1c1a0a567efe88ca892fd66efbbc383414ac4b00aaae6f25803f004a33ed018827018e138bff6d1f03fa2b5ef69f1aff6c2fa609c3170316c6421cb20e9 else
                (if s < 59 then
                  0x100b43c0c86ae90fdb94b98653684ffdb2f7e5ae078fc6d6283d223710283404a4abf5d00b506fdd39f55003d56d3fce651016a0dfba73e4d01aa33bc1ef144fbb85b85fe8441018e138bff6d28fdde1c1a0a561cfbb85b85fe8410d else
                  0xffb65efcb5c096fd2e90f9ba2c92fe932317ddf58afd99f6f4438b8700b506fdd39f82fd2e90f9ba2c7affb65efcb5c076fdde1c1a0a5656fdde1c1a0a56229))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfad8997b048090ffdb2f7e5ae084fb845d3d9b3b80ffb65efcb5c078ffdb2f7e5ae074f7ffed85170570ff790cbf0e655d003d56d3fce64cfc6309f5240441018e138bff6d31018e138bff6d2d03b08ef201ea29026c17d2f7321cfecf21c81b3610e else
                0xfa245d6e7dd296ffdb2f7e5ae08afb5f8cbbf61b86ffdb2f7e5ae082fd2e90f9ba2c7700b506fdd39f66ff55072eb63663025f3ab9f2905f035467783de25301aa33bc1ef147004a33ed01882eb) else
              (if s < 63 then
                0xfa6af2e762119d0090367c2e7f98fdbec775e8ab94fb3abc3a50fb8cfd2e90f9ba2c88fa1380f02a187cfea00030e2976901aa33bc1ef159004a33ed0188349 else
                (if s < 64 then
                  0x101555cde4b007efdde1c1a0a567300c1e416d8415aff4aaea008174f00aaae6f25804b019af0a5040f4300d90c8e2bce3f00d90c8e2bce3afdde1c1a0a562afc6309f524041efbb85b85fe841afc6309f5240416c else
                  0xfb3abc3a50fb90fc2f0bacc0bb84ffb65efcb5c080fb845d3d9b3b78ffb65efcb5c070fbb85b85fe8454fc6309f5240450fbb85b85fe844d00aaae6f25801c9))) else
            (if s < 67 then
              (if s < 66 then
                0x100d90c8e2bce96ffdb2f7e5ae092fc6309f524048afb938b04596486f770b70bfd0882ffdb2f7e5ae07b00b506fdd39f7700d90c8e2bce6300aaae6f258056fc6d6283d22353018e138bff6d2efc6309f5240422c else
                0xfc464154737c90fc2f0bacc0bb80ffdb2f7e5ae078fdb94b98653674fd09c078150c710183c82db0825d00d90c8e2bce550023bb2e33e5510283404a4abf4d00c1e416d84144fdde1c1a0a562d026c17d2f7322900aaae6f258020d) else
              (if s < 68 then
                0xfcd5acdf550a96fb5f8cbbf61b92ffdb2f7e5ae08af6757874a1f686fb938b04596482fb5f8cbbf61b7afd99f6f4438b77019af0a5040f62fe17963ff1145303fa2b5ef69f2efbb85b85fe8422b else
                (if s < 69 then
                  0xfc2170d2ce5c9cffdb2f7e5ae098ffdb2f7e5ae094fb845d3d9b3b8cfd2e90f9ba2c7d00c1e416d8416901aa33bc1ef159026c17d2f732348 else
                  0x100d90c8e2bce96ffdb2f7e5ae092ffdb2f7e5ae086fc6309f5240482ffdb2f7e5ae07afe932317ddf57700d90c8e2bce6701b2191c579c63019af0a5040f5efbb81123da3a5300c1e416d84146ff6c2fa609c32efc6309f5240422d)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffb65efcb5c09cfb845d3d9b3b94ffb65efcb5c08cfb845d3d9b3b88fb3abc3a50fb7c5 else
                0x0) else
              (if s < 73 then
                0xf9983e83e7b890fc464154737c84fb3abc3a50fb80fad8997b04807900b43c0c86ae74fd992c02f69a7100aaae6f258061016c9285fdc15cfdde1c1a0a565501aa33bc1ef14cfa41260f2e5a30fbb85b85fe842cfecf21c81b3628d else
                (if s < 74 then
                  0xfcf0efc398fc96ffdb2f7e5ae08afb5f8cbbf61b86ffdb2f7e5ae082fd2e90f9ba2c76fbb85b85fe8466fd24ee0bfc4562fbb85b85fe845f01aa33bc1ef1530316c6421cb22ea else
                  0xf95d87561e2e9cfb938b04596498f7271608b2c894fb845d3d9b3b8cffdb2f7e5ae088fdbec775e8ab7d02459f14298f68fbb85b85fe8465025f3ab9f29059005d35541aa334a))) else
            (if s < 78 then
              (if s < 76 then
                0xffb65efcb5c096fcf0efc398fc9300d90c8e2bce8afcd5acdf550a8700d90c8e2bce82fa245d6e7dd27affb65efcb5c07700aaae6f258062fdde1c1a0a5656fe88ca892fd632a else
                (if s < 77 then
                  0x100d90c8e2bce9cfb938b04596494ffdb2f7e5ae0890090367c2e7f7d00d90c8e2bce68fbb85b85fe846500b506fdd39f58fd466f11fdf1348 else
                  0x0)) else
              (if s < 79 then
                0x1016878190d5c9d00d90c8e2bce98f95d87561e2e94ffb65efcb5c08cfc2170d2ce5c88fa6af2e762117d00d90c8e2bce68fc6309f5240464fe932317ddf558fbcf399b2dc734a else
                (if s < 80 then
                  0x0 else
                  0x0)))))))

theorem rect3_valid : rect3.valid = true := by decide +kernel

def rect4 : Block where
  ops := [
    ⟨183267740000,[(false,3,2),(false,1,0),(true,1,2)],20,false,true,false,(1,0)⟩,
    ⟨-183267740000,[(false,2,3),(true,2,1),(false,0,1)],21,false,false,true,(1,1)⟩,
    ⟨183267740000,[(false,0,1),(false,2,1),(true,2,3)],32,true,true,false,(1,1)⟩,
    ⟨-183267740000,[(false,2,1),(true,2,3),(false,0,1)],33,true,true,false,(1,1)⟩,
    ⟨-183267740000,[(true,0,1),(false,2,3),(true,2,1)],40,false,false,true,(1,1)⟩,
    ⟨183267740000,[(false,1,0),(true,1,2),(true,3,2)],41,false,true,false,(1,0)⟩,
    ⟨-183267740000,[(true,0,1),(false,2,1),(true,2,3)],52,true,true,false,(1,1)⟩,
    ⟨183267740000,[(false,2,1),(true,2,3),(true,0,1)],53,true,true,false,(1,1)⟩,
    ⟨-3569890543361,[(false,1,0),(true,1,2),(false,1,2)],25,false,true,false,(1,0)⟩,
    ⟨-2366458229116,[(false,1,2),(true,1,0),(false,1,0)],25,true,false,true,(1,0)⟩,
    ⟨183267740000,[(false,1,2),(false,1,2),(true,1,0)],26,true,false,true,(1,0)⟩,
    ⟨-183267740000,[(true,1,0),(false,1,2),(true,1,0)],44,true,false,true,(1,0)⟩,
    ⟨-19338936077014,[(false,1,0)],2,false,true,true,(1,0)⟩,
    ⟨-768974663481,[(false,2,1)],2,true,true,true,(1,1)⟩,
    ⟨2266464065784,[(true,1,0)],3,false,true,true,(1,0)⟩,
    ⟨2242897858355,[(true,2,1)],3,true,true,true,(1,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xdb6c863f0be2001 else
                0xdcd29b2b6a5406fe99eb13a18e022) else
              (if s < 3 then
                0x1002aab9bc96048ffd5546436a03cfac481a610e324fcc0d1f138ff18fdd904190e8414db612d2c1a670d01f86bab407408fe6b5ad7f086048 else
                (if s < 4 then
                  0xfe99eb13a18e12dcd29b2b6a54022 else
                  0xffd5546436a06cffd5546436a048fd83ace17bc424ffd5546436a018fc72ef2cb0121503f4bbf668900ce0f202bd9c440901f86bab4074048))) else
            (if s < 7 then
              (if s < 6 then
                0x1002aab9bc9606f0055573792c04affd5546436a03efd40d4c4951f26fdd904190e841efac481a610e31afc72ef2cb01216d9936d1ca3530e8 else
                0xffd5546436a06cffaaa8c86d4049002aab9bc96038fc9d80f161f72503e9c2a6d50618fa6f2a6e7e231507de7e9d3d960d03f4bbf6689008db612d2c1a67049) else
              (if s < 8 then
                0xffd5546436a04effd5546436a042ffd5546436a03afc6b7ab9a63f2b02ae59563ff42700aa94980e051b04146e429e660ed9936d1ca3530a8 else
                (if s < 9 then
                  0x1002aab9bc96071002aab9bc96051008002d35c204d002aab9bc96044ffd5546436a040fa6f2a6e7e2330fe03afb4d7e42cfdf2ddcfacf728fc9626556f9f2100ffebcfa0c51cda68ad507ab810b else
                  0xdcd29b2b6a5412fe99eb13a18e062)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1002aab9bc96048ffd5546436a03cfceb7d8d025f24d9936d1ca35318fa6f2a6e7e230cfc72ef2cb01208fdd904190e84047 else
                0xfdd904190e842ae0f202bd9c441f01f86bab40741b041f679231f016fc72ef2cb0120a5) else
              (if s < 13 then
                0x1002aab9bc9606d002aab9bc9603900d54033d7652502ae59563ff418d9936d1ca3531503e9c2a6d5060cffd5546436a008fcc0d1f138ff048 else
                (if s < 14 then
                  0xffd5546436a05affaaa8c86d404f002aab9bc9604affaaa8c86d4042ffd5546436a03effd5546436a03afa6f2a6e7e232b00ffebcfa0c52701f86bab40741ed8d408286b3e1b01f86bab40741700aa94980e050efac481a610e30ad else
                  0xffd5546436a071002aab9bc9605d0055573792c0510055573792c044fcc0d1f138ff31002aab9bc9602d04146e429e6628d9936d1ca3532102ae59563ff41d00ffebcfa0c510a))) else
            (if s < 17 then
              (if s < 16 then
                0xffd5546436a072ffd5546436a06effaaa8c86d405affaaa8c86d404effaaa8c86d404affd5546436a042ffd5546436a03afc484390e6b22affd5546436a027041f679231f01f01f86bab40741ae0f202bd9c4416fdd904190e840ad else
                0x1002aab9bc96079002aab9bc96070ffd5546436a061002aab9bc96054ffd5546436a0510055573792c04cffaaa8c86d4040fe03afb4d7e430fc72ef2cb0122cfaef2d41da4328d9936d1ca3531cfc9626556f9f10c) else
              (if s < 18 then
                0xffd5546436a07b002aab9bc96076ffd5546436a067002aab9bc9605effaaa8c86d40570055573792c052ffd5546436a032fec496af6aee2edcd29b2b6a54229 else
                (if s < 19 then
                  0x1002aab9bc9606d002aab9bc96048ffaaa8c86d403d0055573792c038dabe04880d782500d54033d76518fceb7d8d025f14fc9d80f161f70cfd83ace17bc408fac481a610e304a else
                  0xffd5546436a07f0055573792c072ffd5546436a04effaaa8c86d4042ffaaa8c86d403ad9be18b86cb32b04146e429e6626ffd5546436a01f00ffebcfa0c51b02ae59563ff40efd40d4c4951f0ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1002aab9bc96080ffaaa8c86d4074ffd5546436a071002aab9bc960510055573792c045002aab9bc96040dbb68463ad2731041f679231f02d0833d5d4d05628faef2d41da432104146e429e661cfdf2ddcfacf710c else
                0x1002aab9bc9607effd5546436a06f002aab9bc9605b008002d35c204affaaa8c86d403f002aab9bc9603ad9be18b86cb326fc484390e6b21efa6f2a6e7e231afdd904190e8416fc6b7ab9a63f0eb) else
              (if s < 23 then
                0xffaaa8c86d4079002aab9bc960710055573792c060ffaaa8c86d4055002aab9bc96050ffd5546436a04d0055573792c04101f86bab407430e0f202bd9c442d041f679231f028fc72ef2cb01221002aab9bc9601cfe03afb4d7e410d else
                (if s < 24 then
                  0xffd5546436a0830055573792c07b002aab9bc96066ffd5546436a063008002d35c2057002aab9bc96046dcd29b2b6a5432fec496af6aee228 else
                  0x1002aab9bc96090ffd5546436a085002aab9bc96080ffd5546436a079002aab9bc96075002aab9bc96061002aab9bc9605d0055573792c051002aab9bc9604cffd5546436a040fe6b5ad7f0863101f86bab40742cdbb68463ad2728fe03afb4d7e420fcc0d1f138ff1cfa6f2a6e7e23110))) else
            (if s < 27 then
              (if s < 26 then
                0x1002aab9bc96096ffd5546436a082ffd5546436a076ffd5546436a066ffd5546436a05effaaa8c86d4052fe99eb13a18e32dcd29b2b6a542effd5546436a0229 else
                0xffd5546436a098ffd5546436a095002aab9bc96089002aab9bc9607d002aab9bc96068ffd5546436a064db6c863f0be2347) else
              (if s < 28 then
                0xdb6c863f0be2361 else
                (if s < 29 then
                  0x1002aab9bc9606d002aab9bc96048dcd29b2b6a543cfe99eb13a18e390055573792c025002aab9bc96019002aab9bc9600c7 else
                  0xffd5546436a07f002aab9bc96072ffd5546436a06efa99d60a47835afcc0d1f138ff4efdae587d45244adb8bd8c7e3c74301f86bab40743efe6b5ad7f0863b002aab9bc9602affaaa8c86d4026ffd5546436a01effd5546436a01affd5546436a00ee)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xffd5546436a06cfe6f3f77d82e48dcd29b2b6a5438ffaaa8c86d4024ffd5546436a014ffd5546436a0046 else
                0xffd5546436a072fdd904190e845affd5546436a04efc72ef2cb0124b041f679231f042e0f202bd9c443f01f86bab40743affaaa8c86d402affd5546436a01affd5546436a00aa) else
              (if s < 33 then
                0xffd5546436a0810055573792c075002aab9bc96070fcc0d1f138ff5cfdd904190e8454fac481a610e350fc9d9ac879724cd9936d1ca35344ffd5546436a0310055573792c02d002aab9bc96028ffaaa8c86d4020ffd5546436a010d else
                (if s < 34 then
                  0x1002aab9bc9607effd5546436a06efd482f6087775b04146e429e664efa99d60a47834b0833d5d4d05643041f679231f03edb8bd8c7e3c73affaaa8c86d4026ffd5546436a01effaaa8c86d401affd5546436a00ec else
                  0x1002aab9bc96085002aab9bc96070fcc0d1f138ff6102ae59563ff45cffd5546436a05500d54033d7655104146e429e6644d9936d1ca353410055573792c0290055573792c01d002aab9bc96010b))) else
            (if s < 37 then
              (if s < 36 then
                0xffd5546436a086ffaaa8c86d4083002aab9bc96076fa99d60a478366fdd904190e8462fd482f6087775efceb7d8d025f5700d54033d76552da68ad507ab847002aab9bc9602ea else
                0xdcd29b2b6a5448fe6f3f77d82e3d002aab9bc96039002aab9bc96025002aab9bc96014ffaaa8c86d400cffd5546436a009002aab9bc960048) else
              (if s < 38 then
                0xffaaa8c86d407f008002d35c2072fceb7d8d025f5ad9be18b86cb34efa99d60a478342fc72ef2cb0123efdae587d45243b008002d35c202affaaa8c86d401f002aab9bc9601b0055573792c00ab else
                (if s < 39 then
                  0x1002aab9bc96080ffaaa8c86d4074fdd904190e8460ffd5546436a05ce0f202bd9c445501cdc00f771451041f679231f04cfc9d9ac8797241002aab9bc96030ffd5546436a02d0055573792c021008002d35c2010c else
                  0x10055573792c07effaaa8c86d406f00d54033d7655b02ae59563ff44ed9be18b86cb34b04146e429e6642ffd5546436a03efcc0d1f138ff3affd5546436a026ffaaa8c86d401effaaa8c86d401affd5546436a00ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1002aab9bc960910055573792c084ffd5546436a081002aab9bc96079002aab9bc960750055573792c070fac481a610e36100d54033d7655d01cdc00f771454d8d408286b3e5101cdc00f77144d00d54033d76544fac481a610e3410055573792c031002aab9bc9602d002aab9bc96028ffd5546436a0210055573792c01d002aab9bc960113 else
                0xffd5546436a092ffaaa8c86d4086ffaaa8c86d4082ffd5546436a07afcc0d1f138ff66ffd5546436a06304146e429e665ed9be18b86cb35702ae59563ff45300d54033d76546ffaaa8c86d40330055573792c022c) else
              (if s < 43 then
                0x1008002d35c20910055573792c080ffd5546436a075002aab9bc96070fc9d9ac8797261041f679231f05501cdc00f771450e0f202bd9c444cffd5546436a044fdd904190e8440ffaaa8c86d402d002aab9bc96020c else
                (if s < 44 then
                  0x10055573792c097002aab9bc96086ffaaa8c86d4083008002d35c2076fdae587d452466fc72ef2cb01262fa99d60a47835ed9be18b86cb352fceb7d8d025f47008002d35c202effaaa8c86d4022b else
                  0x1002aab9bc9609cffd5546436a098ffaaa8c86d4095002aab9bc9608d002aab9bc9607d002aab9bc96068fe6f3f77d82e64dcd29b2b6a54588))) else
            (if s < 47 then
              (if s < 46 then
                0x1002aab9bc96072da68ad507ab85b00d54033d7654efceb7d8d025f4afd482f60877742fdd904190e843efa99d60a47833b002aab9bc9602affaaa8c86d401effd5546436a01aa else
                0x1002aab9bc960910055573792c0850055573792c078d9936d1ca3536104146e429e665d00d54033d76550ffd5546436a04d02ae59563ff444fcc0d1f138ff41002aab9bc96031002aab9bc9601cb) else
              (if s < 48 then
                0xffd5546436a092ffaaa8c86d4086ffd5546436a082ffaaa8c86d407adb8bd8c7e3c767041f679231f0630833d5d4d0565efa99d60a47835704146e429e6652fd482f60877746ffd5546436a033002aab9bc96022c else
                (if s < 49 then
                  0xffd5546436a090ffaaa8c86d4081002aab9bc960790055573792c074ffd5546436a070d9936d1ca3535cfc9d9ac8797254fac481a610e350fdd904190e844cfcc0d1f138ff45002aab9bc960310055573792c02cffd5546436a020d else
                  0xffd5546436a096ffd5546436a086ffaaa8c86d407701f86bab407466e0f202bd9c4463041f679231f05efc72ef2cb01256ffd5546436a052fdd904190e8446ffd5546436a02ea)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffd5546436a09cffd5546436a08cffaaa8c86d407cdcd29b2b6a5468fe6f3f77d82e58ffd5546436a0346 else
                0xffd5546436a092ffd5546436a086ffd5546436a082ffaaa8c86d407b002aab9bc96076fe6b5ad7f0866701f86bab407462db8bd8c7e3c75efdae587d452456fcc0d1f138ff52fa99d60a478346ffd5546436a033002aab9bc9602effd5546436a022e) else
              (if s < 53 then
                0x1002aab9bc96095002aab9bc960890055573792c07cfe99eb13a18e68dcd29b2b6a5465002aab9bc96059002aab9bc960347 else
                (if s < 54 then
                  0xdb6c863f0be26a1 else
                  0xdb6c863f0be26cffd5546436a03d002aab9bc96039002aab9bc96025002aab9bc96018ffd5546436a00cffd5546436a0087))) else
            (if s < 57 then
              (if s < 56 then
                0xffd5546436a07edcd29b2b6a5472fe99eb13a18e6effaaa8c86d404effd5546436a042ffd5546436a03affd5546436a02affd5546436a01f002aab9bc9600a9 else
                0xfa6f2a6e7e2390fcc0d1f138ff84fe03afb4d7e480dbb68463ad277901f86bab407474fe6b5ad7f08670ffd5546436a061002aab9bc960550055573792c051002aab9bc96045002aab9bc96041002aab9bc9602cffd5546436a029002aab9bc96020ffd5546436a01d002aab9bc960110) else
              (if s < 58 then
                0xfec496af6aee7edcd29b2b6a546f002aab9bc9605b008002d35c204affd5546436a03f002aab9bc9603b0055573792c026ffd5546436a01e8 else
                (if s < 59 then
                  0xfe03afb4d7e491002aab9bc96084fc72ef2cb01281041f679231f078e0f202bd9c447501f86bab4074710055573792c060ffd5546436a055002aab9bc96050ffaaa8c86d404d0055573792c041002aab9bc96030ffaaa8c86d4028d else
                  0xfc6b7ab9a63f92fdd904190e848afa6f2a6e7e2386fc484390e6b282d9be18b86cb37b002aab9bc96066ffaaa8c86d4063008002d35c2057002aab9bc96046ffd5546436a033002aab9bc96022b))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfdf2ddcfacf79104146e429e6684faef2d41da43810833d5d4d05679041f679231f074dbb68463ad2771002aab9bc960610055573792c05d002aab9bc96050ffd5546436a030ffaaa8c86d402d002aab9bc96020c else
                0xfd40d4c4951f9702ae59563ff49300ffebcfa0c586ffd5546436a08304146e429e667ad9be18b86cb376ffaaa8c86d4066ffaaa8c86d405effd5546436a0530055573792c02effd5546436a022b) else
              (if s < 63 then
                0xfac481a610e39cfd83ace17bc498fc9d80f161f794fceb7d8d025f8d00d54033d76588dabe04880d787d0055573792c068ffaaa8c86d4065002aab9bc96059002aab9bc96034a else
                (if s < 64 then
                  0xdcd29b2b6a547efec496af6aee72ffd5546436a06f0055573792c04effaaa8c86d404b002aab9bc96042ffd5546436a03b002aab9bc9602affd5546436a0269 else
                  0xfc9626556f9f90d9936d1ca35384faef2d41da4378fc72ef2cb01274fe03afb4d7e470ffaaa8c86d40610055573792c054ffd5546436a051002aab9bc9604cffd5546436a041002aab9bc96031002aab9bc96028c))) else
            (if s < 67 then
              (if s < 66 then
                0xfdd904190e8496e0f202bd9c448b01f86bab407487041f679231f082ffd5546436a07afc484390e6b276ffd5546436a066ffd5546436a05effaaa8c86d4056ffaaa8c86d4052ffaaa8c86d4046ffd5546436a032ffd5546436a02ed else
                0x100ffebcfa0c59102ae59563ff484d9936d1ca3538104146e429e6679002aab9bc96074fcc0d1f138ff710055573792c05d0055573792c051002aab9bc96044ffd5546436a030a) else
              (if s < 68 then
                0xfac481a610e39700aa94980e059301f86bab40748ad8d408286b3e8701f86bab40748300ffebcfa0c57afa6f2a6e7e2376ffd5546436a066ffd5546436a062ffaaa8c86d405f002aab9bc96056ffaaa8c86d4052ffd5546436a046d else
                (if s < 69 then
                  0xfcc0d1f138ff9cffd5546436a09903e9c2a6d50694d9936d1ca3538d02ae59563ff48900d54033d7657d002aab9bc96069002aab9bc960348 else
                  0xfc72ef2cb01297041f679231f08b01f86bab407486e0f202bd9c4482fdd904190e84765)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfdd904190e849cfc72ef2cb01298fa6f2a6e7e2394d9936d1ca35388fceb7d8d025f7cffd5546436a065002aab9bc960587 else
                0xfe99eb13a18e9adcd29b2b6a548e2) else
              (if s < 73 then
                0xda68ad507ab89100ffebcfa0c584fc9626556f9f80fdf2ddcfacf778fe03afb4d7e474fa6f2a6e7e2370ffd5546436a061002aab9bc9605d008002d35c2055002aab9bc96051002aab9bc96030b else
                (if s < 74 then
                  0xd9936d1ca3539704146e429e669300aa94980e058702ae59563ff47afc6b7ab9a63f76ffd5546436a066ffd5546436a05effd5546436a0528 else
                  0xdb612d2c1a679d03f4bbf668909907de7e9d3d9694fa6f2a6e7e238d03e9c2a6d50688fc9d80f161f77d002aab9bc96068ffaaa8c86d4058ffd5546436a0349))) else
            (if s < 78 then
              (if s < 76 then
                0xd9936d1ca35392fc72ef2cb0128afac481a610e386fdd904190e8482fd40d4c4951f7affd5546436a0630055573792c057002aab9bc960328 else
                (if s < 77 then
                  0x101f86bab40749ce0f202bd9c449903f4bbf6689094fc72ef2cb0128cffd5546436a088fd83ace17bc47cffd5546436a058ffd5546436a0348 else
                  0xdcd29b2b6a549efe99eb13a18e8e2)) else
              (if s < 79 then
                0xfe6b5ad7f0869d01f86bab407498db612d2c1a6794fdd904190e848cfcc0d1f138ff88fac481a610e37cffd5546436a065002aab9bc960588 else
                (if s < 80 then
                  0xfe99eb13a18e9edcd29b2b6a549a2 else
                  0xdb6c863f0be2a01)))))))

theorem rect4_valid : rect4.valid = true := by decide +kernel

end Nematic.Tile.Catalog
