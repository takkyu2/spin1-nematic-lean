module

public import Nematic.ShortRow

/-!
# Four-site actions for tail
-/

@[expose] public section
noncomputable section
namespace Nematic.Tile.Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def tail8 : Block where
  ops := [
    ⟨-202741077259,[(false,2,3),(false,0,1),(true,0,2)],28,false,false,false,(2,0)⟩,
    ⟨195375602754,[(false,0,1),(true,0,2),(false,2,3)],29,false,false,false,(2,0)⟩,
    ⟨-35950107677,[(false,2,3),(false,0,2),(true,0,1)],36,true,false,false,(2,0)⟩,
    ⟨-141638013108,[(true,2,3),(false,0,1),(true,0,2)],48,false,false,false,(2,0)⟩,
    ⟨-179225768228,[(false,0,1),(true,0,2),(true,2,3)],49,false,false,false,(2,0)⟩,
    ⟨-319543664407,[(true,2,3),(false,0,2),(true,0,1)],56,true,false,false,(2,0)⟩,
    ⟨47249332097,[(false,0,2),(true,0,1),(true,2,3)],57,true,false,false,(2,0)⟩,
    ⟨154796523420,[(false,1,0),(false,2,3),(true,2,0)],60,true,false,true,(2,1)⟩,
    ⟨154796523420,[(false,0,1),(false,2,3),(true,2,0)],62,true,false,false,(2,1)⟩,
    ⟨-232243370824,[(false,1,0),(false,2,0),(true,2,3)],72,true,true,true,(2,1)⟩,
    ⟨-146344081943,[(false,2,0),(true,2,3),(false,1,0)],73,true,true,true,(2,1)⟩,
    ⟨154796523420,[(false,0,1),(false,2,0),(true,2,3)],74,true,true,false,(2,1)⟩,
    ⟨-268556747804,[(true,1,0),(false,2,3),(true,2,0)],80,true,false,true,(2,1)⟩,
    ⟨536348358,[(false,2,3),(true,2,0),(true,1,0)],81,true,false,true,(2,1)⟩,
    ⟨161437436580,[(true,0,1),(false,2,3),(true,2,0)],82,true,false,false,(2,1)⟩,
    ⟨161437436580,[(true,1,0),(false,2,0),(true,2,3)],92,true,true,true,(2,1)⟩,
    ⟨161437436580,[(true,0,1),(false,2,0),(true,2,3)],94,true,true,false,(2,1)⟩,
    ⟨-175612306641,[(true,3,2),(true,0,1)],100,false,false,true,(2,2)⟩,
    ⟨-97035892096,[(true,3,2),(false,0,1)],101,false,false,true,(2,2)⟩,
    ⟨-137928340179,[(true,0,1),(false,2,3)],106,true,false,false,(2,0)⟩,
    ⟨-208086635368,[(false,3,2),(false,0,1)],118,false,false,true,(2,2)⟩,
    ⟨-187116362540,[(false,0,2),(true,0,1),(true,0,2)],47,true,false,false,(2,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xff9f1a23d930001 else
                0xff9f1a23d930061) else
              (if s < 3 then
                0xffce5b88c03c6cffbdb97c2b6649001082148e103d00001ff806c638ffa6b4f73304250001ec4a011618ffe70f31068814ff587d548ffe0cffa6f4d227a808ff8e23fb34f604a else
                (if s < 4 then
                  0xff9f1a23d930021 else
                  0xfff887bb20da6d0000c68e363148fff7a134e3e33d00001ff806c638ffe7d5bf3cb924ffe70f31068814ffb766ddfe3d0cff5edfccf38a08ffa6f4d227a8049))) else
            (if s < 7 then
              (if s < 6 then
                0xffd5d3cd9f626effbcf2edf5354affe70f31068842fffff010b0b53effe70f3106883affbedf37f64b2700001ff806c61f00020c4207dc1b00001ff806c616ffb9e74d84730ea else
                0xffea4224f04c6cffc503ace96148fff7a134e3e33d002d9d43230838ff9962bc7eea24ffd45f0f958914ffaf0812e2200cffb766ddfe3d08ff587d548ffe049) else
              (if s < 8 then
                0xfff1ba69cf7272ffc43d1eb3304f002d7d4b1c423effb18cfd42312afff7a134e3e31effe4f11372e41afff7a134e3e316ffb9e74d84730a8 else
                (if s < 9 then
                  0xffe3c9e26d7b78fff20f789e0974ffc7e3463d6b70ffcf3d664ab155000b0047978150ffc7f3358cb64d002d7d4b1c42450018e0dfaa2d40ffb44e71c45b310002c174822a2cffc1a0ac787528ffed4fde8f01210001ec4a01161cffd4b4772fb610e else
                  0xff9f1a23d930361)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xfff7e69719796cffdf05b76f4c48ffb7fb03835d3cffb374b6542024ffd46efee4d418ffd45f0f95890cffe70f31068808ffe70f310688048 else
                0xffde0d2e8caf72fff867c31a146f00148c7c22ca5b000b6a81a22b4effe7d5bf3cb94aff8c7d10169242ffb7a6ce0bc93effa6f4d227a83affdded3685e92b0000c68e363126fff7a134e3e30f00001ff806c60ac) else
              (if s < 13 then
                0x10003c29aeb1e6cffd6454fcedc48ffcc976ef57238ffaab44eb3b024ffd46efee4d4150001ec4a0116046 else
                (if s < 14 then
                  0x10003e292f1e472fff04e5a338d6effe70f3106885affd6454fcedc4effc6db76ac054affa6d4da20e242ff840e55ab2a3eff8de40b276a3affaab44eb3b02affb43b448a5126ffa8ddfdc9a81affe4f11372e40f00020c4207dc0ad else
                  0x1000ec2e2829f78ffe8ed7e1d6a75000b0047978171002d7d4b1c425cffe1658f6d235500168ac1407251000b203f9e474cfffa14ba11b444ffb5b4964b3130ffe8ed7e1d6a2d000b0047978128ffd46efee4d4210001ec4a011610d))) else
            (if s < 17 then
              (if s < 16 then
                0x100001ff806c672ffe65f91fe686efffff010b0b55affeeae6dcb3a4affb766ddfe3d42ffaf280ae8e63eff56711288223affeebe5d1a8526fff7a134e3e30f00001ff806c60aa else
                0xffe70f31068878ffd506ffeadc74ffdef5c82001710018e0dfaa2d60fff7a134e3e354fffe79e3726450ffd6a6ec532f4cffd0dbe32d8a40ffedf7cee4542cffb374b6542028ffd46efee4d41cffed4fde8f0110c) else
              (if s < 18 then
                0xffedf7cee4547affdded3685e9770010a20c94d666fff7c12ceaa96300253e7806eb5f0006d8ae8e8157000b6a81a22b52ffe5784e9f9f46ffedf7cee45432ffdded3685e92ea else
                (if s < 19 then
                  0xff3978c6dd046cff881b72d328490006d8ae8e813d000b6a81a22b38fee64477daf824ffaab44eb3b018ffb374b6542014ff9962bc7eea0cffe7d5bf3cb908ffa6b4f7330404a else
                  0xffedf7cee4547eff539a60df3772ffd6454fcedc5aff6d52da170c4effd6454fcedc43000b6a81a22b3eff5c8a71b7fc2affeebe5d1a851effb43b448a511b0000c68e363116ffbedf37f64b0ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xffe3c9e26d7b91000ec2e2829f84ffe70f31068880feb989bc5d8478ff791f4a6eff74ff58963e8f9b70ffedf7cee45461000b004797815cff403c9b37a454ffc439f0e56050ffba003784104d00168ac1407244fff7a134e3e340fee26faea64930ffba003784102cffc5c70d51c228ffb374b6542021000b004797811cffc1a0ac7875113 else
                0xffdded3685e97eff57c8f56bfd6effdf05b76f4c5aff6ec910f9814affe7d5bf3cb942ffeeae6dcb3a3effc6db76ac053aff5c8a71b7fc26ffaab44eb3b01affdded3685e916ffb18cfd42310eb) else
              (if s < 23 then
                0xfff20f789e0990ffe8ed7e1d6a84ffd506ffeadc80ff791f4a6eff78fedfe99a3ee874ff4d75fef15470ffdf05b76f4c60ffe14597665d5cffaeffefec8f54ff0e00afc17550ffafc67e22c04cffe1658f6d2344ffd6a6ec532f40ffae3961b65e30ff8109cd4b5e2cffba0037841028ffedf7cee45420ffe8ed7e1d6a1d0002c174822a113 else
                (if s < 24 then
                  0xfff1ba69cf7292ffde0d2e8caf8b0003e292f1e48700001ff806c682ff539a60df377affdfcc45a57d66ffeebe5d1a85630000c68e36315eff6db090101e56ffdf05b76f4c46ff9eb570ff3d32ffdded3685e922c else
                  0xffc7e3463d6b91000b0047978184ffdef5c8200180ff58963e8f9b78ff4d75fef15474fe6a944e7bba70ffe8ed7e1d6a5cffae3961b65e54ffb939a94ddf50ff4ecde1d52f4d000b203f9e4744fffe79e3726440ffae3961b65e30ffae3961b65e2cfee26faea64928ffb5b4964b311cffb44e71c45b111))) else
            (if s < 27 then
              (if s < 26 then
                0xffd5d3cd9f6296fff867c31a148afff04e5a338d86ffe65f91fe6882ff57c8f56bfd76ffdded3685e962ffd6454fcedc5eff8505592c8452ffd6454fcedc46ff9eb570ff3d2effedf7cee45422b else
                0xffce5b88c03c9cfff887bb20da98ffea4224f04c94fff7e69719798d0003c29aeb1e88ff3978c6dd047cffdded3685e968ffedf7cee45464ff9eb570ff3d58ff6a9a76697a34a) else
              (if s < 28 then
                0xff9f1a23d930121 else
                (if s < 29 then
                  0xffdded3685e96cffdded3685e949000b6a81a22b24ffcc976ef57219002d9d4323080d00001ff806c60900001ff806c6047 else
                  0x10010a20c94d67effdfcc45a57d72ffd46efee4d45affc4bd5918614f00001ff806c64affd46efee4d442ffc6db76ac052aff56711288221eff8de40b276a1affa6f4d227a816ffe70f3106880ab)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xffedf7cee4546cffedf7cee454490006d8ae8e8124ffb7fb03835d14fff7a134e3e30cfff7a134e3e309001082148e10047 else
                0xfff7c12ceaa97effeebe5d1a8572ffdded3685e96effe65f91fe684effde0d2e8caf4affeeae6dcb3a2b000b6a81a22b26ffaf280ae8e61eff840e55ab2a1affb7a6ce0bc917002d7d4b1c420efffff010b0b50ac) else
              (if s < 33 then
                0x10018e0dfaa2d80ffedf7cee45478ffdf05b76f4c74ffd46efee4d45cffd506ffeadc54ffb364c704d550ffe70f3106884cffd46efee4d444fffe79e3726430ffd6a6ec532f2cfff7a134e3e328ffd0dbe32d8a210018e0dfaa2d10d else
                (if s < 34 then
                  0x100253e7806eb7f0000c68e363172ffd6454fcedc6effd46efee4d45afff867c31a144effd85191d6b84affd46efee4d43affe7d5bf3cb92affd6454fcedc26ffb766ddfe3d1effa6d4da20e21aff8c7d10169216ffe70f3106880ad else
                  0x1002d7d4b1c4285000b0047978178ffe14597665d74ffe8ed7e1d6a70ffd46efee4d461000b0047978154ffe331e1677350ffe8ed7e1d6a4cffd46efee4d441000b203f9e4730ffe1658f6d232d00168ac1407228fffa14ba11b41d002d7d4b1c4210e))) else
            (if s < 37 then
              (if s < 36 then
                0x100148c7c22ca8affe70f31068886fffff010b0b582ffd6454fcedc7affdf05b76f4c76ffd46efee4d466ffd46efee4d45effd83199cff256ffcc5595fe4d52ffa8ddfdc9a846ffd6454fcedc32ffdf05b76f4c2effe5784e9f9f22d else
                0xff9eb570ff3d6cff71ea8f6e3048ffedf7cee4543cffdded3685e938ff881b72d32824ffd6454fcedc18ffdf05b76f4c14ffc503ace9610d0000c68e363108ffbdb97c2b6604a) else
              (if s < 38 then
                0x10006d8ae8e817eff6db090101e72ffd83199cff25aff0de7c5c1d84effd85191d6b842ffde0d2e8caf3f00001ff806c63aff6ec910f9812affeeae6dcb3a1effc6db76ac051affe7d5bf3cb916ffbcf2edf5350ac else
                (if s < 39 then
                  0xffcf3d664ab190ffe1658f6d2384fff7a134e3e380ff403c9b37a478ffaeffefec8f74ffae3961b65e70ffd506ffeadc61000b004797815cfedfe99a3ee854ff58963e8f9b50ff6dff0ad0b84cffe8ed7e1d6a44ffe70f31068840ff4ecde1d52f30ffafc67e22c02cffba0037841028ffd6a6ec532f21000b203f9e471cffc7f3358cb6113 else
                  0x1000b6a81a22b7eff8505592c846effcc5595fe4d5aff0de7c5c1d84afff867c31a1442ffe65f91fe683effc4bd5918613aff6d52da170c26ffd6454fcedc1b000b6a81a22b16ffc43d1eb3300eb)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1000b004797819100168ac1407284fffe79e3726480ffc439f0e56078ff0e00afc17574ffb939a94ddf70ffb364c704d560ffe331e167735cff58963e8f9b54fded126e63fe50ff58963e8f9b4cffe331e1677344ffb364c704d540ffb939a94ddf30ff0e00afc1752cffc439f0e56028fffe79e372642100168ac140721d000b00479781113 else
                0xffc43d1eb33093000b6a81a22b8affd6454fcedc86ff6d52da170c7affc4bd59186166ffe65f91fe6862fff867c31a145eff0de7c5c1d856ffcc5595fe4d46ff8505592c8433000b6a81a22b22b) else
              (if s < 43 then
                0xffc7f3358cb691000b203f9e4784ffd6a6ec532f80ffba0037841078ffafc67e22c074ff4ecde1d52f70ffe70f31068860ffe8ed7e1d6a5cff6dff0ad0b854ff58963e8f9b50fedfe99a3ee84d000b0047978144ffd506ffeadc40ffae3961b65e30ffaeffefec8f2cff403c9b37a428fff7a134e3e320ffe1658f6d231cffcf3d664ab1113 else
                (if s < 44 then
                  0xffbcf2edf53596ffe7d5bf3cb98affc6db76ac0586ffeeae6dcb3a82ff6ec910f9817700001ff806c666ffde0d2e8caf62ffd85191d6b85eff0de7c5c1d852ffd83199cff246ff6db090101e2f0006d8ae8e8122c else
                  0xffbdb97c2b669d0000c68e363198ffc503ace96194ffdf05b76f4c8cffd6454fcedc88ff881b72d3287cffdded3685e968ffedf7cee45464ff71ea8f6e3058ff9eb570ff3d34a))) else
            (if s < 47 then
              (if s < 46 then
                0xffe5784e9f9f7effdf05b76f4c72ffd6454fcedc6effa8ddfdc9a85affcc5595fe4d4effd83199cff24affd46efee4d442ffd46efee4d43affdf05b76f4c2affd6454fcedc26fffff010b0b51effe70f3106881b00148c7c22ca16d else
                0x1002d7d4b1c4290fffa14ba11b48500168ac1407278ffe1658f6d2375000b203f9e4770ffd46efee4d460ffe8ed7e1d6a54ffe331e1677351000b004797814cffd46efee4d440ffe8ed7e1d6a30ffe14597665d2d000b0047978129002d7d4b1c421ce) else
              (if s < 48 then
                0xffe70f31068896ff8c7d1016928affa6d4da20e286ffb766ddfe3d82ffd6454fcedc7affe7d5bf3cb976ffd46efee4d466ffd85191d6b856fff867c31a1452ffd46efee4d446ffd6454fcedc330000c68e36312f00253e7806eb22d else
                (if s < 49 then
                  0x10018e0dfaa2d90ffd0dbe32d8a80fff7a134e3e378ffd6a6ec532f74fffe79e3726470ffd46efee4d45cffe70f31068854ffb364c704d550ffd506ffeadc4cffd46efee4d444ffdf05b76f4c2cffedf7cee454290018e0dfaa2d20d else
                  0xfffff010b0b597002d7d4b1c4292ffb7a6ce0bc98aff840e55ab2a86ffaf280ae8e683000b6a81a22b7affeeae6dcb3a76ffde0d2e8caf56ffe65f91fe6852ffdded3685e932ffeebe5d1a852efff7c12ceaa922c)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1001082148e109cfff7a134e3e398fff7a134e3e394ffb7fb03835d8d0006d8ae8e817cffedf7cee45458ffedf7cee454347 else
                0xffe70f31068896ffa6f4d227a88aff8de40b276a86ff567112882282ffc6db76ac0576ffd46efee4d45f00001ff806c656ffc4bd59186152ffd46efee4d446ffdfcc45a57d2f0010a20c94d622b) else
              (if s < 53 then
                0x100001ff806c69d00001ff806c699002d9d43230894ffcc976ef57289000b6a81a22b7cffdded3685e958ffdded3685e9347 else
                (if s < 54 then
                  0xff9f1a23d9308e1 else
                  0xff6a9a76697a6cff9eb570ff3d48ffedf7cee4543cffdded3685e938ff3978c6dd04250003c29aeb1e18fff7e697197914ffea4224f04c0cfff887bb20da08ffce5b88c03c04a))) else
            (if s < 57 then
              (if s < 56 then
                0xffedf7cee4547eff9eb570ff3d72ffd6454fcedc5aff8505592c844effd6454fcedc42ffdded3685e93eff57c8f56bfd2affe65f91fe681efff04e5a338d1afff867c31a1416ffd5d3cd9f620ab else
                0xffb44e71c45b90ffb5b4964b3184fee26faea64978ffae3961b65e74ffae3961b65e70fffe79e3726461000b203f9e475cff4ecde1d52f54ffb939a94ddf50ffae3961b65e4cffe8ed7e1d6a44fe6a944e7bba30ff4d75fef1542cff58963e8f9b28ffdef5c8200121000b004797811cffc7e3463d6b111) else
              (if s < 58 then
                0xffdded3685e97eff9eb570ff3d6effdf05b76f4c5aff6db090101e4b0000c68e363142ffeebe5d1a853effdfcc45a57d3aff539a60df372700001ff806c61f0003e292f1e41affde0d2e8caf16fff1ba69cf720ec else
                (if s < 59 then
                  0x10002c174822a90ffe8ed7e1d6a84ffedf7cee45480ffba0037841078ff8109cd4b5e74ffae3961b65e70ffd6a6ec532f60ffe1658f6d235cffafc67e22c054ff0e00afc17550ffaeffefec8f4cffe14597665d44ffdf05b76f4c40ff4d75fef15430fedfe99a3ee82cff791f4a6eff28ffd506ffeadc20ffe8ed7e1d6a1cfff20f789e09113 else
                  0xffb18cfd423192ffdded3685e98affaab44eb3b086ff5c8a71b7fc7affc6db76ac0566ffeeae6dcb3a62ffe7d5bf3cb95eff6ec910f98156ffdf05b76f4c46ff57c8f56bfd32ffdded3685e922b))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffc1a0ac787591000b0047978184ffb374b6542080ffc5c70d51c278ffba0037841074fee26faea64970fff7a134e3e36100168ac140725cffba0037841054ffc439f0e56050ff403c9b37a44d000b0047978144ffedf7cee45440ff58963e8f9b30ff791f4a6eff2cfeb989bc5d8428ffe70f31068821000ec2e2829f1cffe3c9e26d7b113 else
                0xffbedf37f64b970000c68e36318affb43b448a5186ffeebe5d1a8582ff5c8a71b7fc77000b6a81a22b62ffd6454fcedc5eff6d52da170c52ffd6454fcedc46ff539a60df372effedf7cee45422b) else
              (if s < 63 then
                0xffa6b4f733049cffe7d5bf3cb998ff9962bc7eea94ffb374b654208cffaab44eb3b088fee64477daf87d000b6a81a22b690006d8ae8e8164ff881b72d32858ff3978c6dd0434a else
                (if s < 64 then
                  0xffdded3685e972ffedf7cee4546effe5784e9f9f5b000b6a81a22b4f0006d8ae8e814b00253e7806eb42fff7c12ceaa93f0010a20c94d63affdded3685e92affedf7cee45426a else
                  0xffed4fde8f0190ffd46efee4d484ffb374b6542078ffedf7cee45474ffd0dbe32d8a60ffd6a6ec532f54fffe79e3726450fff7a134e3e34d0018e0dfaa2d40ffdef5c8200130ffd506ffeadc2cffe70f31068828c))) else
            (if s < 67 then
              (if s < 66 then
                0x100001ff806c696fff7a134e3e392ffeebe5d1a857aff567112882266ffaf280ae8e662ffb766ddfe3d5effeeae6dcb3a56fffff010b0b546ffe65f91fe683300001ff806c62ea else
                0x10001ec4a011690ffd46efee4d481000b0047978178ffe8ed7e1d6a74ffb5b4964b3170fffa14ba11b45d000b203f9e475500168ac1407250ffe1658f6d234d002d7d4b1c4245000b0047978130ffe8ed7e1d6a2d000ec2e2829f28d) else
              (if s < 68 then
                0x100020c4207dc96ffe4f11372e492ffa8ddfdc9a886ffb43b448a517affaab44eb3b076ff8de40b276a66ff840e55ab2a62ffa6d4da20e25effc6db76ac0556ffd6454fcedc52ffe70f31068846fff04e5a338d330003e292f1e42ed else
                (if s < 69 then
                  0x10001ec4a01169cffd46efee4d48cffaab44eb3b07cffcc976ef57268ffd6454fcedc590003c29aeb1e346 else
                  0x100001ff806c696fff7a134e3e3930000c68e36317affdded3685e976ffa6f4d227a866ffb7a6ce0bc962ff8c7d1016925effe7d5bf3cb957000b6a81a22b5300148c7c22ca46fff867c31a1432ffde0d2e8caf2ec)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffe70f3106889cffe70f31068898ffd45f0f958994ffd46efee4d488ffb374b654207cffb7fb03835d64ffdf05b76f4c58fff7e6971979348 else
                0xff9f1a23d9306a1) else
              (if s < 73 then
                0xffd4b4772fb6910001ec4a011684ffed4fde8f0180ffc1a0ac7875790002c174822a74ffb44e71c45b710018e0dfaa2d61002d7d4b1c425cffc7f3358cb655000b0047978150ffcf3d664ab14cffc7e3463d6b30fff20f789e092cffe3c9e26d7b28e else
                (if s < 74 then
                  0xffb9e74d847396fff7a134e3e38affe4f11372e486fff7a134e3e382ffb18cfd423177002d7d4b1c4262ffc43d1eb33052fff1ba69cf722e8 else
                  0xff587d548ffe9cffb766ddfe3d98ffaf0812e22094ffd45f0f95898cff9962bc7eea7d002d9d43230868fff7a134e3e364ffc503ace96158ffea4224f04c349))) else
            (if s < 78 then
              (if s < 76 then
                0xffb9e74d84739300001ff806c68b00020c4207dc8700001ff806c682ffbedf37f64b7affe70f31068866fffff010b0b562ffe70f3106885effbcf2edf53556ffd5d3cd9f6232a else
                (if s < 77 then
                  0xffa6f4d227a89cff5edfccf38a98ffb766ddfe3d94ffe70f3106888cffe7d5bf3cb97d00001ff806c668fff7a134e3e3650000c68e363158fff887bb20da349 else
                  0xff9f1a23d9309e1)) else
              (if s < 79 then
                0xff8e23fb34f69cffa6f4d227a898ff587d548ffe94ffe70f3106888d0001ec4a011688ffa6b4f733047d00001ff806c669001082148e1064ffbdb97c2b6658ffce5b88c03c34a else
                (if s < 80 then
                  0xff9f1a23d9309a1 else
                  0xff9f1a23d930a01)))))))

theorem tail8_valid : tail8.valid = true := by decide +kernel

def tail9 : Block where
  ops := [
    ⟨131820947736,[(false,2,3),(false,1,0),(true,1,2)],28,false,true,false,(3,0)⟩,
    ⟨250240701221,[(false,1,0),(true,1,2),(false,2,3)],29,false,true,false,(3,0)⟩,
    ⟨-51318667507,[(false,2,3),(false,1,2),(true,1,0)],36,true,false,true,(3,0)⟩,
    ⟨55653200465,[(false,1,2),(true,1,0),(false,2,3)],37,true,false,true,(3,0)⟩,
    ⟨-126909938570,[(true,2,3),(false,1,0),(true,1,2)],48,false,true,false,(3,0)⟩,
    ⟨-101812355644,[(false,1,0),(true,1,2),(true,2,3)],49,false,true,false,(3,0)⟩,
    ⟨46862978920,[(true,2,3),(false,1,2),(true,1,0)],56,true,false,true,(3,0)⟩,
    ⟨-30733943466,[(false,1,2),(true,1,0),(true,2,3)],57,true,false,true,(3,0)⟩,
    ⟨-154796523420,[(false,2,3),(true,2,1),(false,0,1)],61,true,false,false,(3,1)⟩,
    ⟨-154796523420,[(false,2,3),(true,2,1),(false,1,0)],63,true,false,true,(3,1)⟩,
    ⟨-116170607831,[(false,0,1),(false,2,1),(true,2,3)],72,true,true,false,(3,1)⟩,
    ⟨22654135204,[(false,2,1),(true,2,3),(false,0,1)],73,true,true,false,(3,1)⟩,
    ⟨-154796523420,[(false,2,1),(true,2,3),(false,1,0)],75,true,true,true,(3,1)⟩,
    ⟨38224673832,[(true,0,1),(false,2,3),(true,2,1)],80,true,false,false,(3,1)⟩,
    ⟨58641604932,[(false,2,3),(true,2,1),(true,0,1)],81,true,false,false,(3,1)⟩,
    ⟨-137638665195,[(true,3,2),(true,1,0)],100,false,true,true,(3,2)⟩,
    ⟨64207201076,[(true,3,2),(false,1,0)],101,false,true,true,(3,2)⟩,
    ⟨-206283573032,[(true,1,0),(false,2,3)],106,true,false,true,(3,0)⟩,
    ⟨-307316937302,[(false,3,2),(false,1,0)],118,false,true,true,(3,2)⟩,
    ⟨187116362540,[(true,1,0),(false,1,2),(true,1,0)],44,true,false,true,(3,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xff70e4f75b54001 else
                0xff70e4f75b54061) else
              (if s < 3 then
                0xffcc0b427c936cffd82874405548ffffd5a2f5313cfff40d2b470d39000cb526f7e62500279782454019000cf530725114ff90678f772b0cfff81572e16608fff917ce9ac404a else
                (if s < 4 then
                  0xff70e4f75b54021 else
                  0x1000c9dbb77b96d000ae9404f6849000da74fe1443cfff40d2b470d390020c4cefde1250008e65e3c2819000cf530725115000da0c545740cff67f80e835c08fff81572e16604a))) else
            (if s < 7 then
              (if s < 6 then
                0xffbf6d8704da6effcd3f33f0ed4b000cf530725142ffff2383863e3f000cf53072513affebf057fa0526fff40d2b470d1f0012be4f50251afff40d2b470d16ff81c46e78590ea else
                0xffeefe26b14f6cffce98877fe649000da74fe1443d0012be4f502538ffd6a269424c250008e65e3c2818ffff2383863e1500242e7362e00d000da0c5457408ff90678f772b04a) else
              (if s < 8 then
                0xffe2606b399672ffc3af47307e4f0008e65e3c28430027978245403f0008e65e3c283affb5dd9a446b2b000da74fe1441effffd5a2f5311b000da74fe14416ff81c46e78590aa else
                (if s < 9 then
                  0xfff11417256579000eb3abebcf74ffce2132f0a970ffbc87646dd454fff8d81d3d5650ffc617512e434d001eb124091844fff22e5313ed40ffb06a32aa1230fffa8c9865a72cffe67cf05fac28fff22e5313ed21001eb12409181cff92a3e5955e10e else
                  0xff70e4f75b54361)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffda79d5d1b16cffe84b82bdc448ff63134a6f413cffe84b82bdc424ffff2383863e0d000cf530725109000cf5307251047 else
                0xffe3ea1cc99e73000da74fe1446f00348cb2b7915b00177473c7d14f000cf53072514aff2c7ab9d95142ff95b2bb610e3effa0f370ab0e3affefdcf182912b0057220236581f0057220236581b00572202365817000da74fe1440efff40d2b470d0ae) else
              (if s < 13 then
                0x1000124b80d8e6cffe27394047648ff8f961b646c38ffe273940476250008e65e3c280d0008e65e3c2809002797824540047 else
                (if s < 14 then
                  0x100001b23a40372ffe82125b2f56f0015db8eae795afff6433290064efff540b330154affbeb301dc5142ff39458d40d33effc2c1d4127a3affed5cd453de2affe84b82bdc4270057220236581f0057220236581b00572202365816ffffd5a2f5310f0012be4f50250af else
                  0x1000a0b1649b678ffedda0f6f51750008e65e3c2871001eb12409185cffd680bf4b8354fff7b200834e50fff40d2b470d4cffae473f6d8444ffe27394047630ffe4f3b133292d001eb124091810b))) else
            (if s < 17 then
              (if s < 16 then
                0xfffef66b967572ffeee3030d4c6f000809e1c2665b0013cf9e8b904effe05f36b2464affb67ec30f1c42ffaf4cdffb453eff1da0dfb4863b000ae9404f682affe13bb32c08270057220236581f0057220236581b00572202365817000da74fe1440efff40d2b470d0af else
                0x10005cd4dafa778ffe70900dbaf74ffe04723815870fff22e5313ed6100067f6d1e9a54ffd9e9735e8f50ffeecaefdc5e4cff55419d832e40fff8d81d3d5630ffda13d0695e2cffe1239ffb1a28fff22e5313ed10c) else
              (if s < 18 then
                0xffe13bb32c087affe4f3b1332976fff3e2ce3c3e670001b47b2851630020659f31695effd36a063ff5570003a4d53c4152ff81c46e785946ffe13bb32c0832ffe4f3b133292ea else
                (if s < 19 then
                  0xff309901e02c6cffe8a52f08a248ffd36a063ff53d0003a4d53c4138ffb36445cadc24ffe27394047618ffe84b82bdc414ffd6a269424c0d0020c4cefde109000cb526f7e604a else
                  0xffe13bb32c087eff74e378e27372ffe2739404765affc408f37b5c4efff6433290064300177473c7d13f0013cf9e8b903affe8a52f08a22affe13bb32c081effe84b82bdc41affebf057fa050ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xfff11417256591000a0b1649b6850005cd4dafa780feca8ebc023e78ff67b6100c7774ff7b2aad9d6270ffda13d0695e60ffb01ecf159954ffb8c04e858050ffbfe831482a4cfff7b200834e4500067f6d1e9a40ffc9a02473133100170a337e822d00170a337e8228ffe1239ffb1a20ffe67cf05fac111 else
                0xffe4f3b133297eff4a80989f756effe84b82bdc45affd370cef5194b000cf530725142ffe05f36b2463efff540b330153affe8a52f08a227000ae9404f681effed5cd453de1affefdcf1829116ffb5dd9a446b0ec) else
              (if s < 23 then
                0x1000eb3abebcf90ffedda0f6f5184ffe70900dbaf80ff67b6100c7778feeea455db9674ff734de3cac570ffe1239ffb1a60ffe2739404765cffd5bab1e6fa54ff727e223cbb50ffcad17197924cffd680bf4b8344ffeecaefdc5e41001acb910b40310034f04bc4ea2d00170a337e8228ffda13d0695e20ffe4f3b133291cfffa8c9865a7113 else
                (if s < 24 then
                  0xffe2606b399692ffe3ea1cc99e8b00001b23a40386fffef66b967582ff74e378e2737affe84b82bdc466ffe13bb32c0862ffd018fd6a7e56ffe84b82bdc446ffe4157ca59932ffe4f3b1332922b else
                  0xffce2132f0a9910008e65e3c2884ffe04723815880ff7b2aad9d6278ff734de3cac574fe8cf8a2f8de70fff8d81d3d5660ffe4f3b133295cffc3a98ed4e854ffb1986bc2d650ffa02d9cb5b44cfff40d2b470d44ffd9e9735e8f41001e8cee97fe31001acb910b402cffc9a024731328fff8d81d3d5620ffe2739404761cffb06a32aa12113))) else
            (if s < 27 then
              (if s < 26 then
                0xffbf6d8704da97000da74fe1448affe82125b2f586ffeee3030d4c82ff4a80989f7577000ae9404f6866ffefdcf1829162ffed5cd453de5effc2d112a2ee52ffe27394047646ffe4157ca5992effe13bb32c0822c else
                0xffcc0b427c939d000c9dbb77b998ffeefe26b14f94ffda79d5d1b18d000124b80d8e88ff309901e02c7cffe4f3b1332968ffe13bb32c0864ffe4157ca59958ffaa44e104ca34a) else
              (if s < 28 then
                0xff70e4f75b54121 else
                (if s < 29 then
                  0xffe4f3b133296cffe4f3b13329490003a4d53c4124ff8f961b646c190012be4f50250cfff40d2b470d08fff40d2b470d047 else
                  0xfff3e2ce3c3e7effe84b82bdc473000ae9404f686effe82125b2f54efffef66b96754b005722023658430057220236583f0057220236583afff540b330152b0013cf9e8b9026ff1da0dfb4861effc2c1d4127a1affa0f370ab0e170008e65e3c280f000cf53072510af)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xffe13bb32c086cffe13bb32c0848ffd36a063ff524ff63134a6f4115000da74fe1440d000da74fe14408ffffd5a2f531047 else
                0x10001b47b28517effe13bb32c0872ffefdcf182916effeee3030d4c4effe3ea1cc99e4b005722023658430057220236583f0057220236583affe05f36b2462b00177473c7d126ffaf4cdffb451eff39458d40d31aff95b2bb610e170027978245400effff2383863e0af) else
              (if s < 33 then
                0xfff22e5313ed80ffda13d0695e78ffe1239ffb1a74fff8d81d3d5670ffe70900dbaf54ffe047238158510005cd4dafa74cffd9e9735e8f30ffeecaefdc5e2d00067f6d1e9a28ff55419d832e20fff22e5313ed10c else
                (if s < 34 then
                  0x10020659f31697effed5cd453de6f000da74fe1444f00001b23a4034b005722023658430057220236583f0057220236583b000cf53072512afff64332900626ffb67ec30f1c1effbeb301dc511aff2c7ab9d951170008e65e3c280f000cf53072510ae else
                  0x1001eb124091884ffe27394047674ffe4f3b13329710008e65e3c2855000a0b1649b650ffedda0f6f514cfff40d2b470d30ffd680bf4b832cfff7b200834e28ffae473f6d841d001eb124091810b))) else
            (if s < 37 then
              (if s < 36 then
                0x100348cb2b7918b0015db8eae7987000809e1c26682ffe2739404767affe84b82bdc477000124b80d8e56ffda79d5d1b152ffe27394047632ffe84b82bdc42eff81c46e785922a else
                0xffe4157ca5996cff8ecb0fa1bc48ffe13bb32c083cffe4f3b1332938ffe8a52f08a224ffe27394047618ffe84b82bdc414ffce98877fe60d000ae9404f6808ffd82874405504a) else
              (if s < 38 then
                0xffd36a063ff57effd018fd6a7e73000124b80d8e5aff309901e02c4f00001b23a40342ffe3ea1cc99e3efffef66b96753affd370cef5192affe05f36b2461efff540b330151b000cf530725116ffcd3f33f0ed0ac else
                (if s < 39 then
                  0xffbc87646dd490ffd680bf4b838500067f6d1e9a80ffb01ecf159978ffd5bab1e6fa74ffc3a98ed4e870ffe70900dbaf610008e65e3c285cff45c65811ee54ffd24cafd3ba50ffb6fb4870324cffedda0f6f51450005cd4dafa740ffa02d9cb5b430ffcad17197922cffbfe831482a28ffeecaefdc5e20fff40d2b470d1cffc617512e43113 else
                  0x10003a4d53c417effc2d112a2ee6effda79d5d1b15aff309901e02c4b000da74fe14442ffeee3030d4c3effe82125b2f53affc408f37b5c270013cf9e8b901efff6433290061b00177473c7d116ffc3af47307e0ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xfff8d81d3d5690fff7b200834e84ffd9e9735e8f80ffb8c04e858078ff727e223cbb74ffb1986bc2d670ffe04723815861000a0b1649b65cffd24cafd3ba54fec0050b55de50ffd24cafd3ba4d000a0b1649b644ffe04723815840ffb1986bc2d630ff727e223cbb2cffb8c04e858028ffd9e9735e8f20fff7b200834e1cfff8d81d3d56113 else
                0xffc3af47307e9300177473c7d18afff643329006870013cf9e8b9082ffc408f37b5c7affe82125b2f566ffeee3030d4c63000da74fe1445eff309901e02c56ffda79d5d1b146ffc2d112a2ee330003a4d53c4122c) else
              (if s < 43 then
                0xffc617512e4390fff40d2b470d84ffeecaefdc5e80ffbfe831482a78ffcad171979274ffa02d9cb5b4710005cd4dafa760ffedda0f6f515cffb6fb48703254ffd24cafd3ba50ff45c65811ee4d0008e65e3c2844ffe70900dbaf40ffc3a98ed4e830ffd5bab1e6fa2cffb01ecf15992900067f6d1e9a20ffd680bf4b831cffbc87646dd4113 else
                (if s < 44 then
                  0xffcd3f33f0ed97000cf53072518afff540b3301586ffe05f36b24682ffd370cef51976fffef66b967566ffe3ea1cc99e6300001b23a4035eff309901e02c53000124b80d8e46ffd018fd6a7e2effd36a063ff522c else
                  0xffd8287440559d000ae9404f6898ffce98877fe694ffe84b82bdc48cffe27394047688ffe8a52f08a27cffe4f3b1332968ffe13bb32c0864ff8ecb0fa1bc58ffe4157ca59934a))) else
            (if s < 47 then
              (if s < 46 then
                0xff81c46e78597effe84b82bdc472ffe2739404766effda79d5d1b14f000124b80d8e4affe84b82bdc42affe27394047627000809e1c2661f0015db8eae791b00348cb2b79116a else
                0x1001eb124091890ffae473f6d8484fff7b200834e78ffd680bf4b8374fff40d2b470d70ffedda0f6f5155000a0b1649b6510008e65e3c284cffe4f3b1332930ffe2739404762d001eb12409181cb) else
              (if s < 48 then
                0x1000cf5307251970008e65e3c2892ff2c7ab9d9518affbeb301dc5186ffb67ec30f1c82fff6433290067b000cf53072517700572202365867005722023658630057220236585f00001b23a40357000da74fe14452ffed5cd453de330020659f316922e else
                (if s < 49 then
                  0xfff22e5313ed90ff55419d832e8100067f6d1e9a78ffeecaefdc5e74ffd9e9735e8f710005cd4dafa754ffe04723815850ffe70900dbaf4cfff8d81d3d5630ffe1239ffb1a2cffda13d0695e28fff22e5313ed20c else
                  0xffff2383863e9700279782454092ff95b2bb610e8aff39458d40d386ffaf4cdffb458300177473c7d17affe05f36b2467700572202365867005722023658630057220236585effe3ea1cc99e56ffeee3030d4c52ffefdcf1829132ffe13bb32c082f0001b47b285122f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffffd5a2f5319d000da74fe14499000da74fe14494ff63134a6f418cffd36a063ff57cffe13bb32c0858ffe13bb32c08347 else
                0x1000cf5307251970008e65e3c2892ffa0f370ab0e8affc2c1d4127a86ff1da0dfb486830013cf9e8b907afff540b330157700572202365867005722023658630057220236585efffef66b967556ffe82125b2f553000ae9404f6832ffe84b82bdc42efff3e2ce3c3e22f) else
              (if s < 53 then
                0xfff40d2b470d9cfff40d2b470d990012be4f502594ff8f961b646c890003a4d53c417cffe4f3b1332958ffe4f3b13329347 else
                (if s < 54 then
                  0xff70e4f75b548e1 else
                  0xffaa44e104ca6cffe4157ca59948ffe13bb32c083cffe4f3b1332938ff309901e02c25000124b80d8e18ffda79d5d1b114ffeefe26b14f0d000c9dbb77b908ffcc0b427c9304a))) else
            (if s < 57 then
              (if s < 56 then
                0xffe13bb32c087effe4157ca59972ffe2739404765affc2d112a2ee4effed5cd453de42ffefdcf182913f000ae9404f683aff4a80989f752affeee3030d4c1effe82125b2f51b000da74fe14416ffbf6d8704da0ac else
                0xffb06a32aa1290ffe27394047684fff8d81d3d5680ffc9a024731379001acb910b4075001e8cee97fe70ffd9e9735e8f60fff40d2b470d5cffa02d9cb5b454ffb1986bc2d650ffc3a98ed4e84cffe4f3b1332944fff8d81d3d5640fe8cf8a2f8de30ff734de3cac52cff7b2aad9d6228ffe047238158210008e65e3c281cffce2132f0a9113) else
              (if s < 58 then
                0xffe4f3b133297effe4157ca5996effe84b82bdc45affd018fd6a7e4affe13bb32c083effe84b82bdc43aff74e378e27326fffef66b96751f00001b23a4031affe3ea1cc99e16ffe2606b39960eb else
                (if s < 59 then
                  0xfffa8c9865a790ffe4f3b1332984ffda13d0695e8100170a337e82790034f04bc4ea75001acb910b4070ffeecaefdc5e60ffd680bf4b835cffcad171979254ff727e223cbb50ffd5bab1e6fa4cffe27394047644ffe1239ffb1a40ff734de3cac530feeea455db962cff67b6100c7728ffe70900dbaf20ffedda0f6f511d000eb3abebcf113 else
                  0xffb5dd9a446b92ffefdcf182918affed5cd453de87000ae9404f6882ffe8a52f08a27afff540b3301566ffe05f36b24663000cf53072515effd370cef51956ffe84b82bdc446ff4a80989f7532ffe4f3b1332922c))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffe67cf05fac90ffe1239ffb1a8100170a337e827900170a337e8274ffc9a02473137100067f6d1e9a60fff7b200834e5cffbfe831482a54ffb8c04e858050ffb01ecf15994cffda13d0695e40ff7b2aad9d6230ff67b6100c772cfeca8ebc023e290005cd4dafa721000a0b1649b61cfff114172565111 else
                0xffebf057fa0596ffe84b82bdc486ffe13bb32c0882ffe8a52f08a2770013cf9e8b906700177473c7d162fff6433290065effc408f37b5c52ffe27394047646ff74e378e2732effe13bb32c0822b) else
              (if s < 63 then
                0x1000cb526f7e69d0020c4cefde198ffd6a269424c94ffe84b82bdc48cffe27394047688ffb36445cadc7d0003a4d53c4168ffd36a063ff564ffe8a52f08a258ff309901e02c34a else
                (if s < 64 then
                  0xffe4f3b1332972ffe13bb32c086eff81c46e78595b0003a4d53c414effd36a063ff54b0020659f3169430001b47b28513efff3e2ce3c3e3affe4f3b133292affe13bb32c0826a else
                  0xfff22e5313ed90ffe1239ffb1a78ffda13d0695e74fff8d81d3d5670ff55419d832e60ffeecaefdc5e54ffd9e9735e8f5100067f6d1e9a4cfff22e5313ed40ffe04723815830ffe70900dbaf2d0005cd4dafa728c))) else
            (if s < 67 then
              (if s < 66 then
                0xfff40d2b470d97000da74fe144930057220236588b0057220236588700572202365882ffe13bb32c087b000ae9404f6876ff1da0dfb48666ffaf4cdffb4562ffb67ec30f1c5effe05f36b246570013cf9e8b9053000809e1c26646ffeee3030d4c32fffef66b96752ef else
                0x1001eb124091890ffe4f3b1332974ffe27394047670ffae473f6d845cfff40d2b470d54fff7b200834e50ffd680bf4b834d001eb1240918450008e65e3c2830ffedda0f6f512d000a0b1649b628b) else
              (if s < 68 then
                0x10012be4f502596ffffd5a2f531930057220236588b0057220236588700572202365882ffe84b82bdc47affed5cd453de76ffc2c1d4127a66ff39458d40d362ffbeb301dc515efff540b3301556fff643329006530015db8eae7946ffe82125b2f53300001b23a4032ef else
                (if s < 69 then
                  0x10027978245409d0008e65e3c28990008e65e3c2894ffe2739404767cff8f961b646c68ffe27394047659000124b80d8e347 else
                  0xfff40d2b470d97000da74fe144930057220236588b0057220236588700572202365882ffefdcf1829176ffa0f370ab0e66ff95b2bb610e62ff2c7ab9d9515f000cf53072515700177473c7d15300348cb2b79147000da74fe14432ffe3ea1cc99e2ee)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1000cf53072519d000cf530725198ffff2383863e94ffe84b82bdc47cff63134a6f4164ffe84b82bdc458ffda79d5d1b1347 else
                0xff70e4f75b546a1) else
              (if s < 73 then
                0xff92a3e5955e91001eb124091884fff22e5313ed80ffe67cf05fac78fffa8c9865a774ffb06a32aa1270fff22e5313ed61001eb12409185cffc617512e4354fff8d81d3d5650ffbc87646dd44cffce2132f0a931000eb3abebcf2cfff11417256528e else
                (if s < 74 then
                  0xff81c46e785997000da74fe1448affffd5a2f53187000da74fe14482ffb5dd9a446b770008e65e3c2867002797824540630008e65e3c285effc3af47307e52ffe2606b39962ea else
                  0xff90678f772b9d000da0c545749900242e7362e094ffff2383863e8d0008e65e3c2888ffd6a269424c7d0012be4f502569000da74fe14464ffce98877fe658ffeefe26b14f34a))) else
            (if s < 78 then
              (if s < 76 then
                0xff81c46e785992fff40d2b470d8b0012be4f502586fff40d2b470d82ffebf057fa057b000cf530725166ffff2383863e63000cf53072515effcd3f33f0ed56ffbf6d8704da32a else
                (if s < 77 then
                  0xfff81572e1669cff67f80e835c99000da0c5457495000cf53072518d0008e65e3c28890020c4cefde17cfff40d2b470d69000da74fe14465000ae9404f6859000c9dbb77b934a else
                  0xff70e4f75b549e1)) else
              (if s < 79 then
                0xfff917ce9ac49cfff81572e16698ff90678f772b95000cf53072518d00279782454089000cb526f7e67cfff40d2b470d68ffffd5a2f53164ffd82874405558ffcc0b427c9334a else
                (if s < 80 then
                  0xff70e4f75b549a1 else
                  0xff70e4f75b54a01)))))))

theorem tail9_valid : tail9.valid = true := by decide +kernel

def tail10 : Block where
  ops := [
    ⟨-298003339951,[(false,1,2),(false,2,3),(true,2,0)],18,false,false,true,(3,1)⟩,
    ⟨-36738708166,[(false,3,2),(false,2,1),(true,2,0)],18,false,true,true,(3,1)⟩,
    ⟨508721878146,[(false,2,1),(true,2,0),(false,3,2)],19,false,true,true,(3,1)⟩,
    ⟨299854309066,[(false,1,2),(false,2,0),(true,2,3)],22,true,true,false,(3,1)⟩,
    ⟨260901127184,[(false,3,2),(false,2,0),(true,2,1)],22,true,true,true,(3,1)⟩,
    ⟨-157941616698,[(false,2,0),(true,2,3),(false,1,2)],23,true,true,false,(3,1)⟩,
    ⟨-207084930543,[(false,2,0),(true,2,1),(false,3,2)],23,true,true,true,(3,1)⟩,
    ⟨368612455908,[(true,1,2),(false,2,3),(true,2,0)],38,false,false,true,(3,1)⟩,
    ⟨-496497028544,[(true,3,2),(false,2,1),(true,2,0)],38,false,true,true,(3,1)⟩,
    ⟨-327451655997,[(false,2,3),(true,2,0),(true,1,2)],39,false,false,true,(3,1)⟩,
    ⟨305015972638,[(false,2,1),(true,2,0),(true,3,2)],39,false,true,true,(3,1)⟩,
    ⟨43895378340,[(true,3,2),(false,2,0),(true,2,1)],42,true,true,true,(3,1)⟩,
    ⟨221151559487,[(false,2,0),(true,2,3),(true,1,2)],43,true,true,false,(3,1)⟩,
    ⟨-293019252620,[(false,2,0),(true,2,1),(true,3,2)],43,true,true,true,(3,1)⟩,
    ⟨628383121247,[(false,0,2),(false,2,3),(true,2,1)],66,false,false,false,(3,1)⟩,
    ⟨226140465827,[(false,0,2),(false,2,1),(true,2,3)],66,false,true,false,(3,1)⟩,
    ⟨-717316859204,[(false,2,3),(true,2,1),(true,0,2)],87,false,false,false,(3,1)⟩,
    ⟨86073020935,[(false,2,1),(true,2,3),(true,0,2)],87,false,true,false,(3,1)⟩,
    ⟨557713425429,[(false,1,2),(false,1,3)],125,true,true,false,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10103b49f082a001 else
                0x10103b49f082a021) else
              (if s < 3 then
                0xff91b53b22c96d00489bc5125c48ff1809a8569a3d00310fcdb9d339001eaa8748f9250023fef0841218ffb20fd1b28b14ffa9ecfc7c680d006de463a1bc090154b8a2164404a else
                (if s < 4 then
                  0x10081da4f8415370081da4f8415122 else
                  0x100490605fa256d0002cb0f6b9248ffcfc8c6ba113d00f84c7f5897390036fc2e7cdc25003cbeeb44101900794c83514f15000c87b1fe210d006de463a1bc049))) else
            (if s < 7 then
              (if s < 6 then
                0xffa9e1ea271e7eff9ecd4b01866effee1b46e4905b0022c1f5410c4effbb0bf1716c4b002aefdccc7942ff506ec927f63f0033ea2136a03afff99311e78d270065b67c164f1f002a348c15451b00b2ea1d3de816ff0cbef19b7f0ed else
                0x101544fe018046d003772151635490062175439703d0038ec27444a3900ecd30097b62500cf0d78c36f18ff64792339fd15013dac7efb000d000c87b1fe2108ffa9ecfc7c6804a) else
              (if s < 8 then
                0x100a10628ae647effe86961eb66730081da4f84156f00a658e791665b01594420a9614f0022c1f5410c4b00cf0d78c36f42fff0814784d33f0050c94556173aff8da39b055f2b0081da4f8415270062175439701eff28c55c14cd1affde8061e91616ff0cbef19b7f0af else
                (if s < 9 then
                  0x1018b0248b74091011b9f3a34828500247afbad3c8100ced892151678ffcacff5f52e75000ff28c28057100d765dd771061001f283cca3a5cffcb45dc8e8755004244de4fac50ffdc6f8c8aae4d0009955ff6a744ffaecf9910a0410041e345eee630ffdcd9cd72772d00776f6ba85328ffaecf9910a0210009955ff6a71cfec523eaa2c6113 else
                  0x10081da4f8415370081da4f8415062)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff27a48d52146cff6d06ef6cc33d003c77ed696638ff64792339fd0d00794c83514f08ffb20fd1b28b046 else
                0x101034743de6a72ff66c969f24b6effe7f37b520d5b007d565b8ebb4effb338e4d5ae4b0066f3775955430097e71892db3f00efbeb325d13b004772b1ef392affef445a07b326ffee1b46e4901affde8061e9160f00b2ea1d3de80ad) else
              (if s < 13 then
                0x100798e92bf616d0081da4f841549011428dd03743cffe7400540023900cf0d78c36f0d003cbeeb4410090023fef08412047 else
                (if s < 14 then
                  0x10094742e75f67f007138ea786372fee48c0d1d416f0034311f114a5b012a1c3138944f00232e7b3e534b0070f00a555a4300090556bf713f002ba352de843b0047045e631e2affbbc6b108742700a658e791661effee1b46e49016ff28c55c14cd0f002a348c15450af else
                  0x1011b9f3a34829100310cf5e5aa80fffab9a5d67779008cc7ff3c7e75009cca4d4b987100a2bf2f1a9461001abdae3f415d0080aa8e262655009965dcd7ed51010284ddaa3b4cff9b026180c54500924af11f4a4100f259ef86e73100500913f86e2d003db60750e32900310cf5e5aa210009955ff6a7111))) else
            (if s < 17 then
              (if s < 16 then
                0x1011a8acfeb7b72ffc0367d6d286f000f0803f01b5b0083c349a72e4eff40dc7fdb0d4b000c87b1fe2142fff13daf786a3eff20378fe2073b005b0eb875252b0082bc4432762700a658e791661b0062175439700f0065b67c164f0ad else
                0x100247afbad3c9100310cf5e5aa84ffd9abb0155e79003a5a018e3274fedcd541ba3670ff8111497eca610124997e9ea95cff5c2f3f4c5154ffc138b7c8c050ff5c2f3f4c514d00e82191354344fec60384c77f40ffa070d2a44730ffc10d7e3ce32cff9cd71a2d752900310cf5e5aa1cffaecf9910a0111) else
              (if s < 18 then
                0xffa9e1ea271e9700a10628ae64930094742e75f68700fa733c29417b009652fd223776ff9f378be94f66fffcaedaee1f63007bd7a2536b5eff8da39b055f56fff99311e78d52ff0cbef19b7f47000fe0f7da693300210aa7d6902ed else
                (if s < 19 then
                  0x1009d852ae6f76d0033fc8296c53cffe7ae58cc1d3900ecd30097b60d0036fc2e7cdc09001eaa8748f9046 else
                  0x100fa733c29417efff99311e78d730081da4f84156f00c6f5932a024f00337da8ff3f4b0083c349a72e43007d565b8ebb3f0083c349a72e3b0082bc4432761effbbc6b108741affef445a07b3170081da4f84150efff99311e78d0ad))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x100ced892151690fffab9a5d67784ffd9abb0155e8101fc01d369c27901046dd7cd547500c6bd4159127100a92f0f722661003db60750e35d00970d725b8c54fff6aa38eb6c50ffc5ff0f5a184d007a3da00db344ff8d3c3531fb4100b6a0d0bb7730ffc5ff0f5a182cfff2f970b2ae28ff9cd71a2d7521003db60750e31d00776f6ba853113 else
                0x1009652fd22377eff8da39b055f6f00140a5a12074f00006e538c1b4b0035133459c342ff40dc7fdb0d3effb338e4d5ae3b005b0eb875251f0047045e631e1b004772b1ef3916ff8da39b055f0eb) else
              (if s < 23 then
                0xffcacff5f52e91008cc7ff3c7e85003a5a018e328101046dd7cd5478ff0f682421ff70ff8c6678924061000a385e51a45d0049cf6dceb0550013e1a1a0e350ffbe91c074064d010284ddaa3b44ff5c2f3f4c5140ffd36ad6f55e30ffc5ff0f5a1828ffc10d7e3ce32100500913f86e1cffdcd9cd7277111 else
                (if s < 24 then
                  0xffe86961eb669301034743de6a8b007138ea786387011a8acfeb7b82fff99311e78d7aff76644eedc566fff06db6b31762ffef445a07b35f00463f0932e557000eb79b2f0553006ff59668a547007a77bb516d3300210aa7d69022d else
                  0x1000ff28c280591009cca4d4b9884fedcd541ba368100c6bd41591278ff0f682421ff74fd3a177e4ebc70ffa070d2a44761006079b593a35cffd36ad6f55e54ff78d8532c0850ff7cd42f45574d00b1b7840bd044fee9d2da51b040ffceea620eca30ffd36ad6f55e2d00b6a0d0bb7728ffa070d2a4472100f259ef86e71d0041e345eee6113))) else
            (if s < 27 then
              (if s < 26 then
                0xff9ecd4b0186970081da4f841592ff66c969f24b8afee48c0d1d4186ffc0367d6d28830081da4f84157aff8da39b055f77005b0eb8752567008cd51409e86300d952ebe27d5effef444c41cd5700fb9c98d4a55300a658e7916647007a77bb516d2f000fe0f7da6922f else
                0xff91b53b22c99d00490605fa259901544fe0180494ff27a48d52148d00798e92bf6189009d852ae6f77d00210aa7d69069000fe0f7da6965007a77bb516d5900ab635b026634a) else
              (if s < 28 then
                0x10081da4f8415130081da4f8415062 else
                (if s < 29 then
                  0x100210aa7d6906d0045d0b5a6ca48ffdb39f22fc63cffe7ae58cc1d24ffe74005400219003c77ed6966150038ec27444a0d00f84c7f58970900310fcdb9d3049 else
                  0xff9f378be94f7eff76644eedc573005b0eb875256efee48c0d1d414f00bd768e37a04affcea7f7f7583effb338e4d5ae2b0083c349a72e26ff20378fe2071f002ba352de841b00efbeb325d1170050c94556170f0033ea2136a00ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1000fe0f7da696d00b681552eb848ffdb39f22fc6390033fc8296c525011428dd037418ff6d06ef6cc3150062175439700cffcfc8c6ba1108ff1809a8569a049 else
                0xfffcaedaee1f7efff06db6b31773008cd51409e86f0094742e75f65b00613ca61b8c4f012f037d899d4b00c5cc367e9e42ffcea7f7f7583aff40dc7fdb0d2b007d565b8ebb26fff13daf786a1f00090556bf711b0097e71892db16fff0814784d30eff506ec927f60af) else
              (if s < 33 then
                0x100d765dd77109100a2bf2f1a9484ff8111497eca8100a92f0f722678ff8c6678924074ffa070d2a4477100310cf5e5aa5cffb87fb20a1d54ff01503d6772510005b2fbe38f4d0055d303b5e444fee9d2da51b030ff5c2f3f4c512cff8d3c3531fb28fec60384c77f2100924af11f4a1cffaecf9910a0111 else
                (if s < 34 then
                  0x1007bd7a2536b7effef445a07b37300d952ebe27d6eff8b8f77c2854f007138ea78634b00c5cc367e9e3f0035133459c32b0083c349a72e27000c87b1fe211f0070f00a555a1b0066f37759551700cf0d78c36f0f002aefdccc790ad else
                  0x1001f283cca3a91001abdae3f41850124997e9ea981003db60750e379000a385e51a475006079b593a37100310cf5e5aa610046f74995b455011658e00af951008cc7ff3c7e4d0055d303b5e44100b1b7840bd031010284ddaa3b2d007a3da00db32900e82191354320ff9b026180c51d0009955ff6a7111))) else
            (if s < 37 then
              (if s < 36 then
                0xffee1b46e4909700a658e7916692ffe7f37b520d8b0034311f114a87000f0803f01b830094742e75f662ffb3c25c40c356ff58fc955abc5300a658e7916633006ff59668a52eff0cbef19b7f22b else
                0x1007a77bb516d6d00b681552eb83d0045d0b5a6ca390081da4f8415190037721516350d0002cb0f6b920900489bc5125c047) else
              (if s < 38 then
                0xff8da39b055f7f00463f0932e572ffef444c41cd6effb3c25c40c35aff8736acecec4f007138ea786343012f037d899d3f00bd768e37a03b00006e538c1b2b00337da8ff3f26ff40dc7fdb0d1f00232e7b3e531affb338e4d5ae170022c1f5410c0effbb0bf1716c0af else
                (if s < 39 then
                  0xffcb45dc8e87910080aa8e262684ff5c2f3f4c518100970d725b8c790049cf6dceb074ffd36ad6f55e70ffb87fb20a1d610046f74995b45d0013d5fbef5351008cc7ff3c7e450005b2fbe38f40ff7cd42f455730ffbe91c074062cffc5ff0f5a1828ff5c2f3f4c5121010284ddaa3b1cffdc6f8c8aae111 else
                  0xfff99311e78d7f000eb79b2f057300fb9c98d4a56eff58fc955abc5b0103b49f082a4eff8736acecec4aff8b8f77c2854300613ca61b8c3efee48c0d1d413b00140a5a12072b00c6f5932a02270083c349a72e1f012a1c3138941b007d565b8ebb1701594420a9610f0022c1f5410c0b0)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1004244de4fac91009965dcd7ed84ffc138b7c8c080fff6aa38eb6c790013e1a1a0e374ff78d8532c0870ff01503d677261011658e00af95d0013d5fbef535501c4d03977e8510013d5fbef534d011658e00af944ff01503d677240ff78d8532c08310013e1a1a0e32cfff6aa38eb6c28ffc138b7c8c021009965dcd7ed1d004244de4fac113 else
                0x10022c1f5410c9701594420a96193007d565b8ebb8b012a1c313894870083c349a72e8300c6f5932a027b00140a5a120776fee48c0d1d416700613ca61b8c62ff8b8f77c2855eff8736acecec570103b49f082a52ff58fc955abc4700fb9c98d4a533000eb79b2f052efff99311e78d230) else
              (if s < 43 then
                0xffdc6f8c8aae91010284ddaa3b84ff5c2f3f4c5180ffc5ff0f5a1878ffbe91c0740674ff7cd42f4557710005b2fbe38f61008cc7ff3c7e5d0013d5fbef53510046f74995b444ffb87fb20a1d40ffd36ad6f55e310049cf6dceb02d00970d725b8c28ff5c2f3f4c51210080aa8e26261cffcb45dc8e87111 else
                (if s < 44 then
                  0xffbb0bf1716c970022c1f5410c92ffb338e4d5ae8b00232e7b3e5386ff40dc7fdb0d8300337da8ff3f7b00006e538c1b7700bd768e37a067012f037d899d63007138ea78635eff8736acecec52ffb3c25c40c346ffef444c41cd3300463f0932e52eff8da39b055f22f else
                  0x100489bc5125c9d0002cb0f6b9299003772151635950081da4f8415890045d0b5a6ca6900b681552eb865007a77bb516d347))) else
            (if s < 47 then
              (if s < 46 then
                0xff0cbef19b7f7f006ff59668a57300a658e791666eff58fc955abc4effb3c25c40c34b0094742e75f63f000f0803f01b1f0034311f114a1affe7f37b520d1700a658e791660effee1b46e4900ab else
                0x10009955ff6a790ff9b026180c58500e82191354381007a3da00db379010284ddaa3b7500b1b7840bd0710055d303b5e461008cc7ff3c7e55011658e00af9510046f74995b44d00310cf5e5aa41006079b593a331000a385e51a42d003db60750e3290124997e9ea921001abdae3f411d001f283cca3a111) else
              (if s < 48 then
                0x1002aefdccc799700cf0d78c36f930066f37759558b0070f00a555a87000c87b1fe21830083c349a72e7b0035133459c37700c5cc367e9e63007138ea786356ff8b8f77c2855300d952ebe27d32ffef445a07b32f007bd7a2536b22d else
                (if s < 49 then
                  0xffaecf9910a09100924af11f4a84fec60384c77f80ff8d3c3531fb78ff5c2f3f4c5174fee9d2da51b0710055d303b5e45d0005b2fbe38f54ff01503d677250ffb87fb20a1d4d00310cf5e5aa44ffa070d2a44730ff8c667892402d00a92f0f722628ff8111497eca2100a2bf2f1a941d00d765dd7710111 else
                  0xff506ec927f696fff0814784d3930097e71892db8b00090556bf7186fff13daf786a83007d565b8ebb7aff40dc7fdb0d76ffcea7f7f7586700c5cc367e9e5f012f037d899d5700613ca61b8c530094742e75f647008cd51409e832fff06db6b3172efffcaedaee1f22f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff1809a8569a9cffcfc8c6ba119900621754397094ff6d06ef6cc38d011428dd0374890033fc8296c57cffdb39f22fc66900b681552eb859000fe0f7da69349 else
                0x10033ea2136a0970050c94556179300efbeb325d18b002ba352de8486ff20378fe207830083c349a72e7affb338e4d5ae76ffcea7f7f7586300bd768e37a056fee48c0d1d4153005b0eb8752532ff76644eedc52eff9f378be94f22d) else
              (if s < 53 then
                0x100310fcdb9d39d00f84c7f5897990038ec27444a95003c77ed69668cffe74005400288ffe7ae58cc1d7cffdb39f22fc6650045d0b5a6ca5900210aa7d690349 else
                (if s < 54 then
                  0x10081da4f84159b0081da4f84158e2 else
                  0x100ab635b02666d007a77bb516d49000fe0f7da693d00210aa7d69039009d852ae6f72500798e92bf6118ff27a48d52141501544fe018040d00490605fa2508ff91b53b22c904a))) else
            (if s < 57 then
              (if s < 56 then
                0x1000fe0f7da697f007a77bb516d7300a658e791665b00fb9c98d4a54effef444c41cd4b00d952ebe27d43008cd51409e83f005b0eb875253aff8da39b055f2b0081da4f841526ffc0367d6d281efee48c0d1d411aff66c969f24b170081da4f84150eff9ecd4b01860af else
                0x10041e345eee69100f259ef86e784ffa070d2a4478100b6a0d0bb7778ffd36ad6f55e74ffceea620eca70fee9d2da51b06100b1b7840bd05cff7cd42f455754ff78d8532c0850ffd36ad6f55e4d006079b593a344ffa070d2a44740fd3a177e4ebc30ff0f682421ff2d00c6bd41591228fedcd541ba3621009cca4d4b981d000ff28c2805113) else
              (if s < 58 then
                0x100210aa7d6907f007a77bb516d6f006ff59668a55b000eb79b2f054f00463f0932e54affef445a07b342fff06db6b3173eff76644eedc53afff99311e78d27011a8acfeb7b1f007138ea78631b01034743de6a16ffe86961eb660ed else
                (if s < 59 then
                  0xffdcd9cd72779100500913f86e84ffc10d7e3ce380ffc5ff0f5a1878ffd36ad6f55e70ff5c2f3f4c5161010284ddaa3b5cffbe91c07406550013e1a1a0e3510049cf6dceb04d000a385e51a444ff8c6678924040ff0f682421ff3101046dd7cd5429003a5a018e3221008cc7ff3c7e1cffcacff5f52e111 else
                  0xff8da39b055f93004772b1ef398b0047045e631e87005b0eb8752582ffb338e4d5ae66ff40dc7fdb0d630035133459c35f00006e538c1b5700140a5a120752ff8da39b055f33009652fd223722b))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x100776f6ba85391003db60750e384ff9cd71a2d7580fff2f970b2ae78ffc5ff0f5a187500b6a0d0bb7770ff8d3c3531fb61007a3da00db35cffc5ff0f5a1854fff6aa38eb6c5100970d725b8c4d003db60750e34500a92f0f72264100c6bd4159123101046dd7cd542d01fc01d369c228ffd9abb0155e20fffab9a5d6771d00ced8921516113 else
                0xfff99311e78d970081da4f841592ffef445a07b38affbbc6b10874870082bc443276830083c349a72e67007d565b8ebb630083c349a72e5f00337da8ff3f5700c6f5932a02530081da4f841532fff99311e78d2f00fa733c294122d) else
              (if s < 63 then
                0x1001eaa8748f99d0036fc2e7cdc9900ecd30097b694ffe7ae58cc1d690033fc8296c565009d852ae6f7346 else
                (if s < 64 then
                  0x100210aa7d69073000fe0f7da696eff0cbef19b7f5afff99311e78d4eff8da39b055f4b007bd7a2536b42fffcaedaee1f3eff9f378be94f3b009652fd22372b00fa733c2941270094742e75f61b00a10628ae640effa9e1ea271e0ad else
                  0xffaecf9910a09100310cf5e5aa84ff9cd71a2d7578ffc10d7e3ce374ffa070d2a44770fec60384c77f6100e8219135435cff5c2f3f4c5154ffc138b7c8c050ff5c2f3f4c514d0124997e9ea944ff8111497eca40fedcd541ba3631003a5a018e322cffd9abb0155e2900310cf5e5aa1d00247afbad3c111))) else
            (if s < 67 then
              (if s < 66 then
                0x10065b67c164f970062175439709300a658e79166870082bc4432767b005b0eb8752576ff20378fe20766fff13daf786a63000c87b1fe215eff40dc7fdb0d570083c349a72e53000f0803f01b46ffc0367d6d2833011a8acfeb7b2ed else
                0x10009955ff6a79100310cf5e5aa81003db60750e37900500913f86e7500f259ef86e77100924af11f4a60ff9b026180c55d010284ddaa3b55009965dcd7ed510080aa8e26264d001abdae3f414500a2bf2f1a9441009cca4d4b9831008cc7ff3c7e2cfffab9a5d6772900310cf5e5aa21011b9f3a3482111) else
              (if s < 68 then
                0x1002a348c154596ff28c55c14cd92ffee1b46e4908b00a658e7916682ffbbc6b108747b0047045e631e77002ba352de846700090556bf71630070f00a555a5f00232e7b3e5357012a1c313894530034311f114a46fee48c0d1d4133007138ea78632f0094742e75f622f else
                (if s < 69 then
                  0x10023fef084129d003cbeeb44109900cf0d78c36f94ffe74005400269011428dd0374650081da4f84155900798e92bf61347 else
                  0x100b2ea1d3de896ffde8061e91692ffee1b46e49086ffef445a07b37b004772b1ef397700efbeb325d1670097e71892db630066f37759555effb338e4d5ae57007d565b8ebb52ffe7f37b520d46ff66c969f24b3301034743de6a2ed)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffb20fd1b28b9d00794c83514f98ff64792339fd95003c77ed696668ff6d06ef6cc364ff27a48d5214346 else
                0x10081da4f84159b0081da4f84156a2) else
              (if s < 73 then
                0xfec523eaa2c6910009955ff6a784ffaecf9910a08100776f6ba85378ffdcd9cd7277750041e345eee670ffaecf9910a0610009955ff6a75cffdc6f8c8aae55004244de4fac50ffcb45dc8e874d001f283cca3a4500d765dd771041000ff28c280530ffcacff5f52e2d00ced89215162900247afbad3c21011b9f3a34821d018b0248b740113 else
                (if s < 74 then
                  0xff0cbef19b7f96ffde8061e9168aff28c55c14cd87006217543970830081da4f84157aff8da39b055f770050c945561766fff0814784d36300cf0d78c36f5f0022c1f5410c5701594420a9615300a658e79166470081da4f841532ffe86961eb662f00a10628ae6422f else
                  0xffa9ecfc7c689d000c87b1fe2199013dac7efb0094ff64792339fd8d00cf0d78c36f8900ecd30097b67d0038ec27444a69006217543970650037721516355901544fe0180434a))) else
            (if s < 78 then
              (if s < 76 then
                0xff0cbef19b7f9300b2ea1d3de88b002a348c1545870065b67c164f82fff99311e78d7b0033ea2136a066ff506ec927f663002aefdccc795effbb0bf1716c570022c1f5410c52ffee1b46e49046ff9ecd4b018632ffa9e1ea271e22d else
                (if s < 77 then
                  0x1006de463a1bc9d000c87b1fe219500794c83514f8d003cbeeb4410890036fc2e7cdc7d00f84c7f589768ffcfc8c6ba11650002cb0f6b925900490605fa25349 else
                  0x10081da4f84158f0081da4f84156a2)) else
              (if s < 79 then
                0x10154b8a216449d006de463a1bc98ffa9ecfc7c6894ffb20fd1b28b8d0023fef0841289001eaa8748f97d00310fcdb9d368ff1809a8569a6500489bc5125c58ff91b53b22c934a else
                (if s < 80 then
                  0x10103b49f082a9e1 else
                  0x10103b49f082aa01)))))))

theorem tail10_valid : tail10.valid = true := by decide +kernel

def tail11 : Block where
  ops := [
    ⟨278908627278,[(false,1,0),(false,3,2),(true,3,0)],20,false,true,true,(2,1)⟩,
    ⟨-445648263058,[(false,0,1),(true,0,3),(false,2,3)],21,false,false,false,(2,0)⟩,
    ⟨-470965911176,[(false,2,3),(false,0,3),(true,0,1)],32,true,false,false,(2,0)⟩,
    ⟨-230055238729,[(false,1,0),(false,3,0),(true,3,2)],32,true,true,true,(2,1)⟩,
    ⟨359632123511,[(false,0,3),(true,0,1),(false,2,3)],33,true,false,false,(2,0)⟩,
    ⟨265528291822,[(false,3,0),(true,3,2),(false,1,0)],33,true,true,true,(2,1)⟩,
    ⟨-385667914764,[(true,2,3),(false,0,1),(true,0,3)],40,false,false,false,(2,0)⟩,
    ⟨182937282386,[(true,1,0),(false,3,2),(true,3,0)],40,false,true,true,(2,1)⟩,
    ⟨99664875200,[(false,0,1),(true,0,3),(true,2,3)],41,false,false,false,(2,0)⟩,
    ⟨-5709694570,[(false,3,2),(true,3,0),(true,1,0)],41,false,true,true,(2,1)⟩,
    ⟨-31401529398,[(true,1,0),(false,3,0),(true,3,2)],52,true,true,true,(2,1)⟩,
    ⟨166122535204,[(false,3,0),(true,3,2),(true,1,0)],53,true,true,true,(2,1)⟩,
    ⟨-239437090254,[(true,2,3),(true,0,1)],107,true,true,false,(1,1)⟩,
    ⟨-155266543769,[(false,1,0),(true,3,2)],108,true,false,true,(3,0)⟩,
    ⟨-350454019038,[(false,2,3),(true,0,1)],108,true,true,false,(1,1)⟩,
    ⟨-50020508439,[(false,2,3),(false,0,1)],121,true,true,false,(1,1)⟩,
    ⟨-544612071647,[(false,0,3),(false,0,1),(true,0,3)],24,false,false,false,(2,0)⟩,
    ⟨1010010116215,[(false,0,1),(true,0,3),(false,0,3)],25,false,false,false,(2,0)⟩,
    ⟨-277998354985,[(false,0,3),(true,0,1),(false,0,1)],25,true,false,false,(2,0)⟩,
    ⟨-187116362540,[(false,0,1),(true,0,3),(true,0,3)],45,false,false,false,(2,0)⟩,
    ⟨187116362540,[(true,0,1),(false,0,1),(true,0,3)],46,false,false,false,(2,0)⟩,
    ⟨90690774393,[(false,0,1),(false,0,3)],126,true,false,false,(2,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10012f04604c4001 else
                0x100151d97657936fffdd2ae9f4b062) else
              (if s < 3 then
                0xffdce5de50736cffdcb77185ac490013b5539baf3cffd75b81c99f38ffaeab9cea0824ffd3487e6ac618fffeabacf99614ff17a64f81390cff32d5cedb7908ff08dcfd9eae04a else
                (if s < 4 then
                  0x100151d97657936fffdd2ae9f4b022 else
                  0xffe30d94edb76cfff8b052afca4900281f57d9c73cffec79192f1838ff89b43e2ad824ff92583e817818fffeabacf99614ff02289f0e0a0cff4583b7521608ff32d5cedb7904a))) else
            (if s < 7 then
              (if s < 6 then
                0xfff9d84962bc6effe4071ed5e24affc08cdcc15c42ffac22d883443effab6f455be33b0024f75ebf3027002a97e967521f006b882950a01b002a97e9675217002a58ea4a810ea else
                0x1008335d52de86cffda5473a24149001301c0744e3d0080c209b1e038ff0395aa45bd24ff92583e817818ff96e8f8220414fea7829e03d00cff02289f0e0a08ff17a64f813904a) else
              (if s < 8 then
                0x100a02840403172ffe1a420f2774eff519e403f4f42fffb04c827903eff66bbd7a4c83aff79e16c1ae52b0053bbbeb6771effebf909dee51b0053bbbeb67717002a58ea4a810aa else
                (if s < 9 then
                  0xffc3e372948778ff23bb32545674ff1d937bb71271000851cdab9b550026adacb92451000ab4cb8f064d00a96687e841450000b393276141001ee2c0f1d23100a50154d6ed2d00c9f8b3961d28ff983d4b286e210040f03fe94e1d006bfcbd5b3010e else
                  0xffe8b51739d237002a3b2ecaf2122)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffd610035a5c6d0052f04f976748ff80f26262403d003dd2b831ee2500151d97657918ff96e8f822040cfffeabacf99608fffeabacf996048 else
                0xffe99d7984907effc97ca2bb10730053bbbeb6776effd1f42b645c5aff99e9817b4e4effab6f455be34aff43641f242e430005ba319d5f3eff861236792c3aff9ee4b953be2affe99d7984901effacc398624d1aff598730c49a170053bbbeb6770f002a97e967520af) else
              (if s < 13 then
                0x1000b5fe38d056cffdf8d3b0930490029a557232038ffca6fa3a3b72500151d97657914ff92583e81780cff92583e817808ffd3487e6ac6048 else
                (if s < 14 then
                  0xff6c099a20247f002ea81fa421730029cbc210d36eff9103eb7b0e5aff29dbcdf8494efffe5f94f34a4afe802aca14ca42ff2e08d5fca93efeec7e388ce83affc31ff653812b003dd2b831ee26ffbf4601bdd71effacc398624d16ffebf909dee50f006b882950a00af else
                  0x1007d93df646c80ff9db8220e7d78ff388ca5256c74ff92583e8178710040f03fe94e5cffb6e8bcd2cf550026f67055d450ffd75b81c99f4d006a95970c6e44ffca6fa3a3b730ffa63466a3f42d00687647fef3210040f03fe94e10d))) else
            (if s < 17 then
              (if s < 16 then
                0xffe99d7984907f0023483c171c73006af03c05376eff294136a37c5aff4a4e92ef194effc35755d2044aff42e29d503343002ede06ec843eff30286e2a913afff8b052afca2b0017347d4ec026ff7e8c037bae1effbf4601bdd71affe99d798490170053bbbeb6770f002a97e967520b0 else
                0x1007d93df646c8500255959b2ba79003c8dd7017a74fffb695d0d1670ff983d4b286e610039af6d2d72550051977da39351008c9fbcc4d94cff192fad8aae410026adacb92431003de22a07e42d00648064eb122900687647fef31cff983d4b286e10e) else
              (if s < 18 then
                0xffe99d7984908aff6c099a202486ffe99d798490830017347d4ec07affa63466a3f477001690f3463767007e53a81dc96300bf43e807175f0017e810762157004f9aee8c3552ffc1e2a24b8e470017347d4ec032ffa63466a3f42f00d0ec8ffde622e else
                (if s < 19 then
                  0xff3f40ab32b56cffbff524f47348ffaf71c8772e3cffe724a68d4238fff272af950a24ffca6fa3a3b719003dd2b831ee14ff0395aa45bd0cff89b43e2ad808ffaeab9cea0804a else
                  0x10017347d4ec07eff51fc2a899972ffdf8d3b09305aff63c68db4fc4eff557834d4f942ff722d37be843eff8b089131423affd512bc59ec2b0017347d4ec01f003dd2b831ee1b0024f75ebf300ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xffc3e372948790ff9db8220e7d8500255959b2ba80fd5c20e9e86278fea2effa953c74ff1c0512fe6d7100659e73c4ae60ffacc398624d5cfeb18805faa754ffb72e8c9d8850ff9080dfe4644d0011bc8ff49445007a696b6f9b40ff16da61b90930ff3d447846b12cfeea0810a8fe2900648064eb122100c9f8b3961d112 else
                0xffa63466a3f47eff8dac6101bc6f0052f04f97675affd98ca0269e4afffeabacf99642ffae1d7570c43f003c7e652b843affd512bc59ec26fff8b052afca1effc31ff653811aff9ee4b953be16ff79e16c1ae50ec) else
              (if s < 23 then
                0xff23bb32545690ff388ca5256c85003c8dd7017a80fea2effa953c78fe8db760554874ff66649865d9710038e3fe0e6260ff8c50d36b7d5cff81e18543f854ff2d3ce8347950ff893132942e4cfff5078d0b094500b83c23a18940ff6f24e10b2930ff4833a903322cff3d447846b129003de22a07e420ffa63466a3f41d00a50154d6ed113 else
                (if s < 24 then
                  0x100a02840403192ffc97ca2bb108b002ea81fa421870023483c171c82ff51fc2a89997affffb3e7f9b467002c6e5db00062ffacc398624d5eff41ee4e98a457003dd2b831ee46ffdd91f5107532ffa63466a3f422c else
                  0xff1d937bb71290ff92583e817884fffb695d0d1680ff1c0512fe6d78ff66649865d974ff5a6a9279e270ffe5f3ae76fb60ffbb6e4705345cffafdedf4d5254ffdddc3956ac50ffc3e88b3d044d002a97e96752450029db33e6c940ff4dc8e231ee30ff6f24e10b292cff16da61b909290026adacb92420ffca6fa3a3b71d001ee2c0f1d2113))) else
            (if s < 27 then
              (if s < 26 then
                0xfff9d84962bc970053bbbeb6778b0029cbc210d387006af03c053782ff8dac6101bc76ffb7f6546da166ffc6a103108862ff97838f76d15effb08b67600552ffca6fa3a3b746ffdd91f510752f0017347d4ec022c else
                0xffdce5de50739cffe30d94edb799008335d52de894ffd610035a5c8d000b5fe38d0588ff3f40ab32b57d000eaaaea2e769007faac54db364ff751bad11825900037121021c34a) else
              (if s < 28 then
                0xffe8b51739d21300151d9765790700151d976579023 else
                (if s < 29 then
                  0x1000eaaaea2e76cffa63466a3f449007d93df646c3cffe724a68d42250029a5572320190080c209b1e00cffec79192f1808ffd75b81c99f048 else
                  0x1001690f346377effffb3e7f9b472ffb7f6546da16f0029cbc210d34f0023483c171c4aff6c099a20243f003c7e652b842aff8b0891314226ff30286e2a911efeec7e388ce81aff861236792c16ff66bbd7a4c80effab6f455be30ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1007faac54db36d0017347d4ec049007d93df646c38ffaf71c8772e24ff80f262624015001301c0744e0d00281f57d9c7090013b5539baf048 else
                0x1007e53a81dc97f002c6e5db00072ffc6a10310886f006af03c05374effc97ca2bb104aff6c099a202442ffd33af309203eff6c099a20243affae1d7570c42aff722d37be8427002ede06ec841eff2e08d5fca91b0005ba319d5f16fffb04c827900effac22d883440af) else
              (if s < 33 then
                0xff983d4b286e8100659e73c4ae790038e3fe0e6274ffe5f3ae76fb71003c8dd7017a54fffb695d0d165100255959b2ba4d007d93df646c450029db33e6c93100b83c23a1892d007a696b6f9b28ff192fad8aae210000b393276110d else
                (if s < 34 then
                  0x100bf43e807177effacc398624d72ff97838f76d16f0053bbbeb6774f002ea81fa4214aff6c099a20243efffeabacf9962aff557834d4f926ff42e29d50331efe802aca14ca1aff43641f242e16ff519e403f4f0effc08cdcc15c0ad else
                  0x10040f03fe94e84ffacc398624d78ff8c50d36b7d74ffbb6e47053470ff92583e817854ff9db8220e7d50ff388ca5256c4d007d93df646c41002a97e9675230fff5078d0b092d0011bc8ff49429006a95970c6e1d00a96687e84110d))) else
            (if s < 37 then
              (if s < 36 then
                0xffd1f42b645c8aff9103eb7b0e86ff294136a37c82ffdf8d3b09307b0052f04f976777000b5fe38d0556ffd610035a5c52ffca6fa3a3b733003dd2b831ee2effc1e2a24b8e22a else
                0xff751bad11826cffa067e058a0490017347d4ec03cffa63466a3f438ffbff524f47324ffdf8d3b0930190052f04f976714ffda5473a2410cfff8b052afca08ffdcb77185ac04a) else
              (if s < 38 then
                0x10017e81076217eff41ee4e98a473000b5fe38d055affbcd48a97214f002ea81fa42142ffc97ca2bb103f0023483c171c3affd98ca0269e2affc35755d2041efffe5f94f34a1affab6f455be316ffe4071ed5e20ac else
                (if s < 39 then
                  0x1000851cdab9b90ffb6e8bcd2cf850039af6d2d7280feb18805faa778ff81e18543f874ffafdedf4d5271003c8dd7017a60ff92583e81785cfe8db760554854fe880ead1e9150feed4f7ffca84cff388ca5256c4500255959b2ba40ffc3e88b3d0430ff893132942e2cff9080dfe46429008c9fbcc4d920ffd75b81c99f1d000ab4cb8f06113 else
                  0x1004f9aee8c357effb08b6760056effd610035a5c5affbcd48a97214b0053bbbeb67743006af03c05373f0029cbc210d33aff63c68db4fc26ff4a4e92ef191eff29dbcdf8491aff99e9817b4e16ffe1a420f2770ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10026adacb924910026f67055d4850051977da39380ffb72e8c9d8878ff2d3ce8347974ffdddc3956ac70fffb695d0d1660ff9db8220e7d5cfe880ead1e9154fdfc0f0f161c50fe880ead1e914cff9db8220e7d44fffb695d0d1640ffdddc3956ac30ff2d3ce834792cffb72e8c9d88290051977da393210026f67055d41d0026adacb924113 else
                0xffe1a420f27792ff99e9817b4e8aff29dbcdf84986ff4a4e92ef1982ff63c68db4fc7b0029cbc210d367006af03c0537630053bbbeb6775effbcd48a972156ffd610035a5c46ffb08b67600533004f9aee8c3522c) else
              (if s < 43 then
                0x1000ab4cb8f0690ffd75b81c99f85008c9fbcc4d980ff9080dfe46478ff893132942e74ffc3e88b3d047100255959b2ba60ff388ca5256c5cfeed4f7ffca854fe880ead1e9150fe8db76055484cff92583e817845003c8dd7017a40ffafdedf4d5230ff81e18543f82cfeb18805faa7290039af6d2d7220ffb6e8bcd2cf1d000851cdab9b113 else
                (if s < 44 then
                  0xffe4071ed5e296ffab6f455be38afffe5f94f34a86ffc35755d20482ffd98ca0269e770023483c171c66ffc97ca2bb1063002ea81fa4215effbcd48a972153000b5fe38d0546ff41ee4e98a42f0017e810762122c else
                  0xffdcb77185ac9cfff8b052afca98ffda5473a241950052f04f97678cffdf8d3b093088ffbff524f4737cffa63466a3f4690017347d4ec064ffa067e058a058ff751bad118234a))) else
            (if s < 47 then
              (if s < 46 then
                0xffc1e2a24b8e7f003dd2b831ee72ffca6fa3a3b76effd610035a5c4f000b5fe38d054b0052f04f97672affdf8d3b093026ff294136a37c1eff9103eb7b0e1affd1f42b645c16a else
                0x100a96687e84191006a95970c6e850011bc8ff49478fff5078d0b0975002a97e9675271007d93df646c60ff388ca5256c54ff9db8220e7d50ff92583e81784cffbb6e47053430ff8c50d36b7d2cffacc398624d290040f03fe94e1cd) else
              (if s < 48 then
                0xffc08cdcc15c96ff519e403f4f92ff43641f242e8afe802aca14ca86ff42e29d503382ff557834d4f97afffeabacf99676ff6c099a202463002ea81fa421570053bbbeb67752ff97838f76d132ffacc398624d2f00bf43e8071722d else
                (if s < 49 then
                  0x10000b393276190ff192fad8aae81007a696b6f9b7900b83c23a189750029db33e6c971007d93df646c5d00255959b2ba54fffb695d0d1651003c8dd7017a4cffe5f3ae76fb310038e3fe0e622d00659e73c4ae28ff983d4b286e20d else
                  0xffac22d8834496fffb04c82790930005ba319d5f8aff2e08d5fca987002ede06ec8482ff722d37be847affae1d7570c476ff6c099a202466ffd33af3092062ff6c099a20245effc97ca2bb1057006af03c053752ffc6a103108833002c6e5db0002f007e53a81dc922f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x10013b5539baf9d00281f57d9c799001301c0744e94ff80f26262408cffaf71c8772e7d007d93df646c690017347d4ec059007faac54db3348 else
                0xffab6f455be396ff66bbd7a4c892ff861236792c8afeec7e388ce886ff30286e2a9182ff8b089131427b003c7e652b8476ff6c099a2024630023483c171c570029cbc210d352ffb7f6546da132ffffb3e7f9b42f001690f3463722d) else
              (if s < 53 then
                0xffd75b81c99f9cffec79192f18990080c209b1e0950029a557232088ffe724a68d427d007d93df646c64ffa63466a3f459000eaaaea2e7348 else
                (if s < 54 then
                  0x100151d9765799f00151d9765799affe8b51739d28e3 else
                  0x100037121021c6cff751bad118249007faac54db33d000eaaaea2e738ff3f40ab32b525000b5fe38d0518ffd610035a5c15008335d52de80cffe30d94edb708ffdce5de507304a))) else
            (if s < 57 then
              (if s < 56 then
                0x10017347d4ec07effdd91f5107572ffca6fa3a3b75affb08b6760054eff97838f76d142ffc6a10310883effb7f6546da13aff8dac6101bc2b006af03c05371f0029cbc210d31b0053bbbeb67716fff9d84962bc0ac else
                0x1001ee2c0f1d290ffca6fa3a3b7850026adacb92480ff16da61b90978ff6f24e10b2974ff4dc8e231ee710029db33e6c961002a97e967525cffc3e88b3d0454ffdddc3956ac50ffafdedf4d524cffbb6e47053444ffe5f3ae76fb40ff5a6a9279e230ff66649865d92cff1c0512fe6d28fffb695d0d1620ff92583e81781cff1d937bb712113) else
              (if s < 58 then
                0xffa63466a3f47effdd91f510756f003dd2b831ee5aff41ee4e98a44affacc398624d43002c6e5db0003effffb3e7f9b43aff51fc2a8999270023483c171c1f002ea81fa4211affc97ca2bb101700a0284040310ec else
                (if s < 59 then
                  0x100a50154d6ed90ffa63466a3f485003de22a07e480ff3d447846b178ff4833a9033274ff6f24e10b297100b83c23a18960fff5078d0b095cff893132942e54ff2d3ce8347950ff81e18543f84cff8c50d36b7d450038e3fe0e6240ff66649865d930fe8db76055482cfea2effa953c29003c8dd7017a20ff388ca5256c1cff23bb325456113 else
                  0xff79e16c1ae592ff9ee4b953be8affc31ff6538186fff8b052afca82ffd512bc59ec7b003c7e652b8466ffae1d7570c462fffeabacf9965effd98ca0269e570052f04f976746ff8dac6101bc32ffa63466a3f422c))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x100c9f8b3961d9100648064eb1280feea0810a8fe78ff3d447846b174ff16da61b90971007a696b6f9b610011bc8ff4945cff9080dfe46454ffb72e8c9d8850feb18805faa74cffacc398624d4500659e73c4ae40ff1c0512fe6d30fea2effa953c2cfd5c20e9e8622900255959b2ba20ff9db8220e7d1cffc3e3729487112 else
                0x10024f75ebf3097003dd2b831ee870017347d4ec082ffd512bc59ec76ff8b0891314266ff722d37be8462ff557834d4f95eff63c68db4fc52ffdf8d3b093046ff51fc2a89992f0017347d4ec022b) else
              (if s < 63 then
                0xffaeab9cea089cff89b43e2ad898ff0395aa45bd95003dd2b831ee8cffca6fa3a3b788fff272af950a7cffe724a68d4268ffaf71c8772e64ffbff524f47358ff3f40ab32b534a else
                (if s < 64 then
                  0x100d0ec8ffde67effa63466a3f4730017347d4ec06effc1e2a24b8e5b004f9aee8c354f0017e81076214b00bf43e8071743007e53a81dc93f001690f346373affa63466a3f42b0017347d4ec026ffe99d7984901eff6c099a20241affe99d79849016e else
                  0xff983d4b286e9100687647fef38500648064eb1279003de22a07e4750026adacb92470ff192fad8aae61008c9fbcc4d9550051977da393510039af6d2d724cff983d4b286e40fffb695d0d1631003c8dd7017a2d00255959b2ba29007d93df646c1ce))) else
            (if s < 67 then
              (if s < 66 then
                0x1002a97e96752970053bbbeb67792ffe99d7984908affbf4601bdd786ff7e8c037bae830017347d4ec07afff8b052afca76ff30286e2a9167002ede06ec8462ff42e29d50335effc35755d20456ff4a4e92ef1952ff294136a37c47006af03c0537330023483c171c2effe99d798490230 else
                0x10040f03fe94e9100687647fef380ffa63466a3f474ffca6fa3a3b771006a95970c6e5cffd75b81c99f550026f67055d450ffb6e8bcd2cf4d0040f03fe94e44ff92583e817830ff388ca5256c2cff9db8220e7d29007d93df646c20d) else
              (if s < 68 then
                0x1006b882950a096ffebf909dee592ffacc398624d8affbf4601bdd783003dd2b831ee7affc31ff6538176feec7e388ce866ff2e08d5fca962fe802aca14ca5efffe5f94f34a56ff29dbcdf84952ff9103eb7b0e470029cbc210d333002ea81fa4212eff6c099a202422f else
                (if s < 69 then
                  0xffd3487e6ac69cff92583e817898ff92583e81789500151d9765798cffca6fa3a3b77d0029a557232068ffdf8d3b093059000b5fe38d05348 else
                  0x1002a97e96752970053bbbeb67792ff598730c49a8affacc398624d86ffe99d79849082ff9ee4b953be76ff861236792c670005ba319d5f62ff43641f242e5effab6f455be356ff99e9817b4e52ffd1f42b645c470053bbbeb67732ffc97ca2bb102effe99d79849022f)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfffeabacf9969cfffeabacf99698ff96e8f822049500151d97657989003dd2b831ee7cff80f2626240650052f04f976758ffd610035a5c348 else
                0x1002a3b2ecaf28effe8b51739d26a2) else
              (if s < 73 then
                0x1006bfcbd5b30910040f03fe94e84ff983d4b286e8100c9f8b3961d7900a50154d6ed75001ee2c0f1d2710000b39327616100a96687e8415d000ab4cb8f06550026adacb92451000851cdab9b4cff1d937bb71230ff23bb3254562cffc3e372948728e else
                (if s < 74 then
                  0x1002a58ea4a81970053bbbeb6778affebf909dee5870053bbbeb67782ff79e16c1ae576ff66bbd7a4c866fffb04c8279062ff519e403f4f5effe1a420f2775300a0284040312ea else
                  0xff17a64f81399cff02289f0e0a98fea7829e03d094ff96e8f822048cff92583e817888ff0395aa45bd7d0080c209b1e069001301c0744e64ffda5473a24159008335d52de834a))) else
            (if s < 78 then
              (if s < 76 then
                0x1002a58ea4a8193002a97e967528b006b882950a087002a97e96752830024f75ebf307affab6f455be366ffac22d8834462ffc08cdcc15c5effe4071ed5e256fff9d84962bc32a else
                (if s < 77 then
                  0xff32d5cedb799cff4583b7521698ff02289f0e0a94fffeabacf9968cff92583e817888ff89b43e2ad87cffec79192f186900281f57d9c764fff8b052afca58ffe30d94edb734a else
                  0xfffdd2ae9f4b9f00151d9765796a2)) else
              (if s < 79 then
                0xff08dcfd9eae9cff32d5cedb7998ff17a64f813994fffeabacf9968cffd3487e6ac688ffaeab9cea087cffd75b81c99f690013b5539baf64ffdcb77185ac58ffdce5de507334a else
                (if s < 80 then
                  0xfffdd2ae9f4b9b00151d9765796a2 else
                  0x10012f04604c4a01)))))))

theorem tail11_valid : tail11.valid = true := by decide +kernel

def tail12 : Block where
  ops := [
    ⟨-458039386934,[(false,2,3),(false,1,0),(true,1,2)],28,true,true,false,(2,1)⟩,
    ⟨642215111140,[(false,1,0),(true,1,2),(false,2,3)],29,true,true,false,(2,1)⟩,
    ⟨849692021748,[(false,2,3),(false,1,2),(true,1,0)],36,false,false,true,(2,1)⟩,
    ⟨-1059503074241,[(false,1,2),(true,1,0),(false,2,3)],37,false,false,true,(2,1)⟩,
    ⟨300771038257,[(true,2,3),(false,1,0),(true,1,2)],48,true,true,false,(2,1)⟩,
    ⟨-433574887056,[(false,1,0),(true,1,2),(true,2,3)],49,true,true,false,(2,1)⟩,
    ⟨516154411033,[(true,2,3),(false,1,2),(true,1,0)],56,false,false,true,(2,1)⟩,
    ⟨-187250841262,[(false,1,2),(true,1,0),(true,2,3)],57,false,false,true,(2,1)⟩,
    ⟨819092149393,[(false,0,1),(false,2,1),(true,2,3)],72,false,true,false,(3,1)⟩,
    ⟨-936102340924,[(false,2,1),(true,2,3),(false,0,1)],73,false,true,false,(3,1)⟩,
    ⟨543983952797,[(true,0,1),(false,2,3),(true,2,1)],80,false,false,false,(3,1)⟩,
    ⟨-185605042413,[(false,2,3),(true,2,1),(true,0,1)],81,false,false,false,(3,1)⟩,
    ⟨189566403499,[(true,3,2),(true,1,0)],100,true,true,true,(4,1)⟩,
    ⟨302370844305,[(true,3,2),(false,1,0)],101,true,true,true,(4,1)⟩,
    ⟨21232217863,[(true,1,0),(false,2,3)],106,false,false,true,(2,1)⟩,
    ⟨358437760874,[(false,3,2),(false,1,0)],118,true,true,true,(4,1)⟩,
    ⟨-635020602014,[(false,3,2),(false,2,1),(true,2,3)],64,false,true,true,(3,1)⟩,
    ⟨276947892900,[(false,2,1),(true,2,3),(false,3,2)],65,false,true,true,(3,1)⟩,
    ⟨-882955742728,[(false,3,1)],6,false,true,true,(4,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xff0bc09582c4001 else
                0x100a6e91c5ed406fe64d77923f0022) else
              (if s < 3 then
                0x10202157deb056d00d1efd1de1a49006a5014b8f73d00c5d59753f438ffef4335f2c025001402b2006718ff0950b2143f1500fe45405e730cffd9095d464108fe0d071fd26404a else
                (if s < 4 then
                  0xfe64d77923f03700a6e91c5ed4022 else
                  0x10112cbde6b206d00782d33481948ffd4c913cf133cff2aad1077e439000025ddbff525007ea7f8639d18ff0950b2143f15005d542010be0d00b0cc303ce208ffd9095d464104a))) else
            (if s < 7 then
              (if s < 6 then
                0x100ef499f7fe56f0059c29e96014aff0950b2143f42ff9ed7b2fe233efd6e282b382f3affef1d5832cb2700c5d59753f41f005b3050f0be1b00c5d59753f41700d1cad6e5820ea else
                0xfe25b292e6d56cff90e1b5031448ffd4c913cf133d005b3050f0be38ffae616064d425007ea7f8639d18ff9ed7b2fe231500b0c52c436e0d005d542010be0900fe45405e7304a) else
              (if s < 8 then
                0xff016e0747bf72fe1178ad33f66eff6c134daaf54effaca13410064b007ea7f8639d43001402b200673f007ea7f8639d3b00019a4e94d92affaca134100626ffd4c913cf131f006a5014b8f71affd4c913cf131700d1cad6e5820ad else
                (if s < 9 then
                  0xfe5dcdaca8ed78ff5c5fa5612e74fe5d21f2150970ff407a48944754ffd466fae95250ffdacacd8f594cff955ab99cca4500958700e9e44100709ff4a13231006f05a60c592d000ac4324f2a2900958700e9e420ff955ab99cca1d00fcac916c3010e else
                  0x100a6e91c5ed436fe64d77923f0122)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1003093ed2b546cff9b0cec417049013c701d48b83cff9b0cec417024fe64d77923f014ff9ed7b2fe230cff0950b2143f08ff0950b2143f048 else
                0x101fcb87cf09e72ffd4c913cf136eff1d536414a65b014ae5979d114eff0950b2143f4b018aa479913d43016a575655093effd9095d46413b0136e2e59caa2afe64d77923f016ffd4c913cf130f00c5d59753f40ac) else
              (if s < 13 then
                0xff4787e6065d6cfe1704a58d8349003c43d5fb9e38ffb22d2c699325007ea7f8639d0d007ea7f8639d09001402b20067047 else
                (if s < 14 then
                  0x1011964de0d0872ff7182d38fc96eff87f8aa77dc5b013cdc857fe74efc755aea0f014b001083b6b9874300fe45405e733efe9b2c706a293b00be348d1c4a2aff0732bed6d227006a5014b8f70f005b3050f0be0ac else
                  0x1005a0a0bd49879013d5daab82e74ffeacdcaf8ff70ff955ab99cca5d010bdcf12825550119e603454f50fe96d2e30d464cffd19e8f98684500460759d4313100beb5b254912cff6c25d2956228ff955ab99cca10c))) else
            (if s < 17 then
              (if s < 16 then
                0xfe64d77923f07f017e7e2c16b172fefad507a5d76f001d7fab61c05b0137508d265a4efec4e3a6d4e74b005d542010be4300794ad2d0283f00246cf70a183b00b8a894c2bd2aff260bf3d6c426ffd4c913cf130f00c5d59753f40ad else
                0xfe64d77923f080feddb7acfd9178fe443f024ef974ff0e4b9a28e57100958700e9e460ffa9300eb86554ffa53e64f3b150ff443cfaf9d54d01d1f71e329c40ffd466fae95230ff3aee503aba2cff6f73e72ac22900958700e9e410d) else
              (if s < 18 then
                0xfe64d77923f082ff260bf3d6c47b00ff3113cf3577013025ac0ceb67009a9eab230763002ff964bfd15effbb92f4c0a85700948bcd6bff5300d1cad6e58246ff260bf3d6c43300ff3113cf352eb else
                (if s < 19 then
                  0x100d10f6113a06cffda0782882548fffc0e563b4c3d0054106bf15b38fd8c1914571824ffb22d2c699318ff9b0cec417014ffae616064d40d000025ddbff508ffef4335f2c004a else
                  0xff260bf3d6c47f01cdce4c018272ffaca13410066f00460759d4315b003ee8115c484eff6c25d295624b013cdc857fe743018b60f917b53f00f6d52babb63b006de1aff2c32afd3d231e4eb426ff260bf3d6c41eff0732bed6d21affaca13410060effef1d5832cb0af))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xfe5dcdaca8ed91005a0a0bd49884feddb7acfd9181064364bf2bc679021ed3ea650e75007df5df41b870fefa72eec016610261fdbcd55355002cad0e70a850ffc46be61cb84d0119e603454f44ffe9ab7033094100f77d97d6d9310058461387562cfd956931d60a28ff6f73e72ac220ff6c25d295621d000ac4324f2a112 else
                0x100ff3113cf357f008a56673e0e6efd6c0a37fac25affaca13410064f00819cf4b4934afe757684a9a142fec4e3a6d4e73efea45d9e55af3b006de1aff2c32700b8a894c2bd1f00be348d1c4a1b0136e2e59caa1700019a4e94d90ed) else
              (if s < 23 then
                0xff5c5fa5612e91013d5daab82e84fe443f024ef981021ed3ea650e790195dfada15a74ff14a9e8320870ff6f73e72ac260fe1704a58d835d0148a07a17885500a41ecbe6df5100d07346cf6f4d007802c3bd8744ff443cfaf9d54100a4da41b8c13100e5137d64782d00584613875628ff3aee503aba2100beb5b254911d006f05a60c59113 else
                (if s < 24 then
                  0xff016e0747bf9301fcb87cf09e8b011964de0d0887017e7e2c16b18301cdce4c01827aff9b0cec417066ff260bf3d6c462fdd0fd4bb9525f01a545bac7b456ffaca134100652ff0732bed6d24700718f1008773300ff3113cf3522d else
                  0xfe5d21f2150990ffeacdcaf8ff84ff0e4b9a28e581007df5df41b878ff14a9e8320874fda820f13ed2710014e25c63f66100beb5b254915d00e555a33365550001140959fa50ff7a935865fe4d00c5d59753f444ff64c303790d4101726532df743100a4da41b8c12d00f77d97d6d928ffd466fae9522100460759d4311d00709ff4a132113))) else
            (if s < 27 then
              (if s < 26 then
                0x100ef499f7fe596fe1178ad33f692ffd4c913cf138aff7182d38fc986fefad507a5d782ffaca13410067b008a56673e0e7700782d3348196701775e47174e6300be348d1c4a5f00407b617aa456ff1eecab5edb5300460759d431470080f6c2f5483300718f1008772eff260bf3d6c4230 else
                0x10202157deb059d0112cbde6b2098fe25b292e6d595003093ed2b548cff4787e6065d8900d10f6113a07d00beb5b2549168ff66875551686500b20a71831b5900d74779291434a) else
              (if s < 28 then
                0x100a6e91c5ed412fe64d77923f0062 else
                (if s < 29 then
                  0x100beb5b254916d00beb5b25491490054106bf15b25003c43d5fb9e19005b3050f0be0cff2aad1077e40900c5d59753f4047 else
                  0x1013025ac0ceb7eff9b0cec41707300782d3348196f00055d00fa674f013e02ca9c0d4afea45d9e55af2b00f6d52babb62700246cf70a181efe9b2c706a291affd9095d464117007ea7f8639d0efd6e282b382f0ac)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xff66875551686cff668755516848fe64d77923f03cfffc0e563b4c25013c701d48b814ffd4c913cf130cffd4c913cf1309006a5014b8f7048 else
                0x1009a9eab23077eff260bf3d6c47301775e47174e6efefad507a5d74f023d33de6b424afe64d77923f03efec4e3a6d4e72b018b60f917b52700794ad2d0281f00fe45405e731b016a5756550917001402b200670eff9ed7b2fe230ad) else
              (if s < 33 then
                0x100958700e9e480fefa72eec01678ff6f73e72ac2750014e25c63f670fe03c3a0d45554ff0e4b9a28e550ff1e330e78354cfe64d77923f040ff64c303790d30ff443cfaf9d52cffe9ab7033092901d1f71e329c2100958700e9e410d else
                (if s < 34 then
                  0x1002ff964bfd17efdd0fd4bb9527300be348d1c4a6eff40eee664754f011964de0d084afe757684a9a12b013cdc857fe727005d542010be1f001083b6b9871b018aa479913d17007ea7f8639d0eff0950b2143f0ac else
                  0xff955ab99cca84fe1704a58d837500beb5b2549171007ea7f8639d54ffc62fde69fa51013d5daab82e4d00c5d59753f431007802c3bd872d0119e603454f28ffd19e8f98681cff955ab99cca10b))) else
            (if s < 37 then
              (if s < 36 then
                0xff1d536414a68aff87f8aa77dc87001d7fab61c08300460759d4317afd6c0a37fac276ffdb621370fb56ff9cb9bfc0b65300460759d43132ff0732bed6d22f00d1cad6e58222a else
                0x100b20a71831b6d0133b6863bf648ff66875551683d00beb5b2549138ffda0782882524fe1704a58d8318ff9b0cec417014ff90e1b503140d00782d3348190900d1efd1de1a04a) else
              (if s < 38 then
                0xffbb92f4c0a87f01a545bac7b47300407b617aa46effdb621370fb5b01246e2d039a4f011964de0d0843023d33de6b423f013e02ca9c0d3b00819cf4b4932aff6c25d2956226fec4e3a6d4e71efc755aea0f011aff0950b2143f16ffaca13410060f0059c29e96010af else
                (if s < 39 then
                  0xff407a48944791010bdcf1282584ffa9300eb865810261fdbcd553790148a07a17887500e555a3336570fe03c3a0d45561007ea7f8639d5d0195dfada15a5500d154ab31b2510062292765644d013d5daab82e44ff1e330e783540ff7a935865fe3100d07346cf6f2cffc46be61cb828ff443cfaf9d520fe96d2e30d461cffdacacd8f59113 else
                  0x100948bcd6bff7effaca134100672ff1eecab5edb6eff9cb9bfc0b65afdbe19e143fc4f01246e2d039a4aff40eee6647542fefad507a5d73f00055d00fa673affaca13410062b003ee8115c48270137508d265a1f013cdc857fe71b014ae5979d1116ff6c134daaf50ef)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffd466fae952910119e603454f84ffa53e64f3b181002cad0e70a87900a41ecbe6df750001140959fa70ff0e4b9a28e560ffc62fde69fa5d00d154ab31b2550013bfe40d3a5100d154ab31b24cffc62fde69fa44ff0e4b9a28e5410001140959fa3100a41ecbe6df2d002cad0e70a828ffa53e64f3b1210119e603454f1cffd466fae952113 else
                0xff6c134daaf593014ae5979d118b013cdc857fe7870137508d265a83003ee8115c487affaca13410067700055d00fa6766fefad507a5d762ff40eee664755f01246e2d039a56fdbe19e143fc52ff9cb9bfc0b646ff1eecab5edb32ffaca13410062f00948bcd6bff22f) else
              (if s < 43 then
                0xffdacacd8f5990fe96d2e30d4684ff443cfaf9d580ffc46be61cb87900d07346cf6f74ff7a935865fe70ff1e330e783561013d5daab82e5d0062292765645500d154ab31b2510195dfada15a4d007ea7f8639d44fe03c3a0d4554100e555a33365310148a07a17882d0261fdbcd55328ffa9300eb86521010bdcf128251cff407a489447113 else
                (if s < 44 then
                  0x10059c29e960196ffaca134100692ff0950b2143f8afc755aea0f0186fec4e3a6d4e782ff6c25d295627b00819cf4b49377013e02ca9c0d67023d33de6b4263011964de0d085f01246e2d039a52ffdb621370fb4700407b617aa43301a545bac7b42effbb92f4c0a822f else
                  0x100d1efd1de1a9d00782d33481998ff90e1b5031494ff9b0cec41708cfe1704a58d8388ffda078288257d00beb5b2549168ff6687555168650133b6863bf65900b20a71831b34a))) else
            (if s < 47 then
              (if s < 46 then
                0x100d1cad6e5827eff0732bed6d27300460759d4316eff9cb9bfc0b64effdb621370fb4afd6c0a37fac22b00460759d43127001d7fab61c01eff87f8aa77dc1aff1d536414a616a else
                0xff955ab99cca90ffd19e8f9868850119e603454f79007802c3bd877500c5d59753f471013d5daab82e54ffc62fde69fa51007ea7f8639d4d00beb5b2549130fe1704a58d832cff955ab99cca1cb) else
              (if s < 48 then
                0xff0950b2143f97007ea7f8639d93018aa479913d8b001083b6b98787005d542010be83013cdc857fe77afe757684a9a177011964de0d0856ff40eee664755300be348d1c4a32fdd0fd4bb9522f002ff964bfd122c else
                (if s < 49 then
                  0x100958700e9e49101d1f71e329c80ffe9ab70330978ff443cfaf9d574ff64c303790d70fe64d77923f060ff1e330e783554ff0e4b9a28e550fe03c3a0d4554d0014e25c63f630ff6f73e72ac22cfefa72eec0162900958700e9e420d else
                  0xff9ed7b2fe2397001402b2006793016a575655098b00fe45405e738700794ad2d02883018b60f917b57afec4e3a6d4e776fe64d77923f063023d33de6b4256fefad507a5d75301775e47174e32ff260bf3d6c42f009a9eab230722d)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1006a5014b8f79cffd4c913cf1398ffd4c913cf1395013c701d48b88cfffc0e563b4c7cfe64d77923f064ff668755516858ff6687555168348 else
                0xfd6e282b382f97007ea7f8639d92ffd9095d46418afe9b2c706a298700246cf70a188300f6d52babb67afea45d9e55af77013e02ca9c0d5700055d00fa675300782d33481932ff9b0cec41702f013025ac0ceb22c) else
              (if s < 53 then
                0x100c5d59753f49cff2aad1077e499005b3050f0be95003c43d5fb9e890054106bf15b7d00beb5b254915900beb5b25491347 else
                (if s < 54 then
                  0xfe64d77923f09b00a6e91c5ed48e2 else
                  0x100d7477929146d00b20a71831b48ff66875551683d00beb5b254913900d10f6113a024ff4787e6065d19003093ed2b5414fe25b292e6d50d0112cbde6b20090202157deb0504a))) else
            (if s < 57 then
              (if s < 56 then
                0xff260bf3d6c47f00718f100877730080f6c2f5486f00460759d4315aff1eecab5edb4f00407b617aa44b00be348d1c4a4301775e47174e3f00782d3348193b008a56673e0e2affaca134100626fefad507a5d71eff7182d38fc91affd4c913cf1316fe1178ad33f60f00ef499f7fe50b0 else
                0x100709ff4a1329100460759d43184ffd466fae9528100f77d97d6d97900a4da41b8c17501726532df7470ff64c303790d6100c5d59753f45cff7a935865fe550001140959fa5100e555a333654d00beb5b25491450014e25c63f640fda820f13ed230ff14a9e832082d007df5df41b828ff0e4b9a28e520ffeacdcaf8ff1cfe5d21f21509113) else
              (if s < 58 then
                0x100ff3113cf357f00718f1008776eff0732bed6d25affaca13410064f01a545bac7b44afdd0fd4bb95242ff260bf3d6c43eff9b0cec41703b01cdce4c018227017e7e2c16b11f011964de0d081b01fcb87cf09e16ff016e0747bf0ed else
                (if s < 59 then
                  0x1006f05a60c599100beb5b2549184ff3aee503aba810058461387567900e5137d64787500a4da41b8c170ff443cfaf9d561007802c3bd875d00d07346cf6f5500a41ecbe6df510148a07a17884cfe1704a58d8344ff6f73e72ac240ff14a9e83208310195dfada15a2d021ed3ea650e28fe443f024ef921013d5daab82e1cff5c5fa5612e113 else
                  0x100019a4e94d9930136e2e59caa8b00be348d1c4a8700b8a894c2bd83006de1aff2c37afea45d9e55af66fec4e3a6d4e762fe757684a9a15f00819cf4b49356ffaca134100652fd6c0a37fac247008a56673e0e3300ff3113cf3522d))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1000ac4324f2a90ff6c25d2956284ff6f73e72ac280fd956931d60a790058461387567500f77d97d6d970ffe9ab703309610119e603454f5cffc46be61cb855002cad0e70a8510261fdbcd5534cfefa72eec01641007df5df41b831021ed3ea650e2d064364bf2bc628feddb7acfd9121005a0a0bd4981cfe5dcdaca8ed112 else
                0xffef1d5832cb96ffaca134100692ff0732bed6d286ff260bf3d6c482fd3d231e4eb47b006de1aff2c37700f6d52babb667018b60f917b563013cdc857fe75eff6c25d2956257003ee8115c485300460759d43146ffaca13410063301cdce4c01822eff260bf3d6c422f) else
              (if s < 63 then
                0xffef4335f2c09d000025ddbff598ffae616064d494ff9b0cec41708cffb22d2c699388fd8c191457187d0054106bf15b68fffc0e563b4c64ffda078288255900d10f6113a034a else
                (if s < 64 then
                  0x100ff3113cf3572ff260bf3d6c46f00d1cad6e5825b00948bcd6bff4effbb92f4c0a84b002ff964bfd143009a9eab23073f013025ac0ceb3b00ff3113cf352aff260bf3d6c426fe64d77923f01eb else
                  0x100958700e9e490ff6f73e72ac278ff3aee503aba74ffd466fae9527101d1f71e329c60ff443cfaf9d554ffa53e64f3b150ffa9300eb8654d00958700e9e440ff0e4b9a28e530fe443f024ef92cfeddb7acfd9128fe64d77923f020d))) else
            (if s < 67 then
              (if s < 66 then
                0x100c5d59753f496ffd4c913cf1392ff260bf3d6c47b00b8a894c2bd7700246cf70a186700794ad2d02863005d542010be5efec4e3a6d4e7570137508d265a53001d7fab61c046fefad507a5d733017e7e2c16b12efe64d77923f022d else
                0xff955ab99cca90ff6c25d295627900beb5b254917500460759d43170ffd19e8f98685cfe96d2e30d46550119e603454f51010bdcf128254cff955ab99cca44ffeacdcaf8ff31013d5daab82e2d005a0a0bd49828c) else
              (if s < 68 then
                0x1005b3050f0be97006a5014b8f792ff0732bed6d27b00be348d1c4a76fe9b2c706a296700fe45405e7363001083b6b9875efc755aea0f0157013cdc857fe752ff87f8aa77dc46ff7182d38fc933011964de0d082ec else
                (if s < 69 then
                  0x1001402b200679d007ea7f8639d99007ea7f8639d94ffb22d2c69937d003c43d5fb9e68fe1704a58d8358ff4787e6065d347 else
                  0x100c5d59753f496ffd4c913cf1392fe64d77923f08b0136e2e59caa76ffd9095d464167016a5756550963018aa479913d5eff0950b2143f57014ae5979d1152ff1d536414a646ffd4c913cf133301fcb87cf09e2ec)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff0950b2143f9cff0950b2143f98ff9ed7b2fe2394fe64d77923f08cff9b0cec41707d013c701d48b864ff9b0cec417059003093ed2b54348 else
                0xfe64d77923f08f00a6e91c5ed46a2) else
              (if s < 73 then
                0x100fcac916c3090ff955ab99cca8500958700e9e481000ac4324f2a79006f05a60c597500709ff4a1327100958700e9e460ff955ab99cca5cffdacacd8f5954ffd466fae95250ff407a4894474cfe5d21f2150930ff5c5fa5612e2cfe5dcdaca8ed28e else
                (if s < 74 then
                  0x100d1cad6e58296ffd4c913cf138b006a5014b8f786ffd4c913cf1382ffaca13410067b00019a4e94d977007ea7f8639d67001402b2006763007ea7f8639d5effaca134100656ff6c134daaf552fe1178ad33f632ff016e0747bf2ed else
                  0x100fe45405e739d005d542010be9900b0c52c436e94ff9ed7b2fe238d007ea7f8639d88ffae616064d47d005b3050f0be68ffd4c913cf1364ff90e1b5031458fe25b292e6d534a))) else
            (if s < 78 then
              (if s < 76 then
                0x100d1cad6e5829300c5d59753f48b005b3050f0be8700c5d59753f482ffef1d5832cb7afd6e282b382f66ff9ed7b2fe2362ff0950b2143f5f0059c29e96015700ef499f7fe532a else
                (if s < 77 then
                  0xffd9095d46419d00b0cc303ce299005d542010be94ff0950b2143f8d007ea7f8639d89000025ddbff57cff2aad1077e468ffd4c913cf136500782d334819590112cbde6b2034a else
                  0x100a6e91c5ed49efe64d77923f06a2)) else
              (if s < 79 then
                0xfe0d071fd2649cffd9095d46419900fe45405e7394ff0950b2143f8d001402b2006788ffef4335f2c07d00c5d59753f469006a5014b8f76500d1efd1de1a590202157deb0534a else
                (if s < 80 then
                  0xfe64d77923f09f00a6e91c5ed49a2 else
                  0xff0bc09582c4a01)))))))

theorem tail12_valid : tail12.valid = true := by decide +kernel

def tail13 : Block where
  ops := [
    ⟨-307125328465,[(false,3,2),(false,1,0),(true,1,2)],20,true,true,false,(2,1)⟩,
    ⟨856804479710,[(false,2,3),(true,2,1),(false,0,1)],21,true,false,true,(3,1)⟩,
    ⟨531952238020,[(false,3,2),(false,1,2),(true,1,0)],32,false,false,true,(2,1)⟩,
    ⟨753064553457,[(false,0,1),(false,2,1),(true,2,3)],32,false,true,false,(3,1)⟩,
    ⟨-658887228851,[(false,1,2),(true,1,0),(false,3,2)],33,false,false,true,(2,1)⟩,
    ⟨-470556730003,[(false,2,1),(true,2,3),(false,0,1)],33,false,true,false,(3,1)⟩,
    ⟨323848722586,[(true,0,1),(false,2,3),(true,2,1)],40,true,false,true,(3,1)⟩,
    ⟨519878560225,[(true,3,2),(false,1,0),(true,1,2)],40,true,true,false,(2,1)⟩,
    ⟨-471247530199,[(false,2,3),(true,2,1),(true,0,1)],41,true,false,true,(3,1)⟩,
    ⟨-491626988763,[(false,1,0),(true,1,2),(true,3,2)],41,true,true,false,(2,1)⟩,
    ⟨61614076334,[(true,0,1),(false,2,1),(true,2,3)],52,false,true,false,(3,1)⟩,
    ⟨-224676014881,[(false,2,1),(true,2,3),(true,0,1)],53,false,true,false,(3,1)⟩,
    ⟨434254429406,[(true,3,2),(true,1,0)],107,false,true,true,(3,2)⟩,
    ⟨94141804857,[(false,0,1),(true,2,3)],108,false,false,false,(2,0)⟩,
    ⟨545091762269,[(false,3,2),(true,1,0)],108,false,true,true,(3,2)⟩,
    ⟨67894488472,[(false,3,2),(false,1,0)],121,false,true,true,(3,2)⟩,
    ⟨276345658699,[(false,2,0)],4,true,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x100a04c9f95c6001 else
                0x10080aef83a9613001f9da75b30062) else
              (if s < 3 then
                0x10120d730008f6d004b3760d8c4490059c4fc2a073d007bdad2fdc4390036626693f0250003e4cabe4918ff669742c24d15015d8d84744b0d00e0461630cb0900c2b82bf0dc04a else
                (if s < 4 then
                  0x10080aef83a9607001f9da75b30022 else
                  0x1001c7ac4869b6d000e587c31ae48ff92477557293d007bdad2fdc438ffc056a24c952500cc15db933018ff669742c24d1500db8259207d0d011d71a7cbea0900e0461630cb04a))) else
            (if s < 7 then
              (if s < 6 then
                0x101045c6b79f46f003cdee4a7164aff669742c24d43002e14c9952b3eff669742c24d3b0080aef83a962afff55ccc0cc527007bdad2fdc41f003458ba63731b007bdad2fdc417009f991593bd0eb else
                0xffe0747b53986d0019d44b98fc48ff92477557293d003458ba63733900934ff886c125004b66e3589a19002e14c9952b150139dfaa0ad60d00db8259207d09015d8d84744b04a) else
              (if s < 8 then
                0xffc3f9b6ccfd73000b7bcf674e4f004b66e3589a430003e4cabe493f004b66e3589a3b00d2f9563a2c2b0012f66d91bf1f0059c4fc2a071aff924775572917009f991593bd0aa else
                (if s < 9 then
                  0xff41a820fcc378ff7dae6a2fc67500820ad5a9ba70ffd72c137c2d54ffcbb04414df5100088f28bbf54cffb87de765af4500c77d86d2de41012d7adade8e30ffd9d28c69cc2cffcf2f5876912900c77d86d2de20ffb87de765af1d011f9483cc4a10e else
                  0x1001f9da75b30370080aef83a96022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1005506464e036cff8d88bf7b254900e71b2e2e0e3cff8d88bf7b25250080aef83a9615002e14c9952b0cff669742c24d08ff669742c24d048 else
                0x1013989745b6372ff92477557296eff6a7c0d80965b00c1936c1be84eff669742c24d4b019d314587f7430187d11bc36b3f00e0461630cb3b00bdaea15d9f2b0080aef83a9626ff92477557290f007bdad2fdc40ac) else
              (if s < 13 then
                0x100318914af906d00790b2d49e148ffd81b8ec0df3900790b2d49e125004b66e3589a0d00cc15db9330090003e4cabe49047 else
                (if s < 14 then
                  0x100bbbc63df0272ffe74dbba52c6effb1fe261ae75b00d2ca8cd4294efef420023d724b00fb3909e43b43015d8d84744b3f001669694dee3b008763a97b8f2aff8d88bf7b25270080aef83a961b0059c4fc2a070f003458ba63730ad else
                  0x1007ceff8082a7900fabd08848b75004b66e3589a70ffb87de765af5d00f4e60047a55500e3aedf8f6451007bdad2fdc44cff909976268e4500790b2d49e1310130051d66872cffb87de765af10b))) else
            (if s < 17 then
              (if s < 16 then
                0x1008a334f2f7272ff24b81774966f00797bacedc55b0059bf5f8a484effc0856bb2984b00db8259207d43009e3dbe1cd03f00ddcde6b83e3b000e587c31ae2aff9270a21d6d270012f66d91bf0f007bdad2fdc40ac else
                0xff324786d72c78fec4b828f49974ff874dcd252f7100c77d86d2de60ff5df7b96c0854ffb7e5e25c5350feeb8078e72d4d01ae98b500ec40ffcbb04414df30ff5e20e6324c2cff5939039004290080aef83a962100c77d86d2de10d) else
              (if s < 18 then
                0xff9270a21d6d7b00af56252bf17700d59fcf27cb67000e224854ed62ffc6a02fba9c5f0059ee28f04b570067d40c91a053009f991593bd4700131f9a58033300af56252bf12ea else
                (if s < 19 then
                  0x10113ca5d84936d00326a80a778490059ee28f04b3d0067d40c91a0390038fe6d6c7e2500790b2d49e118ff8d88bf7b251500934ff886c10cffc056a24c95090036626693f004a else
                  0xff9270a21d6d7f012c537519237300790b2d49e15b00b05d9093a14f00d2ca8cd4294300c1936c1be83f0059bf5f8a483b00326a80a7782aff9270a21d6d1eff8d88bf7b251b0080aef83a9616fff55ccc0cc50ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xff41a820fcc391007ceff8082a84ff324786d72c810580723def3279029da55c72827501623458a0d770ff5e20e6324c61022cc78c03ae550095e76d8e9b5100ca372979bc4d00e3aedf8f6444ff5df7b96c084101187131b11f3100ca372979bc2d014ae621b45228ff593903900420ffcf2f587691111 else
                0x100af56252bf17f0032eb23a9126eff8d88bf7b255afff63e3804ad4aff669742c24d42ffc0856bb2983efef420023d723b00326a80a77827000e587c31ae1f008763a97b8f1b00bdaea15d9f1700d2f9563a2c0f0080aef83a960ad) else
              (if s < 23 then
                0xff7dae6a2fc69100fabd08848b84fec4b828f49981029da55c72827902137f65281875008c9a2618cb70ff59390390046100790b2d49e15d00e6e821dd185501187131b11f5100d88fa5ab6a4d00f4e60047a544feeb8078e72d4100a43fe9c0493100f60dbd5c2e2d00ca372979bc28ff5e20e6324c210130051d66871cffd9d28c69cc113 else
                (if s < 24 then
                  0xffc3f9b6ccfd93013989745b638b00bbbc63df0287008a334f2f7283012c537519237aff8d88bf7b2566ff9270a21d6d6301180b9db57956ff8d88bf7b2547006d9d5b2bd0330080aef83a962f00af56252bf122c else
                  0x100820ad5a9ba91004b66e3589a84ff874dcd252f8101623458a0d779008c9a2618cb74ff6b8b2e5ba270ffcbb04414df6100af56252bf15d00a43fe9c04955006197b1a37a50ffe1b763099f4d007bdad2fdc444ffb7e5e25c5341007e48aa06d63100a43fe9c0492d01187131b11f28ffcbb04414df2100790b2d49e11d012d7adade8e113))) else
            (if s < 27 then
              (if s < 26 then
                0x101045c6b79f496ff92477557298affe74dbba52c86ff24b8177496830032eb23a91277000e587c31ae6700bdaea15d9f63008763a97b8f5effc9c305672d5300790b2d49e147006d9d5b2bd02f00131f9a580322c else
                0x10120d730008f9d001c7ac4869b98ffe0747b539895005506464e038d00318914af90890113ca5d84937d00af56252bf168ff9270a21d6d65006d9d5b2bd0590130131aafc434a) else
              (if s < 28 then
                0x10080aef83a9637001f9da75b30122 else
                (if s < 29 then
                  0x100af56252bf16d0130051d6687490067d40c91a024ffd81b8ec0df19003458ba63730d007bdad2fdc409007bdad2fdc4047 else
                  0x100d59fcf27cb7eff8d88bf7b2573000e587c31ae6f0080aef83a965affe74dbba52c4f008a334f2f724afef420023d722b0059bf5f8a482700ddcde6b83e1f001669694dee1b00e0461630cb17004b66e3589a0eff669742c24d0ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xff9270a21d6d6cff9270a21d6d490080aef83a963d0059ee28f04b2500e71b2e2e0e14ff92477557290cff9247755729090059c4fc2a07048 else
                0x1000e224854ed7eff9270a21d6d7300bdaea15d9f6effa5670faf2c4f013989745b634affc0856bb2982b00c1936c1be827009e3dbe1cd01f015d8d84744b1b0187d11bc36b170003e4cabe490f002e14c9952b0ac) else
              (if s < 33 then
                0x100c77d86d2de80ff5e20e6324c78ff593903900474ffcbb04414df710080aef83a9660fec4b828f49954ff874dcd252f50ff324786d72c4cffb7e5e25c5330feeb8078e72d2cff5df7b96c082901ae98b500ec2100c77d86d2de10d else
                (if s < 34 then
                  0xffc6a02fba9c7f008763a97b8f6eff92477557294f00bbbc63df024b0080aef83a9642ff669742c24d2b00d2ca8cd4292700db8259207d1f00fb3909e43b1b019d314587f717004b66e3589a0eff669742c24d0ac else
                  0xffb87de765af8500790b2d49e17500af56252bf17100cc15db933055007ceff8082a5100fabd08848b4d007bdad2fdc43100f4e60047a52d00e3aedf8f6428ff909976268e1cffb87de765af10b))) else
            (if s < 37 then
              (if s < 36 then
                0xff6a7c0d80968affb1fe261ae78700797bacedc58300790b2d49e17aff8d88bf7b25770080aef83a966700318914af9057005506464e035300790b2d49e132ff8d88bf7b252f009f991593bd22b else
                0x1006d9d5b2bd06d004b743b3da248ff9270a21d6d3d0130051d66873900326a80a7782500790b2d49e118ff8d88bf7b25150019d44b98fc0d000e587c31ae09004b3760d8c404a) else
              (if s < 38 then
                0x10059ee28f04b7f01180b9db5797300318914af905b0113ca5d84934f0080aef83a964b00bbbc63df0243013989745b633f008a334f2f723afff63e3804ad2affc0856bb2981efef420023d721aff669742c24d17003cdee4a7160ad else
                (if s < 39 then
                  0xffd72c137c2d9100f4e60047a584ff5df7b96c0881022cc78c03ae7900e6e821dd187500a43fe9c04970fec4b828f4996100cc15db93305d02137f6528185501623458a0d75101c80b29ea764d00fabd08848b44ff324786d72c40ffe1b763099f3100d88fa5ab6a2d00ca372979bc28feeb8078e72d21007bdad2fdc41d00088f28bbf5113 else
                  0x10067d40c91a07effc9c305672d6f005506464e035b0113ca5d84934aff924775572942ffa5670faf2c3effe74dbba52c3b00b05d9093a1270059bf5f8a481f00d2ca8cd4291b00c1936c1be817000b7bcf674e0ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffcbb04414df9100e3aedf8f6484ffb7e5e25c53810095e76d8e9b7901187131b11f75006197b1a37a70ff874dcd252f61007ceff8082a5d01623458a0d75503592cff5d525101623458a0d74d007ceff8082a44ff874dcd252f41006197b1a37a3101187131b11f2d0095e76d8e9b28ffb7e5e25c532100e3aedf8f641cffcbb04414df113 else
                0x1000b7bcf674e9300c1936c1be88b00d2ca8cd429870059bf5f8a488300b05d9093a17affe74dbba52c66ffa5670faf2c62ff92477557295f0113ca5d849357005506464e0346ffc9c305672d330067d40c91a022c) else
              (if s < 43 then
                0x100088f28bbf591007bdad2fdc484feeb8078e72d8100ca372979bc7900d88fa5ab6a74ffe1b763099f70ff324786d72c6100fabd08848b5d01c80b29ea765501623458a0d75102137f6528184d00cc15db933044fec4b828f4994100a43fe9c0493100e6e821dd182d022cc78c03ae28ff5df7b96c082100f4e60047a51cffd72c137c2d113 else
                (if s < 44 then
                  0x1003cdee4a71696ff669742c24d8afef420023d7286ffc0856bb29882fff63e3804ad77008a334f2f7267013989745b636300bbbc63df025f0080aef83a96570113ca5d84935300318914af904701180b9db5792f0059ee28f04b22d else
                  0x1004b3760d8c49d000e587c31ae990019d44b98fc94ff8d88bf7b258d00790b2d49e18900326a80a7787d0130051d668768ff9270a21d6d65004b743b3da259006d9d5b2bd034a))) else
            (if s < 47 then
              (if s < 46 then
                0x1009f991593bd7eff8d88bf7b257300790b2d49e16f005506464e034f00318914af904b0080aef83a963aff8d88bf7b252b00790b2d49e12700797bacedc51effb1fe261ae71aff6a7c0d809616b else
                0xffb87de765af90ff909976268e8500e3aedf8f647900f4e60047a575007bdad2fdc47100fabd08848b55007ceff8082a5100cc15db93304d00af56252bf13100790b2d49e12cffb87de765af1cb) else
              (if s < 48 then
                0xff669742c24d97004b66e3589a93019d314587f78b00fb3909e43b8700db8259207d8300d2ca8cd4297aff669742c24d770080aef83a965f00bbbc63df0256ff924775572953008763a97b8f32ffc6a02fba9c22c else
                (if s < 49 then
                  0x100c77d86d2de9101ae98b500ec80ff5df7b96c0878feeb8078e72d74ffb7e5e25c5370ff324786d72c54ff874dcd252f50fec4b828f4994d0080aef83a9640ffcbb04414df30ff59390390042cff5e20e6324c2900c77d86d2de20d else
                  0x1002e14c9952b970003e4cabe49930187d11bc36b8b015d8d84744b87009e3dbe1cd08300c1936c1be87affc0856bb29877013989745b6356ffa5670faf2c5300bdaea15d9f32ff9270a21d6d2f000e224854ed22c)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x10059c4fc2a079cff924775572998ff92477557299500e71b2e2e0e8d0059ee28f04b7d0080aef83a9664ff9270a21d6d58ff9270a21d6d348 else
                0xff669742c24d97004b66e3589a9300e0461630cb8b001669694dee8700ddcde6b83e830059bf5f8a487afef420023d7277008a334f2f7256ffe74dbba52c530080aef83a9647000e587c31ae32ff8d88bf7b252f00d59fcf27cb22d) else
              (if s < 53 then
                0x1007bdad2fdc49d007bdad2fdc499003458ba637394ffd81b8ec0df890067d40c91a07d0130051d66875900af56252bf1347 else
                (if s < 54 then
                  0x1001f9da75b308f0080aef83a966a2 else
                  0x10130131aafc46d006d9d5b2bd048ff9270a21d6d3d00af56252bf1390113ca5d84932500318914af9019005506464e0314ffe0747b53980d001c7ac4869b090120d730008f04a))) else
            (if s < 57 then
              (if s < 56 then
                0x100131f9a58037f006d9d5b2bd07300790b2d49e15affc9c305672d4f008763a97b8f4300bdaea15d9f3f000e587c31ae3b0032eb23a9122aff24b81774961effe74dbba52c1aff92477557291701045c6b79f40ac else
                0x1012d7adade8e9100790b2d49e184ffcbb04414df8101187131b11f7900a43fe9c04975007e48aa06d670ffb7e5e25c5361007bdad2fdc45cffe1b763099f55006197b1a37a5100a43fe9c0494d00af56252bf144ffcbb04414df40ff6b8b2e5ba231008c9a2618cb2d01623458a0d728ff874dcd252f21004b66e3589a1d00820ad5a9ba113) else
              (if s < 58 then
                0x100af56252bf17f0080aef83a9673006d9d5b2bd06eff8d88bf7b255b01180b9db5794aff9270a21d6d3eff8d88bf7b253b012c5375192327008a334f2f721f00bbbc63df021b013989745b6316ffc3f9b6ccfd0ec else
                (if s < 59 then
                  0xffd9d28c69cc910130051d668784ff5e20e6324c8100ca372979bc7900f60dbd5c2e7500a43fe9c04970feeb8078e72d6100f4e60047a55d00d88fa5ab6a5501187131b11f5100e6e821dd184d00790b2d49e144ff593903900441008c9a2618cb3102137f6528182d029da55c728228fec4b828f4992100fabd08848b1cff7dae6a2fc6113 else
                  0x10080aef83a969700d2f9563a2c9300bdaea15d9f8b008763a97b8f87000e587c31ae8300326a80a7787afef420023d7266ffc0856bb29862ff669742c24d5efff63e3804ad56ff8d88bf7b25470032eb23a9123300af56252bf122d))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffcf2f58769190ff593903900481014ae621b4527900ca372979bc7501187131b11f70ff5df7b96c086100e3aedf8f645d00ca372979bc550095e76d8e9b51022cc78c03ae4cff5e20e6324c4101623458a0d731029da55c72822d0580723def3228ff324786d72c21007ceff8082a1cff41a820fcc3111 else
                0xfff55ccc0cc5970080aef83a968aff8d88bf7b2586ff9270a21d6d8300326a80a778770059bf5f8a486700c1936c1be86300d2ca8cd4295f00b05d9093a15300790b2d49e147012c537519232eff9270a21d6d22c) else
              (if s < 63 then
                0x10036626693f09cffc056a24c959900934ff886c194ff8d88bf7b258d00790b2d49e1890038fe6d6c7e7d0067d40c91a0690059ee28f04b6500326a80a778590113ca5d849334a else
                (if s < 64 then
                  0x100af56252bf17300131f9a58036f009f991593bd5b0067d40c91a04f0059ee28f04b4affc6a02fba9c43000e224854ed3f00d59fcf27cb3b00af56252bf12aff9270a21d6d26a else
                  0x100c77d86d2de910080aef83a9680ff593903900478ff5e20e6324c74ffcbb04414df7101ae98b500ec60feeb8078e72d54ffb7e5e25c5350ff5df7b96c084d00c77d86d2de40ff874dcd252f30fec4b828f4992cff324786d72c28d))) else
            (if s < 67 then
              (if s < 66 then
                0x1007bdad2fdc4970012f66d91bf92ff9270a21d6d7b000e587c31ae7700ddcde6b83e67009e3dbe1cd06300db8259207d5effc0856bb298570059bf5f8a485300797bacedc546ff24b817749633008a334f2f722ec else
                0xffb87de765af910130051d66877500790b2d49e170ff909976268e5d007bdad2fdc45500e3aedf8f645100f4e60047a54cffb87de765af45004b66e3589a3100fabd08848b2d007ceff8082a28b) else
              (if s < 68 then
                0x1003458ba6373970059c4fc2a07930080aef83a9686ff8d88bf7b257b008763a97b8f77001669694dee67015d8d84744b6300fb3909e43b5efef420023d725700d2ca8cd42952ffb1fe261ae746ffe74dbba52c3300bbbc63df022ed else
                (if s < 69 then
                  0x10003e4cabe499d00cc15db933099004b66e3589a9500790b2d49e17cffd81b8ec0df6900790b2d49e15900318914af90347 else
                  0x1007bdad2fdc496ff9247755729930080aef83a967b00bdaea15d9f7700e0461630cb670187d11bc36b63019d314587f75eff669742c24d5700c1936c1be852ff6a7c0d809646ff924775572933013989745b632ec)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff669742c24d9cff669742c24d99002e14c9952b950080aef83a968cff8d88bf7b257d00e71b2e2e0e64ff8d88bf7b2559005506464e03348 else
                0x10080aef83a969f001f9da75b306a2) else
              (if s < 73 then
                0x1011f9483cc4a90ffb87de765af8500c77d86d2de80ffcf2f58769178ffd9d28c69cc75012d7adade8e7100c77d86d2de60ffb87de765af5d00088f28bbf554ffcbb04414df50ffd72c137c2d4d00820ad5a9ba30ff7dae6a2fc62cff41a820fcc328e else
                (if s < 74 then
                  0x1009f991593bd96ff92477557298b0059c4fc2a07870012f66d91bf8300d2f9563a2c77004b66e3589a670003e4cabe4963004b66e3589a5f000b7bcf674e52ffc3f9b6ccfd2ea else
                  0x1015d8d84744b9d00db8259207d990139dfaa0ad695002e14c9952b8d004b66e3589a8900934ff886c17d003458ba637368ff9247755729650019d44b98fc58ffe0747b539834a))) else
            (if s < 78 then
              (if s < 76 then
                0x1009f991593bd93007bdad2fdc48b003458ba637387007bdad2fdc482fff55ccc0cc57b0080aef83a9676ff669742c24d67002e14c9952b62ff669742c24d5f003cdee4a7165701045c6b79f432b else
                (if s < 77 then
                  0x100e0461630cb9d011d71a7cbea9900db8259207d94ff669742c24d8d00cc15db933088ffc056a24c957d007bdad2fdc468ff924775572965000e587c31ae59001c7ac4869b34a else
                  0x1001f9da75b309f0080aef83a969a2)) else
              (if s < 79 then
                0x100c2b82bf0dc9d00e0461630cb99015d8d84744b94ff669742c24d8d0003e4cabe49890036626693f07d007bdad2fdc4690059c4fc2a0765004b3760d8c4590120d730008f34a else
                (if s < 80 then
                  0x1001f9da75b309b0080aef83a968e2 else
                  0x100a04c9f95c6a01)))))))

theorem tail13_valid : tail13.valid = true := by decide +kernel

def tail14 : Block where
  ops := [
    ⟨-959262675536,[(false,2,1),(false,3,0),(true,3,2)],28,true,true,true,(3,1)⟩,
    ⟨587033353175,[(false,3,0),(true,3,2),(false,2,1)],29,true,true,true,(3,1)⟩,
    ⟨1160600247970,[(false,2,1),(false,3,2),(true,3,0)],36,false,true,true,(3,1)⟩,
    ⟨-1296211628195,[(false,3,2),(true,3,0),(false,2,1)],37,false,true,true,(3,1)⟩,
    ⟨601684443488,[(true,2,1),(false,3,0),(true,3,2)],48,true,true,true,(3,1)⟩,
    ⟨-784070499759,[(false,3,0),(true,3,2),(true,2,1)],49,true,true,true,(3,1)⟩,
    ⟨275841779563,[(true,2,1),(false,3,2),(true,3,0)],56,false,true,true,(3,1)⟩,
    ⟨5487262550,[(false,3,2),(true,3,0),(true,2,1)],57,false,true,true,(3,1)⟩,
    ⟨882722575145,[(false,0,3),(false,2,3),(true,2,1)],72,false,false,false,(2,1)⟩,
    ⟨-780662598944,[(false,2,3),(true,2,1),(false,0,3)],73,false,false,false,(2,1)⟩,
    ⟨438918550203,[(true,0,3),(false,2,1),(true,2,3)],80,false,true,false,(2,1)⟩,
    ⟨-746439901582,[(false,2,1),(true,2,3),(true,0,3)],81,false,true,false,(2,1)⟩,
    ⟨100118484116,[(true,1,2),(true,3,0)],100,true,true,false,(1,1)⟩,
    ⟨411617871394,[(true,1,2),(false,3,0)],101,true,true,false,(1,1)⟩,
    ⟨423788842499,[(true,3,0),(false,2,1)],106,false,true,true,(3,1)⟩,
    ⟨494708211523,[(false,1,2),(false,3,0)],118,true,true,false,(1,1)⟩,
    ⟨118205847986,[(false,2,3),(true,2,1),(false,1,2)],65,false,false,true,(2,1)⟩,
    ⟨-797422292128,[(false,2,1),(true,2,3),(false,3,2)],65,false,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x100e65dd07e86001 else
                0x100e65dd07e86361) else
              (if s < 3 then
                0x100edde04033f6cff86d912c06b48ffdae2a11a493d00a5c47faa0538feb03e69acad2500573192bce518fed233c42f5d1501404d5e35d00d010e392a5ea2090086316e380404a else
                (if s < 4 then
                  0x100e65dd07e86121 else
                  0x1002ee0a78c526d0007054dac3649010e392a5ea238ffee2ddac0d92500cd865d93291900cd865d93290d010e392a5ea2047))) else
            (if s < 7 then
              (if s < 6 then
                0x10058cbc6e4327f0066319592bb6efe1ba585d1ae5aff245462bc9a4efecff0af0d7b4aff4971c1a25142fed233c42f5d3b00a66b091a262700e91bcb78eb1f014e729de60d1b00a5c47faa051700403973876b0ec else
                0xfef97e6fb3816cfef3149aa27048ff65c2802c923d00a0a754e47f39009e87a12b1d2500f2f58a4bff18ffd21fabbe281501263e680bba0d00cd865d93290901404d5e35d004a) else
              (if s < 8 then
                0xfe9c719911527f00cc50a388cb72ff61db8b8d126f00c2670adbd25affe03da0b3644efe6aaa502ffa4b00d76fec324d430129456f34463f009fa60951513b008c173001602aff61db8b8d1226ff4a3ce212e01f001b859e19b21aff5234b6fe721700370b3c33640f00403973876b0b0 else
                (if s < 9 then
                  0xfd1e194fc45290ff83416ee5f384fea59a80e8db81011d187001e77900cd865d932974ff3b2dff9bd170ff266694287f60ff19a62aee535d008c173001605500312d2f9fd450ffac8783061b4d00701f922be945001cccaf15084100c0b6ee888131010e392a5ea22d003025e9f42d2900014710fb5621008ba530459b1d00e8ab52e20e113 else
                  0x100e65dd07e86061)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff5ae1ae4b346d016f0bba9a5d3cfed233c42f5d38ff4971c1a25124ff4971c1a25118ffd21fabbe280cfed233c42f5d047 else
                0x10240c79eb99972ff5234b6fe726f010dbfd11a945b009498e3daff4f021bf8fb7936430233fe9cd7bc3f010e392a5ea23afe590cd6efc82afed233c42f5d1aff5234b6fe720f00a5c47faa050ab) else
              (if s < 13 then
                0x100321323b55d6d008c1730016048ff65c2802c923d00403973876b390095359e2ff52501a60a7d0aca18ff4971c1a2511500f2f58a4bff0d00cd865d93290900573192bce504a else
                (if s < 14 then
                  0xfea51e905e147f00fb314b151d73001b859e19b26f0020168d640f5b013cac159e0b4efe1ba585d1ae4b01a42b2954e74302377e9992e83f0016f81f357a3affacbead2f102affd2eacc2eb71efed233c42f5d17001b859e19b20f014e729de60d0ae else
                  0xff83416ee5f391029a011bcff884fe9ced899c1981028822bb5160790133b7f325e4750033c4ce4a8270fe1db7b73d9361006ed88130935d019a505a60025500ce4a5e671b51010e392a5ea24d00af11f4b7fe44feef0073446540ffd79b230f96310066319592bb2d002e9f0da92828ff537bc7f9c82100f3f69ec52e1d008ba530459b113))) else
            (if s < 17 then
              (if s < 16 then
                0xfec76b4bfe247300e90bfbacdb5aff5009664deb4f00e90bfbacdb4300606de15d143effd609253b6d2aff4a3ce212e026ffd2eacc2eb71aff4a3ce212e00f00e91bcb78eb0aa else
                0xfea59a80e8db90fe9ced899c1984ff4ab8d29da778ff4655ed73607501f7b9a4b63460fe393d5557455cfe88421fb59150ff67099127e8450088adea1bd7410088adea1bd730ff4655ed73602cfed37ad52ab328ff537bc7f9c81d00014710fb5610e) else
              (if s < 18 then
                0x10058cbc6e43296fe9c7199115292fea51e905e1486ff4a3ce212e07aff076931514f77010e392a5ea2670077fa29778c630169f83bffbf5f00084694a73853005bbf11a11d46ff5234b6fe7232ffc413cb20932ec else
                (if s < 19 then
                  0xff397c5506ac6d008c1730016048ff34c657bbc93cff789ecd498339006abe8fd3a6250095359e2ff518ff4971c1a25115009e87a12b1d0cffee2ddac0d908feb03e69acad04a else
                  0xff4a3ce212e07f013282391b8672ff61db8b8d126f0095359e2ff55b012217eea1e44eff4971c1a2514b02204f87cd0342fff6746f68113eff379f9c632a3b008c173001602aff4a3ce212e01eff61db8b8d120f00a66b091a260ad))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1011d187001e791028822bb516084ff4ab8d29da78106f7d39845fa7900fc67051f7b74fefb301a48a670ff4b83f30e3661002e9f0da9285d0012f042c1cb55002fe61ea47e5102a89ad23df644feb5575386da40fe30a7f9ff5e31002e9f0da92828fed37ad52ab321002e9f0da9281d003025e9f42d111 else
                0xff076931514f7eff4971c1a2515aff18759931884eff386559c2184aff4971c1a25143008c1730016026ffd609253b6d1effacbead2f101afe590cd6efc817008c173001600ea) else
              (if s < 23 then
                0x100cd865d9329910133b7f325e484ff4655ed73608100fc67051f7b79008c173001605cff27accad9e654ff594630352b50ff20a77d2db04d019a505a600244ff20a77d2db030ff4655ed7360210066319592bb1d010e392a5ea210d else
                (if s < 24 then
                  0x100cc50a388cb930240c79eb9998b00fb314b151d86fec76b4bfe2483013282391b867afed233c42f5d670063ee8070d956fe988aa471d252fed233c42f5d470066319592bb32ffc413cb209322b else
                  0xff3b2dff9bd1910033c4ce4a8284fefb301a48a678ffcf03d78f3760ff39ac6abd6e5cfe66fd6aa1105500014710fb56510061b4f2586a44fec5b479f85430ff20a77d2db02cfe30a7f9ff5e290088adea1bd720ffd79b230f961d00c0b6ee888110e))) else
            (if s < 27 then
              (if s < 26 then
                0x10066319592bb96ff61db8b8d1292ff5234b6fe728b001b859e19b286ff61db8b8d127b008fb337c80d66fecd2f0033cb62fef6fb8f41f05eff21388e8da956ffd65412144053005f01fc301746fe8cabdae6c0330066319592bb2eff5234b6fe7222e else
                0x100edde04033f9d002ee0a78c5298fef97e6fb38194ff5ae1ae4b348d00321323b55d88ff397c5506ac7d007dbdddad3368fe988aa471d264ffac8783061b58fec2d005252034a) else
              (if s < 28 then
                0x100e65dd07e86021 else
                (if s < 29 then
                  0x1007dbdddad336d0066319592bb48ff5234b6fe723d01abb5619a8c38ff789ecd49832500403973876b18fed233c42f5d1500a0a754e47f0d010e392a5ea20900a5c47faa0504a else
                  0x1010e392a5ea27efed233c42f5d73008fb337c80d6f002ee0a78c524aff5ae1ae4b343eff379f9c632a270016f81f357a1b010e392a5ea217009fa60951510efed233c42f5d0aa)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfe988aa471d26cff4655ed736048ff5234b6fe7238ff34c657bbc924ff65c2802c9219016f0bba9a5d14ff65c2802c920cffdae2a11a49048 else
                0x10077fa29778c7efecd2f0033cb6efea51e905e145afe9c719911524f003433f1769f4aff4a3ce212e042ff5ae1ae4b343afff6746f68112700606de15d141f02377e9992e81b0233fe9cd7bc170129456f34460ec) else
              (if s < 33 then
                0xff266694287f90fe1db7b73d938501f7b9a4b63480ff4b83f30e3678ffcf03d78f3770fe9ced899c195cfea59a80e8db50ff4655ed73604cff4ab8d29da744feb5575386da290088adea1bd720feef007344651d001cccaf150810d else
                (if s < 34 then
                  0x10169f83bffbf7efef6fb8f41f06f001b859e19b24f00fb314b151d4aff4a3ce212e03eff4971c1a2512b02204f87cd032700e90bfbacdb1f01a42b2954e71b021bf8fb79361700d76fec324d0eff4971c1a2510ac else
                  0xff19a62aee5391006ed881309384fe393d55574581002e9f0da92879008c1730016074ff39ac6abd6e70fe9ced899c1961029a011bcff85d00cd865d93295501389e0e1b99510133b7f325e44d00ee4bba356c44ff4ab8d29da7410061b4f2586a31019a505a60022d02a89ad23df628ff67099127e82100af11f4b7fe1d00701f922be9113))) else
            (if s < 37 then
              (if s < 36 then
                0xfe1ba585d1ae9700c2670adbd293010dbfd11a948b0020168d640f8700e90bfbacdb830095359e2ff57aff4971c1a25176fea51e905e146300cc50a388cb57001b859e19b253005f01fc301732fed233c42f5d2f005bbf11a11d22d else
                0xffac8783061b6cff4655ed73603d0066319592bb39008c1730016025008c1730016018fef3149aa2700d0007054dac3608ff86d912c06b048) else
              (if s < 38 then
                0x10063ee8070d972ff21388e8da96f00cc50a388cb5b013282391b864f00fb314b151d43003433f1769f3f002ee0a78c523aff386559c2182aff4971c1a25126fe1ba585d1ae1afe6aaa502ffa0efecff0af0d7b0ac else
                (if s < 39 then
                  0x1008c1730016091019a505a6002850012f042c1cb78ff27accad9e674fe66fd6aa1107100cd865d93295d00fc67051f7b510133b7f325e444ff4655ed736040ff20a77d2db02d010e392a5ea21cffac8783061b10c else
                  0x100084694a7387efe988aa471d272ffd6541214406f001b859e19b25afec3b7171a244f013282391b864b001b859e19b242fe9c719911523eff18759931882b012217eea1e426ff5009664deb1f013cac159e0b1b009498e3daff16ffe03da0b3640eff245462bc9a0af)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x100312d2f9fd49100ce4a5e671b84fe88421fb59181002fe61ea47e78ff594630352b7500014710fb5670fea59a80e8db6101389e0e1b995d00fc67051f7b55003fa2e354785100fc67051f7b4d01389e0e1b9944fea59a80e8db4100014710fb5630ff594630352b2d002fe61ea47e28fe88421fb5912100ce4a5e671b1d00312d2f9fd4113 else
                0xff245462bc9a96ffe03da0b36493009498e3daff8b013cac159e0b86ff5009664deb83012217eea1e47aff187599318876fe9c7199115263001b859e19b25f013282391b8656fec3b7171a2453001b859e19b246ffd65412144032fe988aa471d22f00084694a73822f) else
              (if s < 43 then
                0xffac8783061b91010e392a5ea284ff20a77d2db074ff4655ed7360610133b7f325e45d00fc67051f7b5100cd865d932944fe66fd6aa11030ff27accad9e62d0012f042c1cb29019a505a60021d008c1730016010c else
                (if s < 44 then
                  0xfecff0af0d7b96fe6aaa502ffa92fe1ba585d1ae86ff4971c1a2517aff386559c21877002ee0a78c5267003433f1769f6300fb314b151d5f013282391b865300cc50a388cb46ff21388e8da9330063ee8070d92ec else
                  0xff86d912c06b9d0007054dac3698fef3149aa27095008c1730016089008c173001607d0066319592bb68ff4655ed736064ffac8783061b348))) else
            (if s < 47 then
              (if s < 46 then
                0x1005bbf11a11d7efed233c42f5d73005f01fc30176f001b859e19b24f00cc50a388cb4afea51e905e143eff4971c1a2512b0095359e2ff52700e90bfbacdb1f0020168d640f1b010dbfd11a941700c2670adbd20efe1ba585d1ae0ad else
                0x100701f922be99100af11f4b7fe84ff67099127e88102a89ad23df679019a505a6002750061b4f2586a70ff4ab8d29da76100ee4bba356c5d0133b7f325e45501389e0e1b995100cd865d93294d029a011bcff844fe9ced899c1940ff39ac6abd6e31008c173001602d002e9f0da92828fe393d55574521006ed88130931cff19a62aee53113) else
              (if s < 48 then
                0xff4971c1a2519700d76fec324d93021bf8fb79368b01a42b2954e78700e90bfbacdb8302204f87cd037aff4971c1a25176ff4a3ce212e06300fb314b151d57001b859e19b252fef6fb8f41f0330169f83bffbf22c else
                (if s < 49 then
                  0x1001cccaf150890feef00734465850088adea1bd780feb5575386da78ff4ab8d29da75cff4655ed736054fea59a80e8db50fe9ced899c1944ffcf03d78f3730ff4b83f30e362901f7b9a4b63420fe1db7b73d931cff266694287f10d else
                  0x10129456f3446930233fe9cd7bc8b02377e9992e88700606de15d1482fff6746f68117aff5ae1ae4b3466ff4a3ce212e05f003433f1769f56fe9c7199115252fea51e905e1446fecd2f0033cb330077fa29778c22c)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffdae2a11a499cff65c2802c9295016f0bba9a5d8cff65c2802c9288ff34c657bbc97cff5234b6fe7268ff4655ed736058fe988aa471d2348 else
                0xfed233c42f5d97009fa609515193010e392a5ea28b0016f81f357a86ff379f9c632a7aff5ae1ae4b3463002ee0a78c5257008fb337c80d32fed233c42f5d2f010e392a5ea222a) else
              (if s < 53 then
                0x100a5c47faa059d010e392a5ea29900a0a754e47f94fed233c42f5d8d00403973876b88ff789ecd49837d01abb5619a8c68ff5234b6fe72650066319592bb59007dbdddad3334a else
                (if s < 54 then
                  0x100e65dd07e869e1 else
                  0xfec2d00525206cffac8783061b48fe988aa471d23d007dbdddad3338ff397c5506ac2500321323b55d18ff5ae1ae4b3414fef97e6fb3810d002ee0a78c520900edde04033f04a))) else
            (if s < 57 then
              (if s < 56 then
                0xff5234b6fe727f0066319592bb72fe8cabdae6c06f005f01fc30175affd6541214404eff21388e8da94afef6fb8f41f042fecd2f0033cb3f008fb337c80d3aff61db8b8d1227001b859e19b21aff5234b6fe7216ff61db8b8d120f0066319592bb0ae else
                0x100c0b6ee888190ffd79b230f96850088adea1bd780fe30a7f9ff5e78ff20a77d2db074fec5b479f854710061b4f2586a5d00014710fb5650fe66fd6aa1104cff39ac6abd6e44ffcf03d78f3740fefb301a48a6290033c4ce4a821cff3b2dff9bd110e) else
              (if s < 58 then
                0xffc413cb20937f0066319592bb6efed233c42f5d5afe988aa471d24f0063ee8070d94afed233c42f5d3b013282391b8626fec76b4bfe241f00fb314b151d1b0240c79eb9991700cc50a388cb0eb else
                (if s < 59 then
                  0x1010e392a5ea2910066319592bb84ff4655ed736080ff20a77d2db071019a505a60025cff20a77d2db054ff594630352b50ff27accad9e64d008c173001604500fc67051f7b28ff4655ed7360210133b7f325e41d00cd865d932910d else
                  0x1008c1730016092fe590cd6efc88affacbead2f1086ffd609253b6d83008c173001607aff4971c1a2515eff386559c21856ff187599318852ff4971c1a25146ff076931514f22a))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1003025e9f42d91002e9f0da92884fed37ad52ab381002e9f0da92878fe30a7f9ff5e70feb5575386da6102a89ad23df65d002fe61ea47e510012f042c1cb4d002e9f0da92844ff4b83f30e3640fefb301a48a63100fc67051f7b2d06f7d39845fa28ff4ab8d29da721028822bb51601d011d187001e7111 else
                0x100a66b091a2696ff61db8b8d1292ff4a3ce212e083008c1730016076ff379f9c632a66fff6746f68116302204f87cd035eff4971c1a25157012217eea1e4530095359e2ff546ff61db8b8d1233013282391b862eff4a3ce212e022d) else
              (if s < 63 then
                0xfeb03e69acad9cffee2ddac0d999009e87a12b1d94ff4971c1a2518d0095359e2ff589006abe8fd3a67cff789ecd498368ff34c657bbc965008c1730016058ff397c5506ac34a else
                (if s < 64 then
                  0xffc413cb209372ff5234b6fe726f005bbf11a11d5b00084694a7384f0169f83bffbf430077fa29778c3f010e392a5ea23aff076931514f2aff4a3ce212e026fea51e905e141afe9c719911520f0058cbc6e4320ac else
                  0x100014710fb5690ff537bc7f9c884fed37ad52ab378ff4655ed7360750088adea1bd7710088adea1bd760ff67099127e85cfe88421fb59150fe393d5557454501f7b9a4b63440ff4655ed73602cff4ab8d29da728fe9ced899c191cfea59a80e8db10e))) else
            (if s < 67 then
              (if s < 66 then
                0x100e91bcb78eb96ff4a3ce212e092ffd2eacc2eb786ff4a3ce212e07affd609253b6d7700606de15d146300e90bfbacdb5eff5009664deb5300e90bfbacdb46fec76b4bfe242ea else
                0x1008ba530459b9100f3f69ec52e84ff537bc7f9c881002e9f0da928790066319592bb74ffd79b230f9670feef007344656100af11f4b7fe5d010e392a5ea25500ce4a5e671b51019a505a60024d006ed881309344fe1db7b73d93410033c4ce4a82310133b7f325e42d028822bb516028fe9ced899c1921029a011bcff81cff83416ee5f3113) else
              (if s < 68 then
                0x1014e729de60d97001b859e19b292fed233c42f5d8affd2eacc2eb782ffacbead2f10770016f81f357a6702377e9992e86301a42b2954e75efe1ba585d1ae57013cac159e0b530020168d640f47001b859e19b23300fb314b151d2efea51e905e1422e else
                (if s < 69 then
                  0x100573192bce59d00cd865d93299900f2f58a4bff94ff4971c1a2518d01a60a7d0aca890095359e2ff57d00403973876b68ff65c2802c9265008c173001605900321323b55d34a else
                  0x100a5c47faa0596ff5234b6fe7292fed233c42f5d86fe590cd6efc877010e392a5ea2670233fe9cd7bc63021bf8fb79365f009498e3daff53010dbfd11a9446ff5234b6fe72330240c79eb9992eb)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfed233c42f5d9cffd21fabbe2894ff4971c1a25188ff4971c1a2517cfed233c42f5d69016f0bba9a5d64ff5ae1ae4b34347 else
                0x100e65dd07e869a1) else
              (if s < 73 then
                0x100e8ab52e20e91008ba530459b8500014710fb5681003025e9f42d79010e392a5ea27500c0b6ee888171001cccaf15086100701f922be95cffac8783061b5500312d2f9fd451008c173001604cff19a62aee5344ff266694287f40ff3b2dff9bd13100cd865d93292d011d187001e728fea59a80e8db20ff83416ee5f31cfd1e194fc452113 else
                (if s < 74 then
                  0x100403973876b9700370b3c336492ff5234b6fe728b001b859e19b286ff4a3ce212e082ff61db8b8d127b008c1730016077009fa6095151670129456f34466300d76fec324d5efe6aaa502ffa56ffe03da0b3645300c2670adbd246ff61db8b8d123300cc50a388cb2efe9c71991152230 else
                  0x101404d5e35d09d00cd865d93299901263e680bba94ffd21fabbe288d00f2f58a4bff89009e87a12b1d7d00a0a754e47f68ff65c2802c9264fef3149aa27058fef97e6fb38134a))) else
            (if s < 78 then
              (if s < 76 then
                0x100403973876b9300a5c47faa058b014e729de60d8700e91bcb78eb8300a66b091a267afed233c42f5d66ff4971c1a2515efecff0af0d7b56ff245462bc9a52fe1ba585d1ae470066319592bb330058cbc6e43222c else
                (if s < 77 then
                  0x1010e392a5ea29d00cd865d93299500cd865d932988ffee2ddac0d97d010e392a5ea2690007054dac3659002ee0a78c52347 else
                  0x100e65dd07e868e1)) else
              (if s < 79 then
                0x10086316e38049d010e392a5ea29901404d5e35d094fed233c42f5d8d00573192bce588feb03e69acad7d00a5c47faa0568ffdae2a11a4964ff86d912c06b5900edde04033f34a else
                (if s < 80 then
                  0x100e65dd07e866a1 else
                  0x100e65dd07e86a01)))))))

theorem tail14_valid : tail14.valid = true := by decide +kernel

end Nematic.Tile.Catalog
