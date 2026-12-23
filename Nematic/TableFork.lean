module

public import Nematic.ShortRow

/-!
# Four-site actions for fork
-/

@[expose] public section
noncomputable section
namespace Nematic.Tile.Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def fork0 : Block where
  ops := [
    ⟨277150778629,[(false,1,2),(false,2,3),(true,2,0)],18,false,false,true,(1,1)⟩,
    ⟨-316327060224,[(false,3,2),(false,2,1),(true,2,0)],18,false,true,true,(1,1)⟩,
    ⟨16734696896,[(false,2,1),(true,2,0),(false,3,2)],19,false,true,true,(1,1)⟩,
    ⟨128467092601,[(false,1,2),(false,2,0),(true,2,3)],22,true,true,false,(1,1)⟩,
    ⟨-5673532225,[(false,3,2),(false,2,0),(true,2,1)],22,true,true,true,(1,1)⟩,
    ⟨-146834812744,[(false,2,0),(true,2,3),(false,1,2)],23,true,true,false,(1,1)⟩,
    ⟨-139695198957,[(false,2,0),(true,2,1),(false,3,2)],23,true,true,true,(1,1)⟩,
    ⟨248063129403,[(true,1,2),(false,2,3),(true,2,0)],38,false,false,true,(1,1)⟩,
    ⟨-219071562251,[(true,3,2),(false,2,1),(true,2,0)],38,false,true,true,(1,1)⟩,
    ⟨-254312150948,[(false,2,3),(true,2,0),(true,1,2)],39,false,false,true,(1,1)⟩,
    ⟨142602142708,[(false,2,1),(true,2,0),(true,3,2)],39,false,true,true,(1,1)⟩,
    ⟨-106945680382,[(true,3,2),(false,2,0),(true,2,1)],42,true,true,true,(1,1)⟩,
    ⟨-200710359091,[(false,2,0),(true,2,3),(true,1,2)],43,true,true,false,(1,1)⟩,
    ⟨172225369123,[(false,2,0),(true,2,1),(true,3,2)],43,true,true,true,(1,1)⟩,
    ⟨-271586598369,[(false,0,2),(false,2,3),(true,2,1)],66,false,false,false,(1,1)⟩,
    ⟨151094554634,[(false,0,2),(false,2,1),(true,2,3)],66,false,true,false,(1,1)⟩,
    ⟨-285067831154,[(false,2,3),(true,2,1),(true,0,2)],87,false,false,false,(1,1)⟩,
    ⟨55532500129,[(false,2,1),(true,2,3),(true,0,2)],87,false,true,false,(1,1)⟩,
    ⟨340223512946,[(false,2,1),(true,2,3),(false,3,2)],65,false,true,true,(1,1)⟩,
    ⟨100519928036,[(false,3,1)],6,false,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x1002ecee8c1c8001 else
                0x1002ecee8c1c8021) else
              (if s < 3 then
                0x100337b77224f6d0067366adc9048ff87d81bcafa3d00446cf07ac538fff2d3b4837d24ff94bc6044e818fff6e0e9620514fed6d36362a20cffba3ee752c00900245ba9f15204a else
                (if s < 4 then
                  0x1002ecee8c1c8361 else
                  0x1002cac2a3aea6d00494d2e981748ffdf79846d133d0032b45ff78838fffe547379d624fffeadd4c4bf18ffb659701d0014ffde275931d20cffba3ee752c0049))) else
            (if s < 7 then
              (if s < 6 then
                0x1002b456e8a5e7effdb89de5d076f0011cc343cd25affbc02b03d264f009ef82ece834aff879e2b14cd42ff73fa12358e3f0025afd223cd3affe2b30cccd526ffeea36c7b191effc8af47be1c1b00446cf07ac516ff826a72a0ea0ed else
                0x100028299312e6d00bbb205599348ffa03db1cf323cff77c3f946a138fffc0c186aa024ffbf720226de18ff80e810ea2f14ff3dd70d27e20cffde275931d208fed6d36362a204a) else
              (if s < 8 then
                0xff6fd8deeaa47effe7f7c0786673007e05cf933a6effcdb22c16c05affa4b64ab4484f000b39970e984affbf720226de42ffc377a54d1b3f000b9bd379603affe0ce9208982b004f36e6d17226ffa03db1cf321eff9d1a2685a11aff8e8e35f59816ff826a72a0ea0af else
                (if s < 9 then
                  0xffee201bb70a90ffcbca9f5127850087372ef0e180ff1ce180554378ff691f208bb6750049e5fd6cd870ffe543d99eb36100295de1c4c55cffd745cb9a015500279b49986d51002137febfe24cfffe8b877f9744fff762590fc940ff5d8942f41530ff9776d74cca2cfff2beacafd628fff762590fc920fffe8b877f971cff785853304a113 else
                  0x1002ecee8c1c8121)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1000b161a12346cffca8ea0cd2f3d00408779450539002ecee8c1c814ff80e810ea2f0cffb659701d0008fff6e0e96205047 else
                0x1004302737e2d72ffe562e991ee6eff79d1156a1b5b000294a195884effde72deb1234affc75d1c82db42ffc51469694b3effba3ee752c03b007fa4758d722afff95e298bf0270011cc343cd21b002ecee8c1c816ff8e8e35f5980f00446cf07ac50ae) else
              (if s < 13 then
                0xff56d2b8e2486d002ecee8c1c848ffc0c42d621f3cff960e8b802938ffbf720226de0cfffeadd4c4bf08ff94bc6044e8047 else
                (if s < 14 then
                  0xffdf7e6053927effe9e307c21072ffc5339519c46effb50744e1bf5affed93c0df734f001f0dfbafbd4affb3b519a67e42ff1ad0b3257c3eff6b60b4febf3b002133c003f42b0028196e942326ffcdb22c16c01f0011cc343cd216ff9d1a2685a10effc8af47be1c0af else
                  0xffcbca9f512791001791ad87f380ffaa912fb91d790003b09b753a75001f891627fc71003b0d5d9e5f60ff67534677f65cffeaff01a1c254fff70ff0335c510019cdea638a4cff5ad85c088545007a49303c4040ffe19f6ec55c31000502c6b07b2cffb85e4563cf29001791ad87f320fffe8b877f97111))) else
            (if s < 17 then
              (if s < 16 then
                0x1002ecee8c1c87f005220149bde73002ac0e2f1406eff72a7e6fa4d5b006f187b9a254effbf4170b9bb4affde275931d242ffa0a876a09e3eff537396a2a13b007d58a58a072b000c0b8be64c26ffcdb22c16c01affa03db1cf320effeea36c7b190ae else
                0x10087372ef0e191001791ad87f385002ecee8c1c880ffbd1978523078fff5bc981c7174ff40f863738370ffd77c9f81d061003b0d5d9e5f5cffac77d5ab0854ffc1c12823c550ffac77d5ab084cfffa85e4595a44ff882f42e5bd40ffd9ec4ff29631003f6327ff712d004747817a3529001791ad87f31cfff762590fc9112) else
              (if s < 18 then
                0x1002b456e8a5e96ff6fd8deeaa492ffdf7e60539287002ecee8c1c882ffb536d849f67b00ba959b0f9176ffa0ff9dbb6166ff9efee8c44362ffa828cc2b2f5effe0ce920898570031e9f39e4752ff826a72a0ea470000fde680c233004af019a6a32ee else
                (if s < 19 then
                  0xfff236e5fa716cfffdb7a4f0ca3cfff47f4109a739002ecee8c1c824fffc0c186aa00cfffe547379d608fff2d3b4837d047 else
                  0xffb536d849f67effe2b30cccd573004f36e6d1726effe3f21d52294effd144baf7cd4b001fe194c8b3430051cb8866fa3f001fe194c8b33b002ecee8c1c827000c0b8be64c1f0028196e94231afff95e298bf017004f36e6d1720effe2b30cccd50ae))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xff1ce180554390ffaa912fb91d84ffbd1978523080ffdb27466e9479000ae0966a7574fffc93df200570ffeab225875960ffb85e4563cf5d00263686b46f54ffd4f31d0d3451000f32f900254cffcdb20e6e97450013406a046d410079899414f031000f32f900252cffefbe50b1ac29004747817a3520ffb85e4563cf1cfff2beacafd6113 else
                0x100ba959b0f917effe0ce9208986f002ecee8c1c85b005c24e586134f005e70b5897e4affde72deb12342ffbf4170b9bb3effde72deb1233b007d58a58a071f002133c003f41b007fa4758d7216ffe0ce9208980ec) else
              (if s < 23 then
                0xff691f208bb6910003b09b753a84fff5bc981c7181000ae0966a7578ff8aeab45c2b70ffccfe513df5610015e8732dca5d006a80ee9c0b55008db31d4803510071669d2c3a4cffeaff01a1c244ffac77d5ab0840ffee321141e931000f32f9002529003f6327ff7121000502c6b07b1cff9776d74cca111 else
                (if s < 24 then
                  0xffe7f7c0786693004302737e2d8affe9e307c21087005220149bde82ffe2b30cccd57b0068a0e7d92867004b475e842d6300282d124db85f007c59f1cdf756fffe4b9859f7530011cc343cd2470041172c348333004af019a6a322d else
                  0x10049e5fd6cd891001f891627fc84ff40f863738380fffc93df200578ff8aeab45c2b74fed7728cc9867100292336c40861007f4bf6ecbb5d003d68f8135b54ffbad7e3df2751001845afc2224d000290af29b544ff8d4667b3a0410094aded8ff830ffee321141e92d0079899414f028ffd9ec4ff29620ffe19f6ec55c1cff5d8942f415113))) else
            (if s < 27 then
              (if s < 26 then
                0xffdb89de5d0797007e05cf933a92ffe562e991ee8affc5339519c487002ac0e2f14083004f36e6d1727affe0ce92089877002e21beb89567008e53e319df62ffe1f7ed66135f0039f4dc16cb570007200d423352ffcdb22c16c047009e6dcda2e4330041172c34832f0000fde680c2230 else
                0x100337b77224f9d002cac2a3aea9900028299312e95000b161a12348cff56d2b8e24888fff236e5fa717cfffbb932d53169005034cd52346500904e1305f55900dc3c132d5a34a) else
              (if s < 28 then
                0x1002ecee8c1c8061 else
                (if s < 29 then
                  0xfffbb932d5316d001de93c447948ffddcff690b83cfff47f4109a724ff960e8b80291900408779450514ff77c3f946a10d0032b45ff7880900446cf07ac5049 else
                  0xffa0ff9dbb617f0068a0e7d92873002e21beb8956effc5339519c44f0025193739b44b004d7577f9a63effde72deb1232b001fe194c8b326ff537396a2a11eff6b60b4febf1affba3ee752c017000b9bd379600f0025afd223cd0ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1005034cd52346d007264d6c17c49002ecee8c1c83cffddcff690b838fffdb7a4f0ca24ffc0c42d621f18ffca8ea0cd2f14ffa03db1cf320cffdf79846d1308ff87d81bcafa04a else
                0xff9efee8c4437f004b475e842d73008e53e319df6effdf7e6053925aff9a99c1dbe44f00bd7ec8d9fd4aff9208e859ec43002ecee8c1c83f004d7577f9a63affbf4170b9bb2b0051cb8866fa26ffa0a876a09e1eff1ad0b3257c1affc51469694b16ffc377a54d1b0eff73fa12358e0b0) else
              (if s < 33 then
                0xffe543d99eb391003b0d5d9e5f84ffd77c9f81d080ffeab225875978ffccfe513df57500292336c40871001791ad87f35cffa685b14aff54ffc82f92646450ffd28ea82c674d0039c1b6f73b45002ecee8c1c840ff8d4667b3a030ffac77d5ab082d0013406a046d28ff882f42e5bd21007a49303c401cfff762590fc9112 else
                (if s < 34 then
                  0xffa828cc2b2f7f00282d124db872ffe1f7ed66136f000792f301364effe9e307c2104aff9208e859ec3effde72deb1232b001fe194c8b326ffde275931d21effb3b519a67e1affc75d1c82db16ffbf720226de0eff879e2b14cd0ad else
                  0x100295de1c4c590ff67534677f685003b0d5d9e5f80ffb85e4563cf790015e8732dca75007f4bf6ecbb71001791ad87f360ffe5c75f30c154ff765bcf0a44510003b09b753a4d0039c1b6f73b41000290af29b530ffeaff01a1c22cffcdb20e6e9728fffa85e4595a20ff5ad85c08851cfffe8b877f97111))) else
            (if s < 37 then
              (if s < 36 then
                0x10011cc343cd296ffcdb22c16c092ff79d1156a1b8affb50744e1bf86ff72a7e6fa4d83002ecee8c1c876ffdf7e60539262ffc4c9d0885c56ffbda0a2188e52ffcdb22c16c0330011cc343cd22eff826a72a0ea22c else
                0x100904e1305f56d007264d6c17c3d001de93c447939002ecee8c1c81900bbb20559930d00494d2e9817090067366adc90047) else
              (if s < 38 then
                0xffe0ce9208987f007c59f1cdf7730039f4dc16cb6effc4c9d0885c5affc3819ed56d4effe9e307c2104300bd7ec8d9fd3f0025193739b43b005e70b5897e2affd144baf7cd26ffbf4170b9bb1f001f0dfbafbd1affde72deb12317000b39970e980f009ef82ece830af else
                (if s < 39 then
                  0xffd745cb9a0190ffeaff01a1c284ffac77d5ab088100263686b46f79006a80ee9c0b75003d68f8135b70ffa685b14aff60ffe5c75f30c15cff95cb4ac6a0510003b09b753a44ffd28ea82c6741001845afc222310071669d2c3a2d000f32f9002528ffac77d5ab08210019cdea638a1d002137febfe2111 else
                  0x10031e9f39e477efffe4b9859f7730007200d42336effbda0a2188e5b00cd3cb664ac4effc3819ed56d4b000792f3013642ff9a99c1dbe43effc5339519c43b005c24e586132affe3f21d522927006f187b9a251effed93c0df731b000294a1958816ffa4b64ab4480effbc02b03d260b0)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x100279b49986d90fff70ff0335c84ffc1c12823c580ffd4f31d0d3479008db31d480374ffbad7e3df2770ffc82f92646460ff765bcf0a445cff95cb4ac6a054ff6df6a553d050ff95cb4ac6a04cff765bcf0a4444ffc82f92646440ffbad7e3df2731008db31d48032cffd4f31d0d3428ffc1c12823c520fff70ff0335c1d00279b49986d113 else
                0xffbc02b03d2696ffa4b64ab44893000294a195888affed93c0df7387006f187b9a2582ffe3f21d52297b005c24e5861376ffc5339519c466ff9a99c1dbe463000792f301365effc3819ed56d5700cd3cb664ac52ffbda0a2188e470007200d423332fffe4b9859f72f0031e9f39e47230) else
              (if s < 43 then
                0x1002137febfe2910019cdea638a84ffac77d5ab0881000f32f90025790071669d2c3a75001845afc22270ffd28ea82c67610003b09b753a5cff95cb4ac6a050ffe5c75f30c144ffa685b14aff41003d68f8135b31006a80ee9c0b2d00263686b46f28ffac77d5ab0820ffeaff01a1c21cffd745cb9a01111 else
                (if s < 44 then
                  0x1009ef82ece8397000b39970e9892ffde72deb1238b001f0dfbafbd86ffbf4170b9bb82ffd144baf7cd7b005e70b5897e770025193739b46700bd7ec8d9fd62ffe9e307c2105effc3819ed56d52ffc4c9d0885c470039f4dc16cb33007c59f1cdf72effe0ce92089822f else
                  0x10067366adc909d00494d2e98179900bbb205599395002ecee8c1c889001de93c447969007264d6c17c6500904e1305f5347))) else
            (if s < 47 then
              (if s < 46 then
                0xff826a72a0ea7f0011cc343cd272ffcdb22c16c06effbda0a2188e4effc4c9d0885c4affdf7e6053923f002ecee8c1c82aff72a7e6fa4d1effb50744e1bf1aff79d1156a1b16ffcdb22c16c00f0011cc343cd20ac else
                0xfffe8b877f9790ff5ad85c088584fffa85e4595a80ffcdb20e6e9778ffeaff01a1c275000290af29b5710039c1b6f73b610003b09b753a54ff765bcf0a4450ffe5c75f30c14d001791ad87f341007f4bf6ecbb310015e8732dca2cffb85e4563cf29003b0d5d9e5f20ff67534677f61d00295de1c4c5111) else
              (if s < 48 then
                0xff879e2b14cd96ffbf720226de92ffc75d1c82db8affb3b519a67e86ffde275931d283001fe194c8b37affde72deb12376ff9208e859ec62ffe9e307c21057000792f3013652ffe1f7ed66133300282d124db82effa828cc2b2f22d else
                (if s < 49 then
                  0xfff762590fc991007a49303c4084ff882f42e5bd810013406a046d78ffac77d5ab0874ff8d4667b3a071002ecee8c1c8610039c1b6f73b5cffd28ea82c6754ffc82f92646450ffa685b14aff4d001791ad87f34500292336c40830ffccfe513df52cffeab225875928ffd77c9f81d021003b0d5d9e5f1cffe543d99eb3112 else
                  0xff73fa12358e96ffc377a54d1b92ffc51469694b8aff1ad0b3257c86ffa0a876a09e830051cb8866fa7affbf4170b9bb77004d7577f9a667002ecee8c1c862ff9208e859ec5f00bd7ec8d9fd56ff9a99c1dbe452ffdf7e60539247008e53e319df33004b475e842d2eff9efee8c443230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff87d81bcafa9cffdf79846d1398ffa03db1cf3294ffca8ea0cd2f8cffc0c42d621f88fffdb7a4f0ca7cffddcff690b869002ecee8c1c865007264d6c17c59005034cd523434a else
                0x10025afd223cd97000b9bd3796092ffba3ee752c08aff6b60b4febf86ff537396a2a183001fe194c8b37affde72deb12377004d7577f9a6630025193739b456ffc5339519c453002e21beb895330068a0e7d9282effa0ff9dbb6122d) else
              (if s < 53 then
                0x100446cf07ac59d0032b45ff78898ff77c3f946a1950040877945058cff960e8b802988fff47f4109a77cffddcff690b865001de93c447958fffbb932d531349 else
                (if s < 54 then
                  0x1002ecee8c1c89a1 else
                  0x100dc3c132d5a6d00904e1305f549005034cd52343cfffbb932d53138fff236e5fa7124ff56d2b8e24819000b161a12341500028299312e0d002cac2a3aea0900337b77224f04a))) else
            (if s < 57 then
              (if s < 56 then
                0x10000fde680c27f0041172c348373009e6dcda2e46effcdb22c16c05b0007200d42334f0039f4dc16cb4affe1f7ed661343008e53e319df3f002e21beb8953affe0ce9208982b004f36e6d17227002ac0e2f1401effc5339519c41affe562e991ee17007e05cf933a0effdb89de5d070b0 else
                0xff5d8942f41590ffe19f6ec55c84ffd9ec4ff296810079899414f078ffee321141e9750094aded8ff870ff8d4667b3a061000290af29b55d001845afc22254ffbad7e3df2751003d68f8135b4d007f4bf6ecbb4500292336c40840fed7728cc98630ff8aeab45c2b2cfffc93df200528ff40f863738321001f891627fc1d0049e5fd6cd8113) else
              (if s < 58 then
                0x1004af019a6a37f0041172c34836f0011cc343cd25afffe4b9859f74f007c59f1cdf74b00282d124db843004b475e842d3f0068a0e7d9283affe2b30cccd527005220149bde1effe9e307c2101b004302737e2d16ffe7f7c078660ed else
                (if s < 59 then
                  0xff9776d74cca91000502c6b07b85003f6327ff7181000f32f9002578ffee321141e970ffac77d5ab0860ffeaff01a1c25d0071669d2c3a55008db31d480351006a80ee9c0b4d0015e8732dca44ffccfe513df540ff8aeab45c2b31000ae0966a7528fff5bc981c71210003b09b753a1cff691f208bb6111 else
                  0xffe0ce92089893007fa4758d728b002133c003f487007d58a58a0782ffde72deb12366ffbf4170b9bb62ffde72deb1235f005e70b5897e57005c24e5861353002ecee8c1c846ffe0ce9208983300ba959b0f9122c))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfff2beacafd690ffb85e4563cf85004747817a3580ffefbe50b1ac79000f32f90025750079899414f0710013406a046d60ffcdb20e6e975d000f32f9002554ffd4f31d0d345100263686b46f4cffb85e4563cf44ffeab225875940fffc93df200531000ae0966a752cffdb27466e9428ffbd1978523020ffaa912fb91d1cff1ce1805543113 else
                0xffe2b30cccd597004f36e6d17292fff95e298bf08b0028196e942387000c0b8be64c83002ecee8c1c87b001fe194c8b3670051cb8866fa63001fe194c8b35effd144baf7cd56ffe3f21d522953004f36e6d17232ffe2b30cccd52effb536d849f622e) else
              (if s < 63 then
                0xfff2d3b4837d9cfffe547379d698fffc0c186aa095002ecee8c1c87cfff47f4109a768fffdb7a4f0ca64fff236e5fa71347 else
                (if s < 64 then
                  0x1004af019a6a3730000fde680c26eff826a72a0ea5b0031e9f39e474effe0ce9208984affa828cc2b2f42ff9efee8c4433effa0ff9dbb613b00ba959b0f912affb536d849f627002ecee8c1c81effdf7e6053921aff6fd8deeaa40f002b456e8a5e0ae else
                  0xfff762590fc991001791ad87f385004747817a3579003f6327ff7174ffd9ec4ff29670ff882f42e5bd60fffa85e4595a5cffac77d5ab0854ffc1c12823c550ffac77d5ab084d003b0d5d9e5f44ffd77c9f81d040ff40f863738330fff5bc981c712cffbd1978523029002ecee8c1c821001791ad87f31d0087372ef0e1112))) else
            (if s < 67 then
              (if s < 66 then
                0xffeea36c7b1996ffa03db1cf3292ffcdb22c16c087000c0b8be64c7b007d58a58a0776ff537396a2a166ffa0a876a09e62ffde275931d25effbf4170b9bb57006f187b9a2552ff72a7e6fa4d47002ac0e2f14033005220149bde2f002ecee8c1c822e else
                0xfffe8b877f9791001791ad87f380ffb85e4563cf79000502c6b07b74ffe19f6ec55c71007a49303c4060ff5ad85c08855d0019cdea638a54fff70ff0335c50ffeaff01a1c24cff67534677f645003b0d5d9e5f41001f891627fc310003b09b753a2cffaa912fb91d29001791ad87f320ffcbca9f5127111) else
              (if s < 68 then
                0xffc8af47be1c96ff9d1a2685a1930011cc343cd28affcdb22c16c0830028196e94237b002133c003f476ff6b60b4febf66ff1ad0b3257c62ffb3b519a67e5f001f0dfbafbd56ffed93c0df7352ffb50744e1bf46ffc5339519c432ffe9e307c2102effdf7e60539222f else
                (if s < 69 then
                  0xff94bc6044e89cfffeadd4c4bf98ffbf720226de94ff960e8b802968ffc0c42d621f65002ecee8c1c858ff56d2b8e248347 else
                  0x100446cf07ac596ff8e8e35f59893002ecee8c1c88b0011cc343cd286fff95e298bf07b007fa4758d7276ffba3ee752c066ffc51469694b62ffc75d1c82db5effde72deb12357000294a1958852ff79d1156a1b46ffe562e991ee33004302737e2d2ee)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfff6e0e962059cffb659701d0098ff80e810ea2f95002ecee8c1c88d00408779450568ffca8ea0cd2f65000b161a1234347 else
                0x1002ecee8c1c88e1) else
              (if s < 73 then
                0xff785853304a90fffe8b877f9784fff762590fc980fff2beacafd678ff9776d74cca74ff5d8942f41570fff762590fc960fffe8b877f975d002137febfe25500279b49986d50ffd745cb9a014d00295de1c4c544ffe543d99eb3410049e5fd6cd830ff691f208bb62cff1ce1805543290087372ef0e120ffcbca9f51271cffee201bb70a113 else
                (if s < 74 then
                  0xff826a72a0ea96ff8e8e35f5988aff9d1a2685a186ffa03db1cf3283004f36e6d1727affe0ce92089877000b9bd3796066ffc377a54d1b62ffbf720226de5f000b39970e9856ffa4b64ab44852ffcdb22c16c047007e05cf933a32ffe7f7c078662eff6fd8deeaa422f else
                  0xfed6d36362a29cffde275931d298ff3dd70d27e294ff80e810ea2f8cffbf720226de88fffc0c186aa07cff77c3f946a168ffa03db1cf326500bbb20559935900028299312e34a))) else
            (if s < 78 then
              (if s < 76 then
                0xff826a72a0ea9300446cf07ac58affc8af47be1c86ffeea36c7b1982ffe2b30cccd57b0025afd223cd66ff73fa12358e62ff879e2b14cd5f009ef82ece8356ffbc02b03d26530011cc343cd246ffdb89de5d0733002b456e8a5e22d else
                (if s < 77 then
                  0xffba3ee752c09cffde275931d294ffb659701d008cfffeadd4c4bf88fffe547379d67d0032b45ff78868ffdf79846d136500494d2e981759002cac2a3aea349 else
                  0x1002ecee8c1c86a1)) else
              (if s < 79 then
                0x100245ba9f1529cffba3ee752c098fed6d36362a294fff6e0e962058cff94bc6044e888fff2d3b4837d7d00446cf07ac568ff87d81bcafa650067366adc905900337b77224f34a else
                (if s < 80 then
                  0x1002ecee8c1c89e1 else
                  0x1002ecee8c1c8a01)))))))

theorem fork0_valid : fork0.valid = true := by decide +kernel

def fork1 : Block where
  ops := [
    ⟨1294953205022,[(false,2,3),(false,1,0),(true,1,2)],28,true,true,false,(1,1)⟩,
    ⟨-1063960473456,[(false,1,0),(true,1,2),(false,2,3)],29,true,true,false,(1,1)⟩,
    ⟨-1413342088821,[(false,2,3),(false,1,2),(true,1,0)],36,false,false,true,(1,1)⟩,
    ⟨1440353379390,[(false,1,2),(true,1,0),(false,2,3)],37,false,false,true,(1,1)⟩,
    ⟨-477998289330,[(true,2,3),(false,1,0),(true,1,2)],48,true,true,false,(1,1)⟩,
    ⟨1539650189359,[(false,1,0),(true,1,2),(true,2,3)],49,true,true,false,(1,1)⟩,
    ⟨-273814005766,[(true,2,3),(false,1,2),(true,1,0)],56,false,false,true,(1,1)⟩,
    ⟨-684062287673,[(false,1,2),(true,1,0),(true,2,3)],57,false,false,true,(1,1)⟩,
    ⟨-910546716544,[(false,0,1),(false,2,1),(true,2,3)],72,false,true,false,(2,1)⟩,
    ⟨856659208317,[(false,2,1),(true,2,3),(false,0,1)],73,false,true,false,(2,1)⟩,
    ⟨-422149688177,[(true,0,1),(false,2,3),(true,2,1)],80,false,false,false,(2,1)⟩,
    ⟨581438807537,[(false,2,3),(true,2,1),(true,0,1)],81,false,false,false,(2,1)⟩,
    ⟨59916643466,[(true,3,2),(true,1,0)],100,true,true,true,(3,1)⟩,
    ⟨-475449620003,[(true,3,2),(false,1,0)],101,true,true,true,(3,1)⟩,
    ⟨-108665574733,[(true,1,0),(false,2,3)],106,false,false,true,(1,1)⟩,
    ⟨-425804655393,[(false,3,2),(false,1,0)],118,true,true,true,(3,1)⟩,
    ⟨-713340716254,[(false,3,2),(false,2,1),(true,2,3)],64,false,true,true,(2,1)⟩,
    ⟨247437592029,[(false,2,1),(true,2,3),(false,3,2)],65,false,true,true,(2,1)⟩,
    ⟨-645903659169,[(false,1,2),(false,1,3)],125,true,true,false,(1,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfe0cf269c87c001 else
                0xff39b82129be06fed33a489ebe022) else
              (if s < 3 then
                0xfe994e9de8b56d0052b8e708a948ff8fa777ae813cfeb6ee3f318b39026d4bcc2e942500cb3724c1ad19014f5bc0643e14ff6846cb051b0cffd3b00d6b2f08fead34559fb604a else
                (if s < 4 then
                  0xff699d244f5f36ff699d244f5f12ff39b82129be023 else
                  0xfefe8e1d27766cffc03f69d7fa49008760741df13cfe208b6380ea3900ad511530c724ff9db5eaf48f1900b8f8e4b39d14fff27c6ce7e60cff071e2eff2408ffd3b00d6b2f04a))) else
            (if s < 7 then
              (if s < 6 then
                0xff9ac080c13f6f0092797d30af4b014f5bc0643e430057a2c3f4ce3f00b8f8e4b39d3b01bffab6fdcd26feb6ee3f318b1effe46f78fea91afe208b6380ea16ff6f805e876c0ea else
                0xff815c70dbbd6cffabef5f6fc449008760741df13cffe46f78fea938ff0ae532a88024ff9db5eaf48f190057a2c3f4ce15001792cbfa660cfff27c6ce7e608ff6846cb051b04a) else
              (if s < 8 then
                0x10185ab2ce3e972fefd2326d05e6f005829f316cb4eff93860280ff4aff9db5eaf48f4300cb3724c1ad3eff9db5eaf48f3aff6070f6a75b2afefd2326d05e27008760741df11eff8fa777ae811b008760741df116ff6f805e876c0ad else
                (if s < 9 then
                  0x101d3778e157d79004dcc61319474fee5b008c33170ffb8e4a8ef9254ff60bab5d8c750ff86ba358a754d012d8139cd1e44ff084703909040fdff7a5fcf9e30fe9f096928432cff5c2746f66e28ff084703909021012d8139cd1e1cffa5489be51a10e else
                  0xfea35545791d36ff699d244f5f062)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1006ec15108bf6d01667a4d782f48fe41ff24ba4e3cff699d244f5f3901667a4d782f250057a2c3f4ce0d00b8f8e4b39d09014f5bc0643e048 else
                0xfda32cd8c20573008760741df16f021a92e525eb5affb775be52274f014f5bc0643e4afe894392f25c42fdc2a300566d3eff3d4d31ba8e3afeec3e99907a2b008760741df10efe208b6380ea0ab) else
              (if s < 13 then
                0x100181fe3368e6cfe543bcdb8cf48ff699d244f5f3d0067395af6dc38feea9ea9697024ff9db5eaf48f0cff9db5eaf48f0900cb3724c1ad048 else
                (if s < 14 then
                  0xff3563f7c4f17300500b59a1d26f00ed11ab58cd5afeeeaa69bad74f01795cc6a6ee4b00582da422c242fed1e3ef547a3f0209d37992713aff50f47ec6482b00c063e1f35126ff8fa777ae810effe46f78fea90ac else
                  0x1005bec39affb78fec9b51aad0f74fef79f7f6fb171012d8139cd1e5cfe47a3541fd954ff106ea8b72950fd7a74f7fc0c4d0194ba94c3fa44ff699d244f5f40ff90b514ee4e30ff2bff2fb8802cff59e9947b2229012d8139cd1e10d))) else
            (if s < 17 then
              (if s < 16 then
                0xfe1a673b5ec173014ed552466e6eff5ef5d338bc5aff9791c2d2664f011f17a21d4b4afff27c6ce7e642ff93153542d33effe6216711e33afff9dbd7ddd72b00c774de287d27008760741df10efeb6ee3f318b0ac else
                0x100b016763d0579011ac4e6babe75011ed7c745c470ff084703909060ff699d244f5f5cffe81b29f6b854fff17379b5a251014e95776ee74cfd4a46284ade40ff60bab5d8c7310061cc0207212d00c7350350f628ff084703909010d) else
              (if s < 18 then
                0x100c774de287d7afecf38c20dbc76fe4695b6e00c66ff3e4eb34f7c62ffd56d116bf95effcfbbe1b90d5700931cd78b7b52ff6f805e876c4700c774de287d32ff659b9dbe5d2ea else
                (if s < 19 then
                  0xfe79e0f2b2fe6cff73b2f3f559490009584fbeea3d00598069859e38ffc4cbead6f824feea9ea969701901667a4d782f14ff0ae532a8800d00ad511530c709026d4bcc2e9404a else
                  0x100c774de287d7efe46879cb16472fefd2326d05e6eff90b514ee4e5aff0b790518d34eff59e9947b224afeeeaa69bad742fff1122c58043eff5df554cc893b0019c95f7a372afeb3d328f6442700c774de287d1f00c063e1f3511afefd2326d05e0f01bffab6fdcd0af))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x101d3778e157d91005bec39affb8500b016763d0580fa43d0efcff278fdfe3040ac8e74fe32ca51d7e27100282f94014460fdbb744a6b9654ff7ca154b1db50ff75d03354364cff106ea8b729450021b797fc9540ff4a1e2be50931001be69ed9142cfecfb9c7cf582900c7350350f620ff59e9947b221cff5c2746f66e112 else
                0xfecf38c20dbc7eff92884d6eb46f00c063e1f3515aff93860280ff4f011b8dc7bc984b0012e2792ebf43011f17a21d4b3f02b5d60ddc6d3b0019c95f7a3726fff9dbd7ddd71eff50f47ec6481afeec3e99907a16ff6070f6a75b0ed) else
              (if s < 23 then
                0x1004dcc61319490fec9b51aad0f85011ac4e6babe80fdfe3040ac8e78fe459ecaebf2750120c39709707100c7350350f660feea9ea969705cff9c6572890854fedda42e660850ffdc2608b10e4cfd0b2a0cea5a45014e95776ee740ff3ce0be89d530ff3e809becce2d001be69ed914290061cc02072120ff2bff2fb8801cfe9f09692843113 else
                (if s < 24 then
                  0x10185ab2ce3e992fda32cd8c2058aff3563f7c4f186fe1a673b5ec182fe46879cb1647b01667a4d782f6700c774de287d62ff59e9947b225efee112a9fce956ff93860280ff53002a010642b046ff160e0af4b732ff659b9dbe5d22d else
                  0xfee5b008c33190fef79f7f6fb185011ed7c745c480fe32ca51d7e2790120c3970970750320f8fe045670ff9a5723dea460ff2bff2fb8805cff767d2c8fb254fedd5c0a8aa25100cd2a7d66414cfeb6ee3f318b44ffb7d70bafc540fed113ba465030ff3ce0be89d52cff4a1e2be50928ff60bab5d8c720ff90b514ee4e1cfdff7a5fcf9e113))) else
            (if s < 27 then
              (if s < 26 then
                0xff9ac080c13f96fefd2326d05e93008760741df18b00500b59a1d287014ed552466e82fefd2326d05e7aff92884d6eb476ffc03f69d7fa66ff25db07965762ff50f47ec6485f00399c6e05dd57004238ce530252ff90b514ee4e47007338dc0bba32ff160e0af4b72f00c774de287d230 else
                0xfe994e9de8b59cfefe8e1d277698ff815c70dbbd95006ec15108bf8d00181fe3368e88fe79e0f2b2fe7cff2bff2fb880690101114c2e5a64ff4faa78fa9458ff7cbaf4e16e34a) else
              (if s < 28 then
                0xfea35545791d12ff699d244f5f062 else
                (if s < 29 then
                  0xff2bff2fb8806cff2bff2fb8804900598069859e250067395af6dc18ff699d244f5f14ffe46f78fea90cfe208b6380ea08feb6ee3f318b048 else
                  0xfe4695b6e00c7f01667a4d782f72ffc03f69d7fa6f00f621c526b04efe772da909854b02b5d60ddc6d2aff5df554cc8926ffe6216711e31f0209d37992711aff3d4d31ba8e16ff9db5eaf48f0f00b8f8e4b39d0ac)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10101114c2e5a6d006aae707db9490009584fbeea24ff699d244f5f18fe41ff24ba4e15008760741df10d008760741df108ff8fa777ae81048 else
                0xff3e4eb34f7c7f00c774de287d72ff25db0796576f014ed552466e4efd46666b17414b011f17a21d4b2afff1122c580426ff93153542d31efed1e3ef547a1afdc2a300566d1700cb3724c1ad0f0057a2c3f4ce0ac) else
              (if s < 33 then
                0xff08470390908100282f9401447900c7350350f674ff9a5723dea47101778b54658255011ed7c745c4510053500892414cffb7d70bafc531014e95776ee72d0021b797fc9528fd4a46284ade20ff699d244f5f1cff084703909010d else
                (if s < 34 then
                  0xffd56d116bf97eff59e9947b2272ff50f47ec6486effe14a0899134eff3563f7c4f14b0012e2792ebf2afeeeaa69bad726fff27c6ce7e61f00582da422c21afe894392f25c16ff9db5eaf48f0f014f5bc0643e0ac else
                  0x1012d8139cd1e84ff699d244f5f80feea9ea9697074ff2bff2fb88070ff9db5eaf48f54ffb5d5ce2b1d50fec9b51aad0f4cfeb6ee3f318b30fd0b2a0cea5a2cff106ea8b729290194ba94c3fa1d012d8139cd1e10c))) else
            (if s < 37 then
              (if s < 36 then
                0x1021a92e525eb8b00ed11ab58cd86ff5ef5d338bc82ff90b514ee4e7b00c063e1f3517700be364ebb6c56ffc8aae583e152ff90b514ee4e33002a010642b02eff6f805e876c22a else
                0xff4faa78fa946cfe5c521e3d7849006aae707db93cff2bff2fb88038ff73b2f3f55924fe543bcdb8cf1901667a4d782f14ffabef5f6fc40cffc03f69d7fa090052b8e708a904a) else
              (if s < 38 then
                0xffcfbbe1b90d7efee112a9fce97300399c6e05dd6f00be364ebb6c5aff7cbdcbe2a04eff3563f7c4f142fd46666b17413efe772da909853b011b8dc7bc982aff59e9947b2227011f17a21d4b1f01795cc6a6ee1b014f5bc0643e16ff93860280ff0f0092797d30af0af else
                (if s < 39 then
                  0xffb8e4a8ef9290fe47a3541fd984ffe81b29f6b880fdbb744a6b9678ff9c6572890874ff767d2c8fb27101778b54658260ff9db5eaf48f5cfe459ecaebf254ff35a72b078450ffe94cacae7a4cfec9b51aad0f450053500892414100cd2a7d664130ffdc2608b10e2cff75d033543629014e95776ee720fd7a74f7fc0c1cff86ba358a75113 else
                  0x100931cd78b7b7eff93860280ff73004238ce53026effc8aae583e15afdfa464da0bc4eff7cbdcbe2a04affe14a08991343014ed552466e3f00f621c526b03aff93860280ff2aff0b790518d326ff9791c2d2661efeeeaa69bad71affb775be522717005829f316cb0ef)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xff60bab5d8c790ff106ea8b72984fff17379b5a280ff7ca154b1db78fedda42e660874fedd5c0a8aa271011ed7c745c460ffb5d5ce2b1d5cff35a72b078454fd197170891250ff35a72b07844cffb5d5ce2b1d45011ed7c745c440fedd5c0a8aa230fedda42e66082cff7ca154b1db28fff17379b5a220ff106ea8b7291cff60bab5d8c7113 else
                0x1005829f316cb92ffb775be52278afeeeaa69bad786ff9791c2d26682ff0b790518d37aff93860280ff7700f621c526b067014ed552466e62ffe14a0899135eff7cbdcbe2a056fdfa464da0bc52ffc8aae583e147004238ce530232ff93860280ff2f00931cd78b7b22f) else
              (if s < 43 then
                0xff86ba358a7590fd7a74f7fc0c85014e95776ee780ff75d033543678ffdc2608b10e7500cd2a7d66417100535008924160fec9b51aad0f5cffe94cacae7a54ff35a72b078450fe459ecaebf24cff9db5eaf48f4501778b54658240ff767d2c8fb230ff9c657289082cfdbb744a6b9628ffe81b29f6b820fe47a3541fd91cffb8e4a8ef92113 else
                (if s < 44 then
                  0x10092797d30af96ff93860280ff93014f5bc0643e8b01795cc6a6ee87011f17a21d4b82ff59e9947b227b011b8dc7bc9876fe772da9098566fd46666b174162ff3563f7c4f15eff7cbdcbe2a05300be364ebb6c4700399c6e05dd32fee112a9fce92effcfbbe1b90d22f else
                  0x10052b8e708a99cffc03f69d7fa98ffabef5f6fc49501667a4d782f8cfe543bcdb8cf88ff73b2f3f5597cff2bff2fb88069006aae707db964fe5c521e3d7858ff4faa78fa9434a))) else
            (if s < 47 then
              (if s < 46 then
                0xff6f805e876c7f002a010642b072ff90b514ee4e6effc8aae583e14f00be364ebb6c4b00c063e1f3512aff90b514ee4e26ff5ef5d338bc1f00ed11ab58cd1b021a92e525eb16a else
                0x1012d8139cd1e910194ba94c3fa84ff106ea8b72978fd0b2a0cea5a74feb6ee3f318b70fec9b51aad0f54ffb5d5ce2b1d50ff9db5eaf48f4cff2bff2fb88030feea9ea969702cff699d244f5f21012d8139cd1e1cc) else
              (if s < 48 then
                0x1014f5bc0643e96ff9db5eaf48f92fe894392f25c8b00582da422c286fff27c6ce7e682feeeaa69bad77b0012e2792ebf76ff3563f7c4f156ffe14a08991352ff50f47ec64832ff59e9947b222effd56d116bf922c else
                (if s < 49 then
                  0xff084703909090ff699d244f5f84fd4a46284ade810021b797fc9579014e95776ee774ffb7d70bafc57100535008924155011ed7c745c45101778b5465824cff9a5723dea43100c7350350f62d00282f94014428ff084703909020d else
                  0x10057a2c3f4ce9700cb3724c1ad92fdc2a300566d8afed1e3ef547a86ff93153542d382fff1122c58047b011f17a21d4b76fd46666b174157014ed552466e52ff25db0796573300c774de287d2eff3e4eb34f7c22c)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff8fa777ae819d008760741df199008760741df194fe41ff24ba4e8cff699d244f5f890009584fbeea7d006aae707db9590101114c2e5a348 else
                0x100b8f8e4b39d96ff9db5eaf48f92ff3d4d31ba8e8b0209d379927186ffe6216711e382ff5df554cc897b02b5d60ddc6d76fe772da909855700f621c526b052ffc03f69d7fa3301667a4d782f2efe4695b6e00c22c) else
              (if s < 53 then
                0xfeb6ee3f318b9cfe208b6380ea98ffe46f78fea994ff699d244f5f8d0067395af6dc8900598069859e7cff2bff2fb88058ff2bff2fb880348 else
                (if s < 54 then
                  0xff699d244f5f9afea35545791d8e2 else
                  0xff7cbaf4e16e6cff4faa78fa94490101114c2e5a3cff2bff2fb88038fe79e0f2b2fe2500181fe3368e19006ec15108bf14ff815c70dbbd0cfefe8e1d277608fe994e9de8b504a))) else
            (if s < 57 then
              (if s < 56 then
                0x100c774de287d7eff160e0af4b773007338dc0bba6eff90b514ee4e5b004238ce53024f00399c6e05dd4aff50f47ec64842ff25db0796573effc03f69d7fa3aff92884d6eb42afefd2326d05e27014ed552466e1f00500b59a1d21b008760741df116fefd2326d05e0eff9ac080c13f0b0 else
                0xfdff7a5fcf9e90ff90b514ee4e84ff60bab5d8c780ff4a1e2be50978ff3ce0be89d574fed113ba465070ffb7d70bafc560feb6ee3f318b5d00cd2a7d664154fedd5c0a8aa250ff767d2c8fb24cff2bff2fb88044ff9a5723dea4410320f8fe0456310120c39709702cfe32ca51d7e229011ed7c745c420fef79f7f6fb11cfee5b008c331113) else
              (if s < 58 then
                0xff659b9dbe5d7eff160e0af4b76f002a010642b05aff93860280ff4efee112a9fce94aff59e9947b224300c774de287d3f01667a4d782f3afe46879cb16426fe1a673b5ec11eff3563f7c4f11afda32cd8c205170185ab2ce3e90ed else
                (if s < 59 then
                  0xfe9f0969284390ff2bff2fb880850061cc02072181001be69ed91478ff3e809becce74ff3ce0be89d571014e95776ee760fd0b2a0cea5a5cffdc2608b10e54fedda42e660850ff9c657289084cfeea9ea969704500c7350350f6410120c397097030fe459ecaebf22cfdfe3040ac8e29011ac4e6babe20fec9b51aad0f1d004dcc613194113 else
                  0xff6070f6a75b92feec3e99907a8aff50f47ec64886fff9dbd7ddd7830019c95f7a377b02b5d60ddc6d67011f17a21d4b630012e2792ebf5f011b8dc7bc9856ff93860280ff5300c063e1f35146ff92884d6eb432fecf38c20dbc22d))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xff5c2746f66e90ff59e9947b228500c7350350f680fecfb9c7cf5879001be69ed91474ff4a1e2be509710021b797fc9560ff106ea8b7295cff75d033543654ff7ca154b1db50fdbb744a6b964d00282f94014440fe32ca51d7e230fdfe3040ac8e2cfa43d0efcff22900b016763d0521005bec39affb1d01d3778e157d112 else
                0x101bffab6fdcd96fefd2326d05e9300c063e1f3518700c774de287d82feb3d328f6447b0019c95f7a3776ff5df554cc8966fff1122c580462feeeaa69bad75eff59e9947b2256ff0b790518d352ff90b514ee4e46fefd2326d05e32fe46879cb1642f00c774de287d22f) else
              (if s < 63 then
                0x1026d4bcc2e949d00ad511530c798ff0ae532a8809501667a4d782f8cfeea9ea9697088ffc4cbead6f87d00598069859e690009584fbeea64ff73b2f3f55958fe79e0f2b2fe34a else
                (if s < 64 then
                  0xff659b9dbe5d7300c774de287d6eff6f805e876c5b00931cd78b7b4effcfbbe1b90d4affd56d116bf942ff3e4eb34f7c3efe4695b6e00c3afecf38c20dbc2b00c774de287d26a else
                  0xff08470390909100c7350350f6790061cc02072174ff60bab5d8c770fd4a46284ade61014e95776ee754fff17379b5a250ffe81b29f6b84cff699d244f5f44ff084703909041011ed7c745c431011ac4e6babe2d00b016763d0528d))) else
            (if s < 67 then
              (if s < 66 then
                0xfeb6ee3f318b97008760741df19300c774de287d7afff9dbd7ddd776ffe6216711e366ff93153542d362fff27c6ce7e65f011f17a21d4b56ff9791c2d26652ff5ef5d338bc47014ed552466e32fe1a673b5ec12ec else
                0x1012d8139cd1e90ff59e9947b2278ff2bff2fb88074ff90b514ee4e70ff699d244f5f610194ba94c3fa5cfd7a74f7fc0c54ff106ea8b72950fe47a3541fd94d012d8139cd1e44fef79f7f6fb130fec9b51aad0f2d005bec39affb28d) else
              (if s < 68 then
                0xffe46f78fea996ff8fa777ae819300c063e1f3517aff50f47ec648770209d379927166fed1e3ef547a6300582da422c25f01795cc6a6ee56feeeaa69bad75300ed11ab58cd4700500b59a1d232ff3563f7c4f12ec else
                (if s < 69 then
                  0x100cb3724c1ad9cff9db5eaf48f98ff9db5eaf48f94feea9ea969707d0067395af6dc68ff699d244f5f64fe543bcdb8cf5900181fe3368e348 else
                  0xfe208b6380ea97008760741df192feec3e99907a76ff3d4d31ba8e66fdc2a300566d62fe894392f25c5f014f5bc0643e56ffb775be522753021a92e525eb47008760741df132fda32cd8c2052eb)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1014f5bc0643e9d00b8f8e4b39d990057a2c3f4ce9501667a4d782f7cff699d244f5f68fe41ff24ba4e6501667a4d782f59006ec15108bf348 else
                0xff699d244f5f9afea35545791d6a2) else
              (if s < 73 then
                0xffa5489be51a91012d8139cd1e84ff084703909080ff5c2746f66e78fe9f0969284374fdff7a5fcf9e70ff084703909061012d8139cd1e5cff86ba358a7554ff60bab5d8c750ffb8e4a8ef924cfee5b008c33131004dcc6131942d01d3778e157d28e else
                (if s < 74 then
                  0xff6f805e876c97008760741df18aff8fa777ae8187008760741df182fefd2326d05e7aff6070f6a75b76ff9db5eaf48f6700cb3724c1ad62ff9db5eaf48f5eff93860280ff57005829f316cb52fefd2326d05e330185ab2ce3e92ed else
                  0xff6846cb051b9cfff27c6ce7e699001792cbfa66950057a2c3f4ce8cff9db5eaf48f88ff0ae532a8807cffe46f78fea969008760741df164ffabef5f6fc458ff815c70dbbd34a))) else
            (if s < 78 then
              (if s < 76 then
                0xff6f805e876c92fe208b6380ea8affe46f78fea986feb6ee3f318b8301bffab6fdcd7b00b8f8e4b39d670057a2c3f4ce63014f5bc0643e5f0092797d30af56ff9ac080c13f32a else
                (if s < 77 then
                  0xffd3b00d6b2f9cff071e2eff2498fff27c6ce7e69500b8f8e4b39d8cff9db5eaf48f8900ad511530c77cfe208b6380ea69008760741df164ffc03f69d7fa58fefe8e1d277634a else
                  0xff39b82129be9eff699d244f5f8eff699d244f5f6a3)) else
              (if s < 79 then
                0xfead34559fb69cffd3b00d6b2f98ff6846cb051b95014f5bc0643e8d00cb3724c1ad89026d4bcc2e947cfeb6ee3f318b68ff8fa777ae81650052b8e708a958fe994e9de8b534a else
                (if s < 80 then
                  0xfed33a489ebe9eff39b82129be9a2 else
                  0xfe0cf269c87ca01)))))))

theorem fork1_valid : fork1.valid = true := by decide +kernel

def fork2 : Block where
  ops := [
    ⟨-199988436970,[(false,3,2),(false,2,0),(true,2,1)],18,true,true,true,(1,1)⟩,
    ⟨-330100833997,[(false,2,0),(true,2,1),(false,3,2)],19,true,true,true,(1,1)⟩,
    ⟨7240830408,[(false,3,2),(false,2,1),(true,2,0)],22,false,true,true,(1,1)⟩,
    ⟨96762308842,[(false,2,1),(true,2,0),(false,3,2)],23,false,true,true,(1,1)⟩,
    ⟨-158197545686,[(true,3,2),(false,2,0),(true,2,1)],38,true,true,true,(1,1)⟩,
    ⟨17457855984,[(false,2,0),(true,2,1),(true,3,2)],39,true,true,true,(1,1)⟩,
    ⟨61783058479,[(true,3,2),(false,2,1),(true,2,0)],42,false,true,true,(1,1)⟩,
    ⟨169624946097,[(false,2,1),(true,2,0),(true,3,2)],43,false,true,true,(1,1)⟩,
    ⟨-109118908063,[(false,1,2),(false,2,0),(true,2,3)],66,true,true,false,(1,1)⟩,
    ⟨-108935954553,[(false,2,3),(true,2,0),(true,1,2)],87,true,false,false,(1,1)⟩,
    ⟨537062988048,[(false,2,0),(false,2,1),(true,2,0)],24,false,true,true,(1,1)⟩,
    ⟨786122607238,[(false,2,1),(true,2,0),(false,2,0)],25,false,true,true,(1,1)⟩,
    ⟨1054378645421,[(false,2,0),(true,2,1),(false,2,1)],25,true,true,true,(1,1)⟩,
    ⟨162539946441,[(false,3,2),(false,2,0),(true,2,3)],64,true,true,true,(1,1)⟩,
    ⟨525540619546,[(false,0,2),(false,0,3)],125,false,true,false,(1,0)⟩,
    ⟨504764399912,[(false,2,0),(false,2,1)],126,false,true,true,(1,1)⟩,
    ⟨-3332797901629,[(false,2,1)],2,false,true,true,(1,1)⟩,
    ⟨-1776383160611,[(true,2,1)],3,false,true,true,(1,1)⟩,
    ⟨228571269205,[(false,3,0)],6,true,true,true,(1,2)⟩,
    ⟨1091875584989,[(true,3,0)],7,true,true,true,(1,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfc3a414726b4001 else
                0x100e4cc7b05c43700efe2f6f642130075864d812806f9f00b87a986024) else
              (if s < 3 then
                0x102e2e94786666d0037ff255ecb48ffb3247501333d0212f93220a439030b363dbdb525012a9bfc105a1900b8b825584e150222865f93ed0d00cf3fa1013808fd8afc8023b004a else
                (if s < 4 then
                  0xfa6591d52aae13015f29247ade070075864d8128023 else
                  0xfff53af1adbe6d002b8f0103a1490097f0f006f73d0016877ba8ea3901ab34c653b22501b6d096ee0518fb1e49fa82fc15007a1214f8f60d00cf3fa10138049))) else
            (if s < 7 then
              (if s < 6 then
                0x1030716543f4772ffe6980199616f0025d822c1c94effe6980199614b0001af964dc84301fe214cc5823f0001af964dc83b00a034cc36e32b00bfccab3320270143165834981f01313e66cc071afabd9b925cf6170063ae5c18970f01fc71b677ba0ae else
                0xffdbdddaed456d002b8f0103a148ffb3247501333cfffd2a64e87138f952a0ae752a24fd8bbc40157d190135c398315e14ff181bee8a840d007a1214f8f6090222865f93ed04a) else
              (if s < 8 then
                0xffe6a2e93f877300b63c3da5da42ffb812abdf9d3effd16fc2a0163b00f291c05a382af6b4da27c740270122fefbcdfa1efdea7c654faa1b011e289fda0816fcc4cea01dba0f0063ae5c18970ab else
                (if s < 9 then
                  0x102aa65d61a0578ffbcac989b3774ffa3449a349871000f65626f2254ffe98d3fad5950ffd0254146ba4d01e3149fb7414502f286294ac431015fbf9cb9a92cf8d4666fb40929007d0b72d91020fd287cfc36511cff889d0ec6a210d else
                  0x1007a5ca9751a37006a6fd190aa12fa6591d52aae0700efe2f6f642024)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10025d822c1c96d010aa49dc78d49007a5ca9751a3900a2e3959ad92500f291c05a38190135c398315e0cfb1e49fa82fc0900b8b825584e048 else
                0x10266e18808647f00249dec87fc73003191b0343d6f00341eeba27f5affc6291cbeaf4f020231de83724affce9a27888742ffe0336c53073f00183711f6b23b013aa54d6ac02b00f98e6f159d2701ac866c62331b01fc71b677ba17011e289fda080efabd9b925cf60af) else
              (if s < 13 then
                0xffe6a2e93f876d007a5ca9751a3cffe6a2e93f8738fd41da12f6ca24f71f49f957ea1900f291c05a3814fd8bbc40157d0d01b6d096ee0509012a9bfc105a049 else
                (if s < 14 then
                  0x1004a80f6efeb72ffb73506bf236effd31f58edde5b010392cfad544f0005c0280bb84affa48f1b8df442fffdcadc4c9c3effd4ceef3ba63b01816a93eb102afe3b68820c672701ac866c62331efbf30a8140161b01ac866c623316fdea7c654faa0f01313e66cc070af else
                  0x10266e188086484ff933d5ce4c779000d8f1eb3bb74ffac9a73a54071007a5ca9751a60ffe6a2e93f875cfff1b22cae145501bb5ecdfeb650fff1b22cae144cffcd45d27f0e45014db40135e731012cc6dd77602cfd95772e7a912900f291c05a3820f8b14bde3efa1cfd287cfc3651110))) else
            (if s < 17 then
              (if s < 16 then
                0x1003e05eaee9b72ffb73506bf236effd31f58edde5afff8ee31e5c74f0005c0280bb84afffef0e1166342ff7cd065ab503effb4d40b4efb3aface9285f9bd2b016f14bc96c527006a6fd190aa1f01ac866c62331b0122fefbcdfa0f0143165834980ae else
                0x10035ea47b7c07900101224f5f77500101224f5f77100cc2ba170ef54ffc18703a96250ffc18703a9624d007a5ca9751a4500eb4340747e30fb2afcf2dd632d014276908bc52900f291c05a381d007d0b72d91010c) else
              (if s < 18 then
                0x10266e18808648b007a5ca9751a7affe698019961770044089a1f3766ffc9abf0aa1d62ffb04ed9e9a45f01fc71b677ba56ffcd3aead8e852ffe6a2e93f87470075864d812832fa4c29d6c40f2f01fc71b677ba22c else
                (if s < 19 then
                  0x1006d6fb70fcb6d0025d822c1c948ffcd3aead8e838fe75059ce41624fd41da12f6ca1900a2e3959ad914f952a0ae752a0d01ab34c653b209030b363dbdb5049 else
                  0x1007a5ca9751a7effcd3aead8e873009047f452735b0025d822c1c94afff8ee31e5c742ffc6291cbeaf3f009922fe1caa3b007d0b72d9102afcc4cea01dba27016f14bc96c51efe3b68820c671b00f98e6f159d16f6b4da27c7400f00bfccab33200ae))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x102aa65d61a0590ff933d5ce4c7850035ea47b7c080ff6fb692d98678ffeaa05e93db7500521c567fd871000e628ea82f6101d79c677ce45cffe94121e43c54ffc4b7f0b28350ffdf3b42c31a4cffbeed1786fc44ffc18703a96241029acc6f06c63100d4b9201ac72d006ab296cb0229014276908bc520fd95772e7a911cf8d4666fb409113 else
                0xffe6980199617f00a034cc36e3730025d822c1c94effe6980199614b0005c0280bb8430005c0280bb83f0005c0280bb83b00b62017143c2b007d0b72d91026face9285f9bd1f01816a93eb101b013aa54d6ac01700f291c05a380f00a034cc36e30ae) else
              (if s < 23 then
                0xffbcac989b3791000d8f1eb3bb8500101224f5f780ffeaa05e93db78ffc7472bb51a71009eaa82faa260ffdb2ab1052a5d00530d7049525500218c650c2451002f9f92c1914cfff1b22cae14450061bbcfe0454100ece98cf8663100d4b9201ac728fb2afcf2dd6321012cc6dd77601d015fbf9cb9a9111 else
                (if s < 24 then
                  0x1030716543f4796ffe6a2e93f879300249dec87fc8b004a80f6efeb87003e05eaee9b82ffcd3aead8e87b00a034cc36e37700041091bdf0670200824835aa6300041091bdf05effcd300332c257005c1e4f1a893301fc71b677ba2efa4c29d6c40f22e else
                  0xffa3449a349890ffac9a73a5408500101224f5f78100521c567fd878ffc7472bb51a74ff8e8e576a3471000e628ea82f60ffc1c2b29e8b5d005bb920afa954fff7efce55885100127320661f4cfff1b22cae1444ffc18703a96240fc7ffeb8ae8e3100ece98cf8662d029acc6f06c62900eb4340747e21014db40135e71d02f286294ac4113))) else
            (if s < 27 then
              (if s < 26 then
                0xffe69801996197003191b0343d8affb73506bf2386ffb73506bf238300b7c663982467000e1670df126300277e6f45b15f0025d822c1c95700a034cc36e346f9f00b87a98633005c1e4f1a892f0075864d812822c else
                0x102e2e94786669cfff53af1adbe98ffdbdddaed45950025d822c1c98cffe6a2e93f8789006d6fb70fcb7d01e309b8111b68ffe69801996158fca4b9dc5652349) else
              (if s < 28 then
                0xfadb1822abd637007a5ca9751a1300e4cc7b05c4023 else
                (if s < 29 then
                  0x101e309b8111b6d00d67af88fa3490075864d81283cfc56ed0fb1ea38ffcd3aead8e824ffe6a2e93f8719007a5ca9751a14fffd2a64e8710d0016877ba8ea090212f93220a404a else
                  0x10044089a1f377f00041091bdf07300b7c66398246f029f182cbc6b5b0129be56efe04f011ae69cbaea4b029f182cbc6b4300b7088f0a863efb5e1ca5be923b0005c0280bb82b009922fe1caa26ffb4d40b4efb1effd4ceef3ba61b00183711f6b216ffd16fc2a0160f0001af964dc80b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfa6591d52aae490075864d812839007a5ca9751a18ffb3247501330d0097f0f006f708ffb324750133046 else
                0xffc9abf0aa1d7f0200824835aa73000e1670df126f01ac866c62335b019c95db0d124efb413850bd304b00f57ddd57ad430266e18808643f00b7088f0a863b0005c0280bb82affc6291cbeaf26ff7cd065ab501efffdcadc4c9c1affe0336c530716ffb812abdf9d0f01fe214cc5820b0) else
              (if s < 33 then
                0x1007a5ca9751a85000e628ea82f79009eaa82faa275000e628ea82f7100f291c05a385d013ca10181a5550169fe499b5650fab7263baa034d007d0b72d91044ffc18703a962310061bbcfe0452cffc18703a96228c else
                (if s < 34 then
                  0xffb04ed9e9a47f00041091bdf07300277e6f45b16ef953f25483ab5afd718184348a4f0158bcd611b84afeafca5acd144300f57ddd57ad3f029f182cbc6b3b0005c0280bb82afff8ee31e5c726fffef0e116631effa48f1b8df41affce9a2788871700b63c3da5da0f0001af964dc80b0 else
                  0xffe6a2e93f878501d79c677ce478ffdb2ab1052a74ffc1c2b29e8b7100f291c05a3860f6b4da27c7405d011c74fa720754fdca954d333e5100fe36a017764cff2bb028261e45007d0b72d91040fff1b22cae1430fff1b22cae142cffbeed1786fc29007a5ca9751a20ffcd45d27f0e1d01e3149fb741111))) else
            (if s < 37 then
              (if s < 36 then
                0x100341eeba27f8affd31f58edde86ffd31f58edde83009047f452737b029f182cbc6b6701ac866c623362f953f25483ab5f0089867eda6056fd41da12f6ca52fdbee585cfda4700a034cc36e332ffe6a2e93f8722c else
                0xffe6980199616cfa6591d52aae3d00d67af88fa3390025d822c1c925010aa49dc78d15002b8f0103a10d002b8f0103a1090037ff255ecb048) else
              (if s < 38 then
                0x101fc71b677ba7effcd300332c2730025d822c1c96f0089867eda605b00bfccab33204f03a74b20762a4b0158bcd611b842fb413850bd303f011ae69cbaea3affe6980199612b0025d822c1c9270005c0280bb81f0005c0280bb81b020231de837216ffe6980199610af else
                (if s < 39 then
                  0x1000f65626f2290fff1b22cae148500cc2ba170ef80ffe94121e43c7900530d70495275005bb920afa971013ca10181a561011c74fa72075d015e6df6ab285100fe36a0177644fab7263baa034100127320661f31002f9f92c1912cffdf3b42c31a28ffc18703a96220fff1b22cae141cffd0254146ba111 else
                  0xffcd3aead8e87efd41da12f6ca5af6b4da27c7404f00bfccab33204afd718184348a43019c95db0d123f0129be56efe03b0025d822c1c92afff8ee31e5c71f010392cfad541affc6291cbeaf170025d822c1c90ac)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffe98d3fad599101bb5ecdfeb684ffc18703a96280ffc4b7f0b2837900218c650c2474fff7efce5588710169fe499b5660fdca954d333e5d015e6df6ab2854fe989a8bf9fa51015e6df6ab284cfdca954d333e450169fe499b5640fff7efce55883100218c650c242cffc4b7f0b28328ffc18703a9622101bb5ecdfeb61cffe98d3fad59113 else
                0x10025d822c1c996ffc6291cbeaf8b010392cfad5486fff8ee31e5c7830025d822c1c9770129be56efe067019c95db0d1262fd718184348a5f00bfccab332056f6b4da27c74052fd41da12f6ca46ffcd3aead8e822c) else
              (if s < 43 then
                0xffd0254146ba90fff1b22cae1484ffc18703a96280ffdf3b42c31a79002f9f92c1917500127320661f70fab7263baa036100fe36a017765d015e6df6ab2851011c74fa720745013ca10181a541005bb920afa93100530d7049522cffe94121e43c2900cc2ba170ef20fff1b22cae141d000f65626f22111 else
                (if s < 44 then
                  0xffe69801996197020231de83728b0005c0280bb8870005c0280bb8830025d822c1c97affe69801996177011ae69cbaea66fb413850bd30630158bcd611b85f03a74b20762a5700bfccab3320530089867eda60470025d822c1c932ffcd300332c22f01fc71b677ba22f else
                  0x10037ff255ecb9d002b8f0103a199002b8f0103a195010aa49dc78d8d0025d822c1c97d00d67af88fa368fa6591d52aae64ffe698019961348))) else
            (if s < 47 then
              (if s < 46 then
                0xffe6a2e93f877f00a034cc36e36efdbee585cfda5afd41da12f6ca4f0089867eda604af953f25483ab4301ac866c62333f029f182cbc6b3b009047f4527326ffd31f58edde1effd31f58edde1b00341eeba27f16c else
                0x101e3149fb74190ffcd45d27f0e85007a5ca9751a80ffbeed1786fc78fff1b22cae1474fff1b22cae1471007d0b72d91060ff2bb028261e5d00fe36a0177654fdca954d333e51011c74fa72074cf6b4da27c7404500f291c05a3840ffc1c2b29e8b30ffdb2ab1052a2d01d79c677ce428ffe6a2e93f871d1) else
              (if s < 48 then
                0x10001af964dc89700b63c3da5da92ffce9a2788878affa48f1b8df486fffef0e1166382fff8ee31e5c77b0005c0280bb877029f182cbc6b6700f57ddd57ad62feafca5acd145f0158bcd611b856fd718184348a52f953f25483ab4700277e6f45b13300041091bdf02effb04ed9e9a4230 else
                (if s < 49 then
                  0xffc18703a962790061bbcfe04574ffc18703a96271007d0b72d9105cfab7263baa03550169fe499b5651013ca10181a54d00f291c05a3845000e628ea82f31009eaa82faa22d000e628ea82f29007a5ca9751a1cc else
                  0x101fe214cc58296ffb812abdf9d92ffe0336c53078afffdcadc4c9c86ff7cd065ab5082ffc6291cbeaf7b0005c0280bb87700b7088f0a86670266e18808646300f57ddd57ad5efb413850bd3057019c95db0d125301ac866c623347000e1670df12330200824835aa2effc9abf0aa1d230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffb3247501339d0097f0f006f798ffb32475013395007a5ca9751a890075864d812868fa6591d52aae586 else
                0x10001af964dc896ffd16fc2a0169300183711f6b28affd4ceef3ba686ffb4d40b4efb83009922fe1caa7b0005c0280bb876fb5e1ca5be926700b7088f0a8663029f182cbc6b5f011ae69cbaea570129be56efe053029f182cbc6b4700b7c66398243300041091bdf02f0044089a1f37230) else
              (if s < 53 then
                0x10212f93220a49d0016877ba8ea98fffd2a64e87195007a5ca9751a8cffe6a2e93f8788ffcd3aead8e87cfc56ed0fb1ea690075864d81286500d67af88fa35901e309b8111b34a else
                (if s < 54 then
                  0x100e4cc7b05c49f007a5ca9751a8efadb1822abd66a3 else
                  0xfca4b9dc56526cffe6980199614901e309b8111b39006d6fb70fcb24ffe6a2e93f87190025d822c1c914ffdbdddaed450cfff53af1adbe0902e2e9478666049))) else
            (if s < 57 then
              (if s < 56 then
                0x10075864d81287f005c1e4f1a8972f9f00b87a9866f00a034cc36e35b0025d822c1c94b00277e6f45b143000e1670df123f00b7c66398243affb73506bf231effb73506bf231b003191b0343d16ffe6980199610ac else
                0x102f286294ac491014db40135e78500eb4340747e81029acc6f06c67900ece98cf86674fc7ffeb8ae8e70ffc18703a96260fff1b22cae145d00127320661f54fff7efce558851005bb920afa94cffc1c2b29e8b45000e628ea82f40ff8e8e576a3430ffc7472bb51a2d00521c567fd82900101224f5f720ffac9a73a5401cffa3449a3498113) else
              (if s < 58 then
                0xfa4c29d6c40f7f01fc71b677ba73005c1e4f1a896effcd300332c24b00041091bdf0430200824835aa3f00041091bdf03b00a034cc36e32affcd3aead8e827003e05eaee9b1f004a80f6efeb1b00249dec87fc16ffe6a2e93f870f030716543f470ae else
                (if s < 59 then
                  0x1015fbf9cb9a991012cc6dd776084fb2afcf2dd638100d4b9201ac77900ece98cf866710061bbcfe04560fff1b22cae145d002f9f92c1915500218c650c245100530d7049524cffdb2ab1052a45009eaa82faa240ffc7472bb51a30ffeaa05e93db2900101224f5f721000d8f1eb3bb1cffbcac989b37111 else
                  0x100a034cc36e39700f291c05a3893013aa54d6ac08b01816a93eb1086face9285f9bd83007d0b72d9107b00b62017143c770005c0280bb8670005c0280bb8630005c0280bb85effe698019961570025d822c1c95300a034cc36e32effe69801996122e))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xf8d4666fb40990fd95772e7a9185014276908bc581006ab296cb027900d4b9201ac775029acc6f06c670ffc18703a96260ffbeed1786fc5cffdf3b42c31a54ffc4b7f0b28350ffe94121e43c4d01d79c677ce445000e628ea82f4100521c567fd830ffeaa05e93db2cff6fb692d986290035ea47b7c020ff933d5ce4c71d02aa65d61a05113 else
                0x100bfccab332096f6b4da27c7409300f98e6f159d8afe3b68820c6787016f14bc96c582fcc4cea01dba7b007d0b72d91077009922fe1caa66ffc6291cbeaf62fff8ee31e5c75f0025d822c1c957009047f4527346ffcd3aead8e82f007a5ca9751a22e) else
              (if s < 63 then
                0x1030b363dbdb59d01ab34c653b298f952a0ae752a9500a2e3959ad98cfd41da12f6ca88fe75059ce4167cffcd3aead8e8690025d822c1c959006d6fb70fcb349 else
                (if s < 64 then
                  0x101fc71b677ba7efa4c29d6c40f730075864d81286effe6a2e93f875affcd3aead8e84f01fc71b677ba4affb04ed9e9a442ffc9abf0aa1d3f0044089a1f373affe6980199612b007a5ca9751a270266e188086416c else
                  0x1007d0b72d9109100f291c05a3885014276908bc578fb2afcf2dd637500eb4340747e71007a5ca9751a5cffc18703a96254ffc18703a9625100cc2ba170ef4d00101224f5f73100101224f5f72d0035ea47b7c028c))) else
            (if s < 67 then
              (if s < 66 then
                0x1014316583498970122fefbcdfa9301ac866c623387006a6fd190aa83016f14bc96c57aface9285f9bd76ffb4d40b4efb66ff7cd065ab5062fffef0e116635f0005c0280bb856fff8ee31e5c752ffd31f58edde46ffb73506bf2333003e05eaee9b2ee else
                0xfd287cfc365190f8b14bde3efa8500f291c05a3880fd95772e7a9179012cc6dd776075014db40135e770ffcd45d27f0e5cfff1b22cae145501bb5ecdfeb650fff1b22cae144cffe6a2e93f8745007a5ca9751a40ffac9a73a54031000d8f1eb3bb2cff933d5ce4c7290266e18808641d0) else
              (if s < 68 then
                0x101313e66cc0796fdea7c654faa9301ac866c62338afbf30a8140168701ac866c623382fe3b68820c677b01816a93eb1076ffd4ceef3ba666fffdcadc4c9c62ffa48f1b8df45f0005c0280bb857010392cfad5452ffd31f58edde46ffb73506bf2333004a80f6efeb2ef else
                (if s < 69 then
                  0x1012a9bfc105a9d01b6d096ee0598fd8bbc40157d9500f291c05a388cf71f49f957ea88fd41da12f6ca7cffe6a2e93f8769007a5ca9751a64ffe6a2e93f87349 else
                  0xfabd9b925cf697011e289fda089301fc71b677ba8b01ac866c62338700f98e6f159d7b013aa54d6ac07700183711f6b266ffe0336c530762ffce9a2788875f020231de837256ffc6291cbeaf5300341eeba27f47003191b0343d3300249dec87fc2f0266e188086422f)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x100b8b825584e9cfb1e49fa82fc990135c398315e9500f291c05a388900a2e3959ad97d007a5ca9751a69010aa49dc78d590025d822c1c9348 else
                0x100efe2f6f6429efa6591d52aae9b006a6fd190aa8f007a5ca9751a6a4) else
              (if s < 73 then
                0xff889d0ec6a290fd287cfc365185007d0b72d91080f8d4666fb40979015fbf9cb9a97502f286294ac47101e3149fb7415cffd0254146ba54ffe98d3fad5951000f65626f224cffa3449a349830ffbcac989b372d02aa65d61a0528d else
                (if s < 74 then
                  0x10063ae5c189796fcc4cea01dba93011e289fda088afdea7c654faa870122fefbcdfa82f6b4da27c7407b00f291c05a3876ffd16fc2a01666ffb812abdf9d6300b63c3da5da5effe6a2e93f872eb else
                  0x10222865f93ed9d007a1214f8f698ff181bee8a84950135c398315e8cfd8bbc40157d88f952a0ae752a7cfffd2a64e87168ffb32475013365002b8f0103a158ffdbdddaed4534a))) else
            (if s < 78 then
              (if s < 76 then
                0x101fc71b677ba970063ae5c189792fabd9b925cf68b01313e66cc07870143165834988300bfccab33207b00a034cc36e3770001af964dc86701fe214cc582630001af964dc85effe698019961570025d822c1c952ffe69801996133030716543f472ee else
                (if s < 77 then
                  0x100cf3fa101389d007a1214f8f694fb1e49fa82fc8d01b6d096ee058901ab34c653b27d0016877ba8ea690097f0f006f765002b8f0103a158fff53af1adbe349 else
                  0x10075864d81289f015f29247ade9afa6591d52aae8e3)) else
              (if s < 79 then
                0xfd8afc8023b09d00cf3fa10138990222865f93ed9500b8b825584e8d012a9bfc105a89030b363dbdb57d0212f93220a468ffb324750133650037ff255ecb5902e2e947866634a else
                (if s < 80 then
                  0xf9f00b87a9869f0075864d81289b00efe2f6f6428f00e4cc7b05c46a4 else
                  0xfc3a414726b4a01)))))))

theorem fork2_valid : fork2.valid = true := by decide +kernel

def fork3 : Block where
  ops := [
    ⟨772527755579,[(false,3,2),(false,1,0),(true,1,2)],58,false,true,true,(1,1)⟩,
    ⟨-463427788190,[(false,2,3),(true,2,1),(false,0,1)],59,false,false,true,(2,1)⟩,
    ⟨-988784651395,[(false,2,3),(false,1,2),(true,1,0)],76,false,false,true,(1,1)⟩,
    ⟨-293050348248,[(false,1,0),(false,2,1),(true,2,3)],76,false,true,true,(2,1)⟩,
    ⟨756330423935,[(false,1,2),(true,1,0),(false,2,3)],77,false,false,true,(1,1)⟩,
    ⟨389230282687,[(false,2,1),(true,2,3),(false,1,0)],77,false,true,true,(2,1)⟩,
    ⟨-269328459322,[(true,0,1),(false,2,3),(true,2,1)],78,false,false,true,(2,1)⟩,
    ⟨-352607016901,[(true,3,2),(false,1,0),(true,1,2)],78,false,true,true,(1,1)⟩,
    ⟨404611139168,[(false,2,3),(true,2,1),(true,0,1)],79,false,false,true,(2,1)⟩,
    ⟨735945668303,[(false,1,0),(true,1,2),(true,3,2)],79,false,true,true,(1,1)⟩,
    ⟨340116846569,[(true,1,0),(false,2,1),(true,2,3)],96,false,true,true,(2,1)⟩,
    ⟨-393790107793,[(false,2,1),(true,2,3),(true,1,0)],97,false,true,true,(2,1)⟩,
    ⟨-30051149263,[(true,3,2),(true,1,0)],98,true,true,true,(3,1)⟩,
    ⟨-202012618453,[(false,0,1),(true,2,3)],99,true,true,false,(0,1)⟩,
    ⟨27895321243,[(false,3,2),(true,1,0)],99,true,true,true,(3,1)⟩,
    ⟨-797428738440,[(false,3,2),(false,1,0)],117,true,true,true,(3,1)⟩,
    ⟨139742113900,[(false,2,1),(false,1,0),(true,1,2)],64,false,true,true,(1,1)⟩,
    ⟨340886285738,[(false,1,2),(true,1,0),(false,0,1)],65,false,false,true,(1,1)⟩,
    ⟨223367215615,[(false,0,1),(false,0,2)],125,true,true,false,(0,1)⟩,
    ⟨298391507365,[(true,2,0)],7,false,true,true,(2,1)⟩,
    ⟨-82837547181,[(false,3,0)],12,false,true,true,(3,1)⟩,
    ⟨-313987503605,[(true,3,0)],13,false,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfece1b874f94001 else
                0xffd96cfeaea637003401b939ff12fec0accf66ef063) else
              (if s < 3 then
                0xff099c06badb6d00b64f297be048fff24e4128c23cfe87919d679339030a6d6e88bf250095b24b5b6d19018a6a40777314ff6ee9cb77fa0d00263c6f8cdc090038384d6be204a else
                (if s < 4 then
                  0x1003401b939ff12ffd96cfeaea606fec0accf66ef023 else
                  0xffc72d16d1c66d004f308b37e9490037a1b2b5063cff19c7d7937d3901307bced644250015d5c6843119013378ef8e2815004d0622f5c80cfe99a877d2260900263c6f8cdc04a))) else
            (if s < 7 then
              (if s < 6 then
                0xff4736c482bc72fffb382b66596f00671e9e43f74b00b018ce667f42ffb1fc215cf73f00b018ce667f3b008af30a234a2b014efe958f3126ff9d27f8bb261f00a7f787b5ac1aff69263f812716fed4a2e1608d0efff8bccff7600ad else
                0x10083923f92fb6d0057b775e7e349005e34b406603cffcda615a4b83901011dffe29f24ffe1d40d4a3219009390c3768b1500667be2f5000d004d0622f5c808ff6ee9cb77fa04a) else
              (if s < 8 then
                0x100bc6528c13573000886eaaffa4eff9ab7c4886c4300752903eb013effc14ac5d9c63affd0a2310c5b2b007ebdfb76cc1f0012d788992e1b00b2bfb4b0cb16fed4a2e1608d0aa else
                (if s < 9 then
                  0x100194fc953a5790015b3dc0fb4750010ec07760d70ffacd7327f6954ffa45047cf6f51000b6ee613664d0021a803e55144ff94198d226240ffe7c9bdf70730ff8c3482c7622d00db3318569329001f0c9745ac2100b3de3e113b1cff15577c8b8a10e else
                  0xfe8cab162cf036ffd96cfeaea613003401b939ff07003401b939ff024)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1003f7354d9316d0084c6c6657548fe20c4a34f523d01364cd1da1925003401b939ff19008af30a234a15009390c3768b0d013378ef8e2809018a6a407773049 else
                0xff4736c482bc7eff24bd39588e73005e34b406606f012541d251805b00801e65b0124f001de2943a954afe28995350a442fe9ec1c4d2903effd6de079f323b008e5582ecba2b00208947706c27006fe7af5e161aff6dc9c5d4161700b2bfb4b0cb0eff69263f81270af) else
              (if s < 13 then
                0x10061c539f9766cffade6fbe83b48ff4089543e2b38ffade6fbe83b24ffd96cfeaea619003401b939ff14ffe1d40d4a320d0015d5c68431090095b24b5b6d049 else
                (if s < 14 then
                  0xffcabd9cc4dc73009da808df916f0071639440455aff97cf4ba8904f015b72961d4e4b003fabbbbf4142fecb0062dfe53f012e79c44bfa3b00d768f931182b00cbe30f273b27006fe7af5e161f01d2c5db53741b006fe7af5e16170012d788992e0f00a7f787b5ac0af else
                  0xff4736c482bc8500230fffd33c78ff7d0f9c66ee74ffc14ac5d9c67100b3de3e113b5cfec7aed37bb854fef734b205f650ff19c7d7937d4cfff467924f6644ffce704358a73100104fd737932d00208947706c29003401b939ff20ff6dc9c5d4161d00b3de3e113b10f))) else
            (if s < 17 then
              (if s < 16 then
                0xff68f862cb667300b8d4a2ce1f6f00057d2162a75b00107b5111af4f009ed24a50a04b002c7cdb855c42ffe32ea145733eff3c0f8761673b009e8ef325932b00af2aef722a26ffd96cfeaea61f006fe7af5e161b007ebdfb76cc0eff9d27f8bb260ae else
                0x10054691635ee7900af0904fdad750093dc6b0f1f70ff94198d226260ffdbf1fa847554fff13e77bff05100addec38c9e4cfdb4de3071b441007ea1b9e0633100825057bed72d009f087773e829008af30a234a21003401b939ff1d001f0c9745ac10e) else
              (if s < 18 then
                0xff4736c482bc8b005a9feec7bf7affbbc4d68d2876ff0c1618bc3f66ff77fc8b99dd63002bdac9ab185eff5c8341be3757006fa3149e6352fed4a2e1608d47008ea1a801be32ffefc68fc7272eff6dc9c5d41622c else
                (if s < 19 then
                  0xfee636a276d46cfffb2efbc16048ffeeb97bea213d006fa3149e633900b8cfc8325a24ffade6fbe83b1901364cd1da191501011dffe29f0d01307bced64409030a6d6e88bf04a else
                  0x1005a9feec7bf7efe4c235ed5e472ff8753fa96e15aff585c1eba8b4effbe624cf9ea4300801e65b0123f00107b5111af3afffb2efbc1602b00af2aef722a1f00cbe30f273b1b00208947706c17014efe958f310ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x100194fc953a59100230fffd33c850054691635ee80fcbd32c2007278ff294229fec474ffdbdff43b1270fffef036972e60ff6dc9c5d4165cff4ccc35840454ff9651e783d150fff2019fb4624cff896aec31e045000284fbd5cf41009aff9c6a163100128ae724ce2cffa0ddf4695029009f087773e82100208947706c1d00db33185693113 else
                0xffbbc4d68d287efec8ac91f0366f00ab59c7b6cf5b00b4669e1d1c4b00b018ce667f43009ed24a50a03f015b72961d4e3b00646008d1f02afffb2efbc16027009e8ef325931f00d768f931181b008e5582ecba16ffd0a2310c5b0f008af30a234a0ae) else
              (if s < 23 then
                0x10015b3dc0fb490ff7d0f9c66ee8500af0904fdad80ff294229fec478fe2d984fa8de7500b19ccb95e6710029170e34e460ffade6fbe83b5d009062b6243454fff71633d201510041322aec4b4cfec7aed37bb84500addec38c9e410034e0daa96430ff93efd7d6b82d00128ae724ce2900825057bed72100104fd737931cff8c3482c762113 else
                (if s < 24 then
                  0xff4736c482bc9700bc6528c13592ff24bd39588e8affcabd9cc4dc86ff68f862cb6682fe4c235ed5e47b00ab59c7b6cf66ffc869b49bd562ffc4d1acf3755700ab59c7b6cf46ffec54b6b13c32ff6dc9c5d4162effefc68fc72722d else
                  0x10010ec07760d90ffc14ac5d9c6850093dc6b0f1f80ffdbdff43b127900b19ccb95e67500c6fa6b635a70ffa45047cf6f60ffbbc4d68d285cffe58272bbba54ff3aa22f534051003e39d624b54cff19c7d7937d44fff13e77bff04100dc201e7056310034e0daa9642d009aff9c6a1629007ea1b9e06320ffce704358a71cffe7c9bdf707113))) else
            (if s < 27 then
              (if s < 26 then
                0xfffb382b665997005e34b406608b009da808df918700b8d4a2ce1f82fec8ac91f0367700289d89e68f67000af561c51162fffd178720245f000515119a0f52ffade6fbe83b46ffec54b6b13c2f008ea1a801be22c else
                0xff099c06badb9cffc72d16d1c6990083923f92fb95003f7354d9318d0061c539f97688fee636a276d47cff298e9c613e69005a9feec7bf64ffb852fd773d58ffa484fb143834a) else
              (if s < 28 then
                0x10068037273fe36fe8cab162cf012ffd96cfeaea6023 else
                (if s < 29 then
                  0xff298e9c613e6cffefc68fc72749003401b939ff3cff4736c482bc39006fa3149e6324ff4089543e2b18ffcda615a4b80cff19c7d7937d08fe87919d6793049 else
                  0xff0c1618bc3f7f00ab59c7b6cf7300289d89e68f6f012edc72bb5f5b00be31504ffd4f004349d4dc5a4b00a3e968981543004f5e67edaa3f0129afd9fe9e3b015b72961d4e2b00107b5111af26ff3c0f8761671f012e79c44bfa1affd6de079f3216ffc14ac5d9c60f00b018ce667f0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1005a9feec7bf6d008ea1a801be49003401b939ff38ffeeb97bea2124fe20c4a34f5215005e34b406600d0037a1b2b50608fff24e4128c2048 else
                0xff77fc8b99dd7effc869b49bd573000af561c5116f006fe7af5e165b010d5fa3788a4effa81d5a80374b00208947706c42ff4736c482bc3f004f5e67edaa3b009ed24a50a02b00801e65b01226ffe32ea145731efecb0062dfe51afe9ec1c4d2901700752903eb010effb1fc215cf70b0) else
              (if s < 33 then
                0xff94198d226280fffef036972e790029170e34e474ffa45047cf6f71008af30a234a61003401b939ff5d01326926255655016e2ddd20135100a3c77e23984d008af30a234a40fff13e77bff03100addec38c9e2d000284fbd5cf28fdb4de3071b420ff94198d226210f else
                (if s < 34 then
                  0x1002bdac9ab187efffd178720246f00a3e96898155b007ebdfb76cc4f001a1c04b2864b0041128ee0d84300208947706c3f00a3e96898153b00b018ce667f2affbe624cf9ea27002c7cdb855c1f003fabbbbf411afe28995350a416ff9ab7c4886c0f00b018ce667f0af else
                  0x100b3de3e113b84ff6dc9c5d41678ffade6fbe83b74ffbbc4d68d2871003401b939ff60ffe1d40d4a32550043994743a850ffd19a9d11594cff4736c482bc44ff19c7d7937d30fec7aed37bb82cff896aec31e028fff467924f661d0021a803e55110e))) else
            (if s < 37 then
              (if s < 36 then
                0x1012541d251808b0071639440458700057d2162a782ff8753fa96e17b00ab59c7b6cf77012edc72bb5f67006fe7af5e166300a3e96898155f00ecb8441cc057003f7354d93153008af30a234a46ffade6fbe83b3300ab59c7b6cf2efed4a2e1608d22e else
                0xffb852fd773d6cfe2e994e4f4649008ea1a801be3cffefc68fc72738fffb2efbc16024ffade6fbe83b190084c6c66575150057b775e7e30d004f308b37e90900b64f297be004a) else
              (if s < 38 then
                0xff5c8341be377effc4d1acf3757300ecb8441cc05aff1a385bb0d34effd229cea6064b001a1c04b28642ffa81d5a80373f004349d4dc5a3b00b4669e1d1c2b009ed24a50a01f015b72961d4e1b001de2943a951700671e9e43f70ad else
                (if s < 39 then
                  0xffacd7327f6990fec7aed37bb884ffdbf1fa847580ff4ccc35840479009062b6243474ffe58272bbba7101326926255660ffe1d40d4a325cfe2d984fa8de55004bc7a3992850fffeff0159984cffd19a9d11594500a3c77e239841003e39d624b5310041322aec4b2cfff2019fb4622900addec38c9e20ff19c7d7937d1d000b6ee61366113 else
                  0x1006fa3149e637f000515119a0f6f003f7354d9315aff1a385bb0d34b007ebdfb76cc43010d5fa3788a3f00be31504ffd3aff585c1eba8b2700107b5111af1eff97cf4ba8901b00801e65b01217000886eaaffa0ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffa45047cf6f90fef734b205f684fff13e77bff080ff9651e783d178fff71633d20174ff3aa22f534071016e2ddd2013610043994743a85d004bc7a39928550070917d911e51004bc7a399284d0043994743a845016e2ddd201340ff3aa22f534030fff71633d2012cff9651e783d128fff13e77bff020fef734b205f61cffa45047cf6f113 else
                0x1000886eaaffa9300801e65b0128aff97cf4ba8908700107b5111af82ff585c1eba8b7b00be31504ffd67010d5fa3788a63007ebdfb76cc5eff1a385bb0d357003f7354d93147000515119a0f33006fa3149e6322c) else
              (if s < 43 then
                0x1000b6ee6136690ff19c7d7937d8500addec38c9e80fff2019fb462790041322aec4b75003e39d624b57100a3c77e239860ffd19a9d11595cfffeff01599855004bc7a3992850fe2d984fa8de4cffe1d40d4a324501326926255640ffe58272bbba31009062b624342cff4ccc35840428ffdbf1fa847520fec7aed37bb81cffacd7327f69113 else
                (if s < 44 then
                  0x100671e9e43f797001de2943a958b015b72961d4e87009ed24a50a08300b4669e1d1c77004349d4dc5a66ffa81d5a803763001a1c04b2865effd229cea60656ff1a385bb0d35300ecb8441cc046ffc4d1acf3752eff5c8341be3722d else
                  0x100b64f297be09d004f308b37e9990057b775e7e3950084c6c665758cffade6fbe83b88fffb2efbc1607cffefc68fc72769008ea1a801be64fe2e994e4f4658ffb852fd773d34a))) else
            (if s < 47 then
              (if s < 46 then
                0xfed4a2e1608d7f00ab59c7b6cf72ffade6fbe83b6f008af30a234a5b003f7354d9314f00ecb8441cc04b00a3e968981543006fe7af5e163f012edc72bb5f3b00ab59c7b6cf2aff8753fa96e12700057d2162a71f0071639440451b012541d2518016e else
                0x10021a803e55190fff467924f6684ff896aec31e078fec7aed37bb874ff19c7d7937d70ff4736c482bc5cffd19a9d1159550043994743a850ffe1d40d4a324d003401b939ff40ffbbc4d68d2830ffade6fbe83b2cff6dc9c5d4162900b3de3e113b1ce) else
              (if s < 48 then
                0x100b018ce667f96ff9ab7c4886c92fe28995350a48b003fabbbbf4187002c7cdb855c82ffbe624cf9ea7b00b018ce667f7700a3e96898156700208947706c630041128ee0d85f001a1c04b28657007ebdfb76cc5300a3e968981546fffd1787202433002bdac9ab1822f else
                (if s < 49 then
                  0xff94198d226290fdb4de3071b481000284fbd5cf7900addec38c9e74fff13e77bff071008af30a234a6100a3c77e239855016e2ddd2013510132692625564d003401b939ff45008af30a234a40ffa45047cf6f310029170e34e42cfffef036972e28ff94198d226220f else
                  0xffb1fc215cf79700752903eb0192fe9ec1c4d2908afecb0062dfe586ffe32ea145738300801e65b0127b009ed24a50a077004f5e67edaa66ff4736c482bc6300208947706c5effa81d5a803757010d5fa3788a53006fe7af5e1647000af561c51132ffc869b49bd52eff77fc8b99dd230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xfff24e4128c29d0037a1b2b50699005e34b4066094fe20c4a34f528cffeeb97bea217d003401b939ff69008ea1a801be59005a9feec7bf348 else
                0x100b018ce667f96ffc14ac5d9c692ffd6de079f328b012e79c44bfa86ff3c0f8761678300107b5111af7b015b72961d4e770129afd9fe9e67004f5e67edaa6300a3e96898155f004349d4dc5a5700be31504ffd53012edc72bb5f4700289d89e68f3300ab59c7b6cf2eff0c1618bc3f230) else
              (if s < 53 then
                0xfe87919d67939cff19c7d7937d98ffcda615a4b894ff4089543e2b89006fa3149e637cff4736c482bc69003401b939ff64ffefc68fc72758ff298e9c613e349 else
                (if s < 54 then
                  0xffd96cfeaea69efe8cab162cf08f0068037273fe6a3 else
                  0xffa484fb14386cffb852fd773d49005a9feec7bf3cff298e9c613e38fee636a276d4250061c539f97619003f7354d931150083923f92fb0cffc72d16d1c608ff099c06badb04a))) else
            (if s < 57 then
              (if s < 56 then
                0x1008ea1a801be7effec54b6b13c72ffade6fbe83b5b000515119a0f4efffd1787202443000af561c5113f00289d89e68f3afec8ac91f0362b00b8d4a2ce1f1f009da808df911b005e34b4066016fffb382b66590ac else
                0xffe7c9bdf70790ffce704358a785007ea1b9e06381009aff9c6a16790034e0daa9647500dc201e705670fff13e77bff060ff19c7d7937d5d003e39d624b554ff3aa22f534050ffe58272bbba4cffbbc4d68d2844ffa45047cf6f4100c6fa6b635a3100b19ccb95e62cffdbdff43b12290093dc6b0f1f20ffc14ac5d9c61d0010ec07760d113) else
              (if s < 58 then
                0xffefc68fc7277eff6dc9c5d41672ffec54b6b13c6f00ab59c7b6cf5affc4d1acf3754affc869b49bd53f00ab59c7b6cf3afe4c235ed5e426ff68f862cb661effcabd9cc4dc1aff24bd39588e1700bc6528c1350eff4736c482bc0ad else
                (if s < 59 then
                  0xff8c3482c7629100104fd737938500825057bed78100128ae724ce78ff93efd7d6b8750034e0daa9647100addec38c9e60fec7aed37bb85d0041322aec4b54fff71633d20151009062b624344cffade6fbe83b450029170e34e44100b19ccb95e630fe2d984fa8de2cff294229fec42900af0904fdad20ff7d0f9c66ee1d0015b3dc0fb4113 else
                  0x1008af30a234a96ffd0a2310c5b93008e5582ecba8b00d768f9311887009e8ef3259382fffb2efbc1607b00646008d1f077015b72961d4e67009ed24a50a06300b018ce667f5f00b4669e1d1c5700ab59c7b6cf46fec8ac91f03632ffbbc4d68d2822e))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x100db331856939100208947706c85009f087773e880ffa0ddf469507900128ae724ce75009aff9c6a1671000284fbd5cf60ff896aec31e05cfff2019fb46254ff9651e783d150ff4ccc3584044cff6dc9c5d41644fffef036972e40ffdbdff43b1230ff294229fec42cfcbd32c20072290054691635ee2100230fffd33c1d00194fc953a5113 else
                0x1014efe958f319700208947706c8b00cbe30f273b8700af2aef722a82fffb2efbc1607700107b5111af6700801e65b01262ffbe624cf9ea5eff585c1eba8b52ff8753fa96e146fe4c235ed5e42f005a9feec7bf22c) else
              (if s < 63 then
                0x1030a6d6e88bf9d01307bced6449901011dffe29f9501364cd1da198cffade6fbe83b8900b8cfc8325a7d006fa3149e6368ffeeb97bea2164fffb2efbc16058fee636a276d434a else
                (if s < 64 then
                  0xff6dc9c5d4167effefc68fc72773008ea1a801be6efed4a2e1608d5b006fa3149e634eff5c8341be374b002bdac9ab1842ff77fc8b99dd3eff0c1618bc3f3affbbc4d68d282b005a9feec7bf26ff4736c482bc16c else
                  0x1001f0c9745ac91003401b939ff85008af30a234a81009f087773e87900825057bed775007ea1b9e06370fdb4de3071b46100addec38c9e54fff13e77bff050ffdbf1fa84754cff94198d2262410093dc6b0f1f3100af0904fdad2d0054691635ee28e))) else
            (if s < 67 then
              (if s < 66 then
                0xff9d27f8bb2697007ebdfb76cc93006fe7af5e1686ffd96cfeaea68300af2aef722a7b009e8ef3259376ff3c0f87616766ffe32ea1457363002c7cdb855c5f009ed24a50a05700107b5111af5300057d2162a74700b8d4a2ce1f32ff68f862cb662ee else
                0x100b3de3e113b90ff6dc9c5d41685003401b939ff8100208947706c7900104fd7379374ffce704358a770fff467924f665cff19c7d7937d54fef734b205f650fec7aed37bb84d00b3de3e113b44ffc14ac5d9c630ff7d0f9c66ee2d00230fffd33c28ff4736c482bc1cf) else
              (if s < 68 then
                0x100a7f787b5ac970012d788992e93006fe7af5e168b01d2c5db537487006fe7af5e168300cbe30f273b7b00d768f9311877012e79c44bfa66fecb0062dfe563003fabbbbf415f015b72961d4e56ff97cf4ba8905300716394404547009da808df9132ffcabd9cc4dc2ef else
                (if s < 69 then
                  0x10095b24b5b6d9d0015d5c6843198ffe1d40d4a3295003401b939ff8cffd96cfeaea688ffade6fbe83b7cff4089543e2b68ffade6fbe83b590061c539f976349 else
                  0xff69263f81279700b2bfb4b0cb92ff6dc9c5d4168b006fe7af5e168700208947706c7b008e5582ecba76ffd6de079f3266fe9ec1c4d29062fe28995350a45f001de2943a955700801e65b01253012541d2518047005e34b4066032ff24bd39588e2eff4736c482bc22f)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1018a6a4077739d013378ef8e2899009390c3768b95008af30a234a8d003401b939ff8901364cd1da197cfe20c4a34f52650084c6c6657559003f7354d931349 else
                0x1003401b939ff9f003401b939ff9affd96cfeaea68efe8cab162cf06a4) else
              (if s < 73 then
                0xff15577c8b8a9100b3de3e113b85001f0c9745ac8100db3318569378ff8c3482c76274ffe7c9bdf70770ff94198d2262610021a803e5515d000b6ee6136654ffa45047cf6f50ffacd7327f694d0010ec07760d310015b3dc0fb42d00194fc953a528e else
                (if s < 74 then
                  0xfed4a2e1608d9700b2bfb4b0cb8b0012d788992e87007ebdfb76cc82ffd0a2310c5b76ffc14ac5d9c66700752903eb0162ff9ab7c4886c5f000886eaaffa5300bc6528c1352ea else
                  0xff6ee9cb77fa9d004d0622f5c89900667be2f50095009390c3768b8cffe1d40d4a328901011dffe29f7cffcda615a4b869005e34b40660650057b775e7e3590083923f92fb34a))) else
            (if s < 78 then
              (if s < 76 then
                0xfff8bccff76096fed4a2e1608d92ff69263f81278b00a7f787b5ac86ff9d27f8bb2683014efe958f317b008af30a234a7700b018ce667f66ffb1fc215cf76300b018ce667f5f00671e9e43f756fffb382b665932ff4736c482bc2ed else
                (if s < 77 then
                  0x100263c6f8cdc9cfe99a877d22699004d0622f5c895013378ef8e288d0015d5c684318901307bced6447cff19c7d7937d690037a1b2b50665004f308b37e958ffc72d16d1c634a else
                  0xfec0accf66ef9effd96cfeaea69b003401b939ff8e3)) else
              (if s < 79 then
                0x10038384d6be29d00263c6f8cdc98ff6ee9cb77fa95018a6a4077738d0095b24b5b6d89030a6d6e88bf7cfe87919d679368fff24e4128c26500b64f297be058ff099c06badb34a else
                (if s < 80 then
                  0xfec0accf66ef9b003401b939ff8effd96cfeaea66a3 else
                  0xfece1b874f94a01)))))))

theorem fork3_valid : fork3.valid = true := by decide +kernel

def fork4 : Block where
  ops := [
    ⟨-12891034973,[(true,3,2),(true,1,0)],102,true,true,true,(4,1)⟩,
    ⟨-29167275678,[(true,3,2),(false,1,0)],103,true,true,true,(4,1)⟩,
    ⟨-14457803531,[(true,1,0),(false,2,3)],114,false,false,true,(1,1)⟩,
    ⟨-402654813990,[(false,3,2),(false,1,0)],119,true,true,true,(4,1)⟩,
    ⟨1650050475032,[(false,2,1)],6,false,true,true,(3,1)⟩,
    ⟨-1835017411130,[(true,2,0)],9,false,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10244dd2689e4001 else
                0xff447fce41b40703005d584830022) else
              (if s < 3 then
                0xfca980e0cb8c24fca980e0cb8c14ff3dc44d1b9e0cfff9447ed9ea08ffa322b7eda6045 else
                (if s < 4 then
                  0x103005d58483012ff447fce41b4022 else
                  0x103005d58483014fff9447ed9ea0cff3dc44d1b9e08fff9447ed9ea044))) else
            (if s < 7 then
              (if s < 6 then
                0xfca980e0cb8c2afca980e0cb8c1b03005d58483016ff447fce41b40efca980e0cb8c0a5 else
                0x103005d58483024fff9447ed9ea0cfff9447ed9ea08ff3dc44d1b9e044) else
              (if s < 8 then
                0x103005d58483026ff447fce41b40a2 else
                (if s < 9 then
                  0xfca980e0cb8c3103005d58483028fca980e0cb8c20fbee00af0d40104 else
                  0xff447fce41b43703005d584830062)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff447fce41b43cfca980e0cb8c24fca980e0cb8c1503005d58483008fca980e0cb8c045 else
                0xff3dc44d1b9e42fff9447ed9ea3efff9447ed9ea3b03005d5848300a4) else
              (if s < 13 then
                0xff447fce41b43903005d584830182 else
                (if s < 14 then
                  0xfff9447ed9ea42ff3dc44d1b9e3efff9447ed9ea3afca980e0cb8c2affa9de3913bc1afca980e0cb8c0a6 else
                  0xff447fce41b44503005d5848301c2))) else
            (if s < 17 then
              (if s < 16 then
                0xfff9447ed9ea42fff9447ed9ea3eff3dc44d1b9e3b03005d5848302a4 else
                0xff447fce41b440fca980e0cb8c3103005d5848302cfca980e0cb8c20fca980e0cb8c105) else
              (if s < 18 then
                0xff447fce41b44703005d5848302e2 else
                (if s < 19 then
                  0xff36eacba4786cfff26afd62c448fc9bebde2e5024fca980e0cb8c1503005d5848300cfca980e0cb8c046 else
                  0xff36eacba47872fff26afd62c44efff26afd62c42b03005d5848300e4))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xff2a2e8f53a878fff343c3af3074fff343c3af3070ffec6a42380a54fff9ff44d54650fff9ff44d5464cffec6a42380a30fff9ff44d5462cfff9ff44d5462903005d58483010a else
                0xff36eacba4786efff26afd62c44afca980e0cb8c2afff26afd62c42703005d5848301efca980e0cb8c1afca980e0cb8c0a7) else
              (if s < 23 then
                0xfff343c3af3078ff2a2e8f53a874fff343c3af3070fff9ff44d54654ffec6a42380a50fff9ff44d5464cfff9ff44d54630ffec6a42380a2cfff9ff44d5462903005d58483020a else
                (if s < 24 then
                  0xff36eacba4787afff26afd62c456fff26afd62c43303005d584830224 else
                  0xfff343c3af3078fff343c3af3074ff2a2e8f53a870fff9ff44d54654fff9ff44d54650ffec6a42380a4cffa3dd7de90230fff9ff44d5462cffec6a42380a28fca980e0cb8c20fca980e0cb8c10b))) else
            (if s < 27 then
              (if s < 26 then
                0xff36eacba47876fff26afd62c45303005d58483032fff26afd62c42e4 else
                0xff36eacba4787cfff26afd62c45902f2c855aaf4343) else
              (if s < 28 then
                0x103005d58483036ff447fce41b4122 else
                (if s < 29 then
                  0x103005d58483038ff447fce41b4182 else
                  0xfca980e0cb8c5afca980e0cb8c4affa9de3913bc3aff3dc44d1b9e1efff9447ed9ea1afff9447ed9ea166)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x103005d58483048ff447fce41b4142 else
                0x103005d5848304afff9447ed9ea1eff3dc44d1b9e1afff9447ed9ea164) else
              (if s < 33 then
                0xfca980e0cb8c60fca980e0cb8c5103005d5848304cfca980e0cb8c40ff447fce41b4205 else
                (if s < 34 then
                  0x103005d5848305afff9447ed9ea1efff9447ed9ea1aff3dc44d1b9e164 else
                  0x103005d5848305cff447fce41b41c2))) else
            (if s < 37 then
              (if s < 36 then
                0xfca980e0cb8c6703005d5848305efca980e0cb8c56fca980e0cb8c46ff447fce41b4225 else
                0xfff26afd62c46cff36eacba4784903005d5848303cfff26afd62c4244) else
              (if s < 38 then
                0xfff26afd62c472fca980e0cb8c5aff36eacba4784efca980e0cb8c4b03005d5848303efca980e0cb8c3afff26afd62c42a7 else
                (if s < 39 then
                  0xffec6a42380a78fff9ff44d54674fff9ff44d54670ff2a2e8f53a854fff343c3af3050fff343c3af304d03005d58483040ffec6a42380a30fff9ff44d5462cfff9ff44d54628a else
                  0xfff26afd62c46f03005d5848304eff36eacba4784afff26afd62c4264)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xfff9ff44d54678ffec6a42380a74fff9ff44d54670fca980e0cb8c60fff343c3af3054fed40cc8676450fff343c3af304cfca980e0cb8c40fff9ff44d54630ffec6a42380a2cfff9ff44d54628b else
                0xfff26afd62c47aff36eacba4785703005d58483052fff26afd62c4324) else
              (if s < 43 then
                0xfff9ff44d54678fff9ff44d54674ffec6a42380a7103005d58483060fff343c3af3054fff343c3af3050ff2a2e8f53a84cfff9ff44d54630fff9ff44d5462cffec6a42380a28a else
                (if s < 44 then
                  0xfff26afd62c476fca980e0cb8c6703005d58483062fca980e0cb8c56ff36eacba47852fca980e0cb8c46fff26afd62c42e7 else
                  0xfff26afd62c47d03005d58483064ff36eacba47858fff26afd62c4344))) else
            (if s < 47 then
              (if s < 46 then
                0xff447fce41b47efca980e0cb8c5afca980e0cb8c4b03005d58483042fca980e0cb8c3a5 else
                0xff447fce41b48503005d584830442) else
              (if s < 48 then
                0xff3dc44d1b9e8afff9447ed9ea86fff9447ed9ea8303005d584830464 else
                (if s < 49 then
                  0xff447fce41b480fca980e0cb8c6103005d58483054fca980e0cb8c50fca980e0cb8c405 else
                  0xfff9447ed9ea8aff3dc44d1b9e86fff9447ed9ea8303005d584830564)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff447fce41b48d03005d584830582 else
                0xfff9447ed9ea8afff9447ed9ea86ff3dc44d1b9e82ffa9de3913bc66fca980e0cb8c56fca980e0cb8c466) else
              (if s < 53 then
                0xff447fce41b48903005d584830682 else
                (if s < 54 then
                  0xff447fce41b48f03005d5848306a2 else
                  0x102f2c855aaf46cfff26afd62c448ff36eacba478243))) else
            (if s < 57 then
              (if s < 56 then
                0xfff26afd62c47303005d5848306efff26afd62c44eff36eacba4782a4 else
                0xfca980e0cb8c90fca980e0cb8c80ffec6a42380a78fff9ff44d54674ffa3dd7de90270ffec6a42380a54fff9ff44d54650fff9ff44d5464cff2a2e8f53a830fff343c3af302cfff343c3af3028b) else
              (if s < 58 then
                0x103005d5848307efff26afd62c46efff26afd62c44aff36eacba478264 else
                (if s < 59 then
                  0x103005d58483080fff9ff44d54678ffec6a42380a74fff9ff44d54670fff9ff44d54654ffec6a42380a50fff9ff44d5464cfff343c3af3030ff2a2e8f53a82cfff343c3af3028a else
                  0xfca980e0cb8c96fca980e0cb8c8703005d58483082fff26afd62c47afca980e0cb8c76fff26afd62c456ff36eacba478327))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x103005d58483090fff9ff44d54678fff9ff44d54674ffec6a42380a70fff9ff44d54654fff9ff44d54650ffec6a42380a4cfff343c3af3030fff343c3af302cff2a2e8f53a828a else
                0x103005d58483092fff26afd62c476fff26afd62c452ff36eacba4782e4) else
              (if s < 63 then
                0xfca980e0cb8c9d03005d58483094fca980e0cb8c8cfc9bebde2e507cfff26afd62c458ff36eacba478346 else
                (if s < 64 then
                  0x103005d58483072ff447fce41b45a2 else
                  0xfca980e0cb8c90fca980e0cb8c8103005d58483074fca980e0cb8c70ff447fce41b4605))) else
            (if s < 67 then
              (if s < 66 then
                0x103005d58483076ff3dc44d1b9e66fff9447ed9ea62fff9447ed9ea5e4 else
                0x103005d58483084ff447fce41b45c2) else
              (if s < 68 then
                0xfca980e0cb8c96ffa9de3913bc86fca980e0cb8c76fff9447ed9ea66ff3dc44d1b9e62fff9447ed9ea5e6 else
                (if s < 69 then
                  0x103005d58483088ff447fce41b4682 else
                  0x103005d58483096fff9447ed9ea66fff9447ed9ea62ff3dc44d1b9e5e4)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfca980e0cb8c9d03005d58483098fca980e0cb8c8cfca980e0cb8c7cff447fce41b4645 else
                0x103005d5848309aff447fce41b46a2) else
              (if s < 73 then
                0xfbee00af0d4090fca980e0cb8c8103005d58483078fca980e0cb8c704 else
                (if s < 74 then
                  0xff447fce41b49703005d5848307a2 else
                  0xff3dc44d1b9e9cfff9447ed9ea98fff9447ed9ea9503005d5848307c4))) else
            (if s < 78 then
              (if s < 76 then
                0xfca980e0cb8c96ff447fce41b49303005d5848308afca980e0cb8c86fca980e0cb8c765 else
                (if s < 77 then
                  0xfff9447ed9ea9cff3dc44d1b9e98fff9447ed9ea9503005d5848308c4 else
                  0xff447fce41b49f03005d5848308e2)) else
              (if s < 79 then
                0xffa322b7eda69cfff9447ed9ea98ff3dc44d1b9e94fca980e0cb8c8cfca980e0cb8c7c5 else
                (if s < 80 then
                  0x103005d5848309eff447fce41b49a2 else
                  0x10244dd2689e4a01)))))))

theorem fork4_valid : fork4.valid = true := by decide +kernel

def fork5 : Block where
  ops := [
    ⟨-22871413851,[(true,3,1),(true,2,0)],112,false,true,true,(3,1)⟩,
    ⟨-69096430778,[(false,3,1),(true,2,0)],113,false,true,true,(3,1)⟩,
    ⟨-220544030493,[(false,3,1),(false,2,0)],123,false,true,true,(3,1)⟩,
    ⟨-5158932791134,[(false,2,0)],2,true,true,true,(1,1)⟩,
    ⟨-456479357832,[(true,3,2)],7,false,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xf636fc63d30a001 else
                0xf636fc63d30a121) else
              (if s < 3 then
                0xf616cf74199624ffdfd310468c14ffdfd310468c043 else
                (if s < 4 then
                  0xff994d1a51c636f69daf498144062 else
                  0xff994d1a51c648f69daf498144182))) else
            (if s < 7 then
              (if s < 6 then
                0xff79202a98525affdfd310468c4affdfd310468c3af69daf4981442a4 else
                0xff994d1a51c66cf69daf4981440c2) else
              (if s < 8 then
                0xff994d1a51c67ef69daf4981441e2 else
                (if s < 9 then
                  0xff6e79ae6f9c90ffd52c941dd680ffd52c941dd670fff55983d74a60fff55983d74a50fff55983d74a40f69308cd588e30fff55983d74a20fff55983d74a109 else
                  0xf636fc63d30a021)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffdfd310468c24f616cf74199614ffdfd310468c043 else
                0xf636fc63d30a261) else
              (if s < 13 then
                0xff994d1a51c638f69daf498144082 else
                (if s < 14 then
                  0xffdfd310468c5aff79202a98524affdfd310468c3af69daf4981441a4 else
                  0xff994d1a51c65cf69daf4981442c2))) else
            (if s < 17 then
              (if s < 16 then
                0xff994d1a51c66ef69daf4981440e2 else
                0xffd52c941dd690ff6e79ae6f9c80ffd52c941dd670fff55983d74a60fff55983d74a50fff55983d74a40fff55983d74a30f69308cd588e20fff55983d74a109) else
              (if s < 18 then
                0xff994d1a51c692f69daf498144322 else
                (if s < 19 then
                  0xff2b6f6b88f06cff2b6f6b88f048ff0b427bcf7c24ffdfd310468c14f616cf741996045 else
                  0xff2b6f6b88f06eff2b6f6b88f04aff2b6f6b88f026f636fc63d30a164))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xff2b6f6b88f070ff2b6f6b88f04cf5626bcf5bfa283 else
                0xff2b6f6b88f072ffdfd310468c5aff2b6f6b88f04effdfd310468c4aff79202a98523aff2b6f6b88f02af69daf4981440a7) else
              (if s < 23 then
                0xff2b6f6b88f074ff2b6f6b88f050ff994d1a51c64cff2b6f6b88f02cf69daf4981441c5 else
                (if s < 24 then
                  0xff2b6f6b88f076ff994d1a51c65eff2b6f6b88f052f5c91eb50a342e4 else
                  0xffd52c941dd690ffd52c941dd680ff2b6f6b88f078ff6e79ae6f9c70fff55983d74a60ff2b6f6b88f054fff55983d74a50fff55983d74a40ff20c8ef603a30fff55983d74a20f69308cd588e10b))) else
            (if s < 27 then
              (if s < 26 then
                0xff994d1a51c682ff2b6f6b88f07aff2b6f6b88f056ff2b6f6b88f032f69daf498144225 else
                0xff994d1a51c694ff2b6f6b88f07cff2b6f6b88f058f5c91eb50a34344) else
              (if s < 28 then
                0xf69daf49814436ff994d1a51c6062 else
                (if s < 29 then
                  0xf69daf49814448ff994d1a51c6182 else
                  0xf69daf4981445aff79202a98522affdfd310468c1affdfd310468c0a4)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xf636fc63d30a3c1 else
                0xf636fc63d30a4e1) else
              (if s < 33 then
                0xfff55983d74a90fff55983d74a80fff55983d74a70f60c28f7f0e060ffd52c941dd650ffd52c941dd640fff55983d74a30fff55983d74a20fff55983d74a109 else
                (if s < 34 then
                  0xff994d1a51c672f69daf498144422 else
                  0xff994d1a51c684f69daf498144542))) else
            (if s < 37 then
              (if s < 36 then
                0xff79202a985296ffdfd310468c86ffdfd310468c76f69daf498144664 else
                0xff2b6f6b88f06cff2b6f6b88f048f69daf49814438ff2b6f6b88f024ff994d1a51c6085) else
              (if s < 38 then
                0xff2b6f6b88f06ef5c91eb50a344affdfd310468c2aff2b6f6b88f026ff79202a98521affdfd310468c0a6 else
                (if s < 39 then
                  0xff2b6f6b88f070f69daf4981445cff2b6f6b88f04cff994d1a51c62cff2b6f6b88f0285 else
                  0xff2b6f6b88f072ff2b6f6b88f04ef636fc63d30a3eff2b6f6b88f02a4)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xfff55983d74a90fff55983d74a80ff2b6f6b88f074fff55983d74a70ffd52c941dd660f537986379d050ffd52c941dd640fff55983d74a30ff2b6f6b88f02cfff55983d74a20fff55983d74a10b else
                0xff2b6f6b88f076f636fc63d30a62ff2b6f6b88f052ff2b6f6b88f02e4) else
              (if s < 43 then
                0xff2b6f6b88f078ff994d1a51c674ff2b6f6b88f054f69daf49814444ff2b6f6b88f0305 else
                (if s < 44 then
                  0xffdfd310468c96ff79202a985286ff2b6f6b88f07affdfd310468c76f5c91eb50a3456ff2b6f6b88f0326 else
                  0xff994d1a51c698ff2b6f6b88f07cf69daf49814468ff2b6f6b88f058ff2b6f6b88f0345))) else
            (if s < 47 then
              (if s < 46 then
                0xf69daf4981443affdfd310468c2affdfd310468c1aff79202a98520a4 else
                0xf69daf4981444cff994d1a51c61c2) else
              (if s < 48 then
                0xf69daf4981445eff994d1a51c62e2 else
                (if s < 49 then
                  0xfff55983d74a90fff55983d74a80fff55983d74a70ffd52c941dd660ffd52c941dd650f60c28f7f0e040fff55983d74a30fff55983d74a20fff55983d74a109 else
                  0xf636fc63d30a521)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xf636fc63d30a641 else
                0xffdfd310468c96ffdfd310468c86ff79202a985276f69daf498144464) else
              (if s < 53 then
                0xff994d1a51c688f69daf498144582 else
                (if s < 54 then
                  0xff994d1a51c69af69daf4981446a2 else
                  0xf5c91eb50a346cff2b6f6b88f048ff2b6f6b88f024ff994d1a51c60c4))) else
            (if s < 57 then
              (if s < 56 then
                0xf69daf4981447eff2b6f6b88f06eff2b6f6b88f04aff2b6f6b88f026ff994d1a51c61e5 else
                0xf69308cd588e90fff55983d74a80ff20c8ef603a70fff55983d74a60fff55983d74a50ff2b6f6b88f04cfff55983d74a40ff6e79ae6f9c30ff2b6f6b88f028ffd52c941dd620ffd52c941dd610b) else
              (if s < 58 then
                0xf5c91eb50a3472ff2b6f6b88f04eff994d1a51c642ff2b6f6b88f02a4 else
                (if s < 59 then
                  0xf69daf49814484ff2b6f6b88f074ff994d1a51c654ff2b6f6b88f050ff2b6f6b88f02c5 else
                  0xf69daf49814496ff2b6f6b88f076ff79202a985266ffdfd310468c56ff2b6f6b88f052ffdfd310468c46ff2b6f6b88f02e7))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xf5626bcf5bfa78ff2b6f6b88f054ff2b6f6b88f0303 else
                0xf636fc63d30a8aff2b6f6b88f07aff2b6f6b88f056ff2b6f6b88f0324) else
              (if s < 63 then
                0xf616cf7419969cffdfd310468c8cff0b427bcf7c7cff2b6f6b88f058ff2b6f6b88f0345 else
                (if s < 64 then
                  0xf69daf4981446eff994d1a51c60e2 else
                  0xfff55983d74a90f69308cd588e80fff55983d74a70fff55983d74a60fff55983d74a50fff55983d74a40ffd52c941dd630ff6e79ae6f9c20ffd52c941dd6109))) else
            (if s < 67 then
              (if s < 66 then
                0xf69daf49814492ff994d1a51c6322 else
                0xf69daf49814474ff994d1a51c6442) else
              (if s < 68 then
                0xf69daf49814486ffdfd310468c66ff79202a985256ffdfd310468c464 else
                (if s < 69 then
                  0xf69daf49814498ff994d1a51c6682 else
                  0xf636fc63d30a7a1)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffdfd310468c9cf616cf7419968cffdfd310468c7c3 else
                0xf636fc63d30a9e1) else
              (if s < 73 then
                0xfff55983d74a90fff55983d74a80f69308cd588e70fff55983d74a60fff55983d74a50fff55983d74a40ffd52c941dd630ffd52c941dd620ff6e79ae6f9c109 else
                (if s < 74 then
                  0xf69daf49814482ff994d1a51c6222 else
                  0xf69daf49814494ff994d1a51c6342))) else
            (if s < 78 then
              (if s < 76 then
                0xf69daf49814476ffdfd310468c66ffdfd310468c56ff79202a9852464 else
                (if s < 77 then
                  0xf69daf49814488ff994d1a51c6582 else
                  0xf69daf4981449aff994d1a51c66a2)) else
              (if s < 79 then
                0xffdfd310468c9cffdfd310468c8cf616cf7419967c3 else
                (if s < 80 then
                  0xf636fc63d30a8e1 else
                  0xf636fc63d30aa01)))))))

theorem fork5_valid : fork5.valid = true := by decide +kernel

def fork6 : Block where
  ops := [
    ⟨-4420428158,[(true,3,2),(true,1,0)],115,false,true,true,(3,2)⟩,
    ⟨742137061,[(false,3,2),(true,1,0)],116,false,true,true,(3,2)⟩,
    ⟨-46632605709,[(false,3,2),(false,1,0)],124,false,true,true,(3,2)⟩,
    ⟨-3352731737545,[(true,1,0)],3,true,true,true,(1,1)⟩,
    ⟨-1133428722957,[(false,2,0)],8,false,true,true,(3,1)⟩,
    ⟨367395478748,[(false,3,0)],10,true,true,true,(3,2)⟩,
    ⟨368091170462,[(true,3,0)],11,true,true,true,(3,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfe8592ae6f84001 else
                0x100ab14f439b836fdf034c465e612ffea48f5cfe6063) else
              (if s < 3 then
                0x101567cd746f46d00ab67e30d3c38fdf034c465e624f9d164a94e1e0cf9e71bb37e3808fa9283968b74046 else
                (if s < 4 then
                  0xfe9b49b89f9e06ffea48f5cfe6022 else
                  0x100ab14f439b83cfdf034c465e618f9e71bb37e380cf9d164a94e1e08f9e71bb37e38045))) else
            (if s < 7 then
              (if s < 6 then
                0x101567cd746f47300ab67e30d3c3efdf034c465e62affea48f5cfe60f00ab67e30d3c0a5 else
                0xf882656c1dd60cf9e71bb37e3808f9d164a94e1e043) else
              (if s < 8 then
                0x100ab14f439b842fdf034c465e61effea48f5cfe60a3 else
                (if s < 9 then
                  0x101567cd746f47900ab67e30d3c44fdf034c465e6310095b0d8dd22104 else
                  0xffea48f5cfe63700ab14f439b812fdf034c465e6023)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x100ab14f439b848ffea48f5cfe63cfdf034c465e6143 else
                0x101567cd746f47f00ab67e30d3c4affeaa16e09b0430000587839ca3f0000587839ca3afdf034c465e626f9e6c33b446e1ef9e6c33b446e1afa922b1e51aa169) else
              (if s < 13 then
                0xffea48f5cfe63900ab14f439b818fdf034c465e6083 else
                (if s < 14 then
                  0x100ab14f439b84f0000587839ca42ffeaa16e09b03f0000587839ca3af9e6c33b446e1ef7d6f7ffaa541af9e6c33b446e167 else
                  0x101567cd746f48500ab67e30d3c50ffea48f5cfe644fdf034c465e62d00ab67e30d3c1c5))) else
            (if s < 17 then
              (if s < 16 then
                0x10000587839ca430000587839ca3effeaa16e09b03afa91d82f7e261ef9e6c33b446e1af9e6c33b446e16fdf034c465e60e7 else
                0x100ab14f439b854ffea48f5cfe640fdf034c465e6203) else
              (if s < 18 then
                0x101567cd746f48b00ab67e30d3c56ffea48f5cfe646fdf034c465e63300ab67e30d3c225 else
                (if s < 19 then
                  0xffea48f5cfe66d00ab14f439b824fdf034c465e6043 else
                  0xffea48f5cfe67300ab14f439b85afdf034c465e6163))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x101567cd746f490ffe8927946b478fffe498376ce74fffe498376ce7100ab67e30d3c5cfffdf10b3d0454fffdf10b3d0450fffdf10b3d044cf9e4b446817230f9e4b44681722cf88050edf49428b else
                0xffea48f5cfe66f00ab14f439b82afdf034c465e60a3) else
              (if s < 23 then
                0xfffe498376ce78ffe8927946b474fffe498376ce7100ab14f439b860fffdf10b3d0454fffdf10b3d0450fffdf10b3d044cf9e4b446817230f9e4b44681722cf9e4b446817228fdf034c465e61cb else
                (if s < 24 then
                  0x101567cd746f496ffea48f5cfe67b00ab67e30d3c62fe9b9ca773222e4 else
                  0xfffe498376ce78fffe498376ce74ffe8927946b470fffdf10b3d0454fffdf10b3d0450fffdf10b3d044cfa8fc93abb2a30f9e4b44681722cf9e4b446817228fdf034c465e610a))) else
            (if s < 27 then
              (if s < 26 then
                0xffea48f5cfe67700ab14f439b866fdf034c465e6223 else
                0x101567cd746f49cffea48f5cfe67d00ab67e30d3c68fe9b9ca77322344) else
              (if s < 28 then
                0xfdf034c465e636ffea48f5cfe61300ab14f439b8023 else
                (if s < 29 then
                  0x100ab67e30d3c6cfdf034c465e64901567cd746f438ffea48f5cfe61900ab67e30d3c045 else
                  0x100ab14f439b86efdf034c465e65af9e6c33b446e42f9e6c33b446e3ef9e6c33b446e3affeaa16e09b01f0000587839ca1b0000587839ca168)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfdf034c465e63cffea48f5cfe61500ab14f439b8083 else
                0x100ab67e30d3c72fdf034c465e64ef9e6c33b446e42fb3d40128b623ef9e6c33b446e3b0000587839ca1effeaa16e09b01b0000587839ca1700ab67e30d3c0a9) else
              (if s < 33 then
                0x100ab14f439b874fdf034c465e660ffea48f5cfe6203 else
                (if s < 34 then
                  0xf7d6f7ffaa5442f9e6c33b446e3ef9e6c33b446e3b0000587839ca1f0000587839ca1affeaa16e09b01700ab14f439b80e7 else
                  0x100ab67e30d3c78fdf034c465e65501567cd746f444ffea48f5cfe61d00ab67e30d3c105))) else
            (if s < 37 then
              (if s < 36 then
                0x100ab14f439b87afdf034c465e666ffea48f5cfe6223 else
                0xffea48f5cfe648fdf034c465e63900ab14f439b8143) else
              (if s < 38 then
                0x100ab67e30d3c7effea48f5cfe64eff46b19bacda4b00ab67e30d3c164 else
                (if s < 39 then
                  0x100ab14f439b880fffdf10b3d0478fffdf10b3d0474fffdf10b3d0470fdf034c465e65cf9cf55b48b2254f9e50cbebb3c50f9e50cbebb3c4cfffdf10b3d0430fffdf10b3d042cfffdf10b3d0428b else
                  0xffea48f5cfe64afdf034c465e63f00ab14f439b81a3)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x100ab67e30d3c84fffdf10b3d0478fffdf10b3d0474fffdf10b3d0470f9e50cbebb3c54f916075037fc50f9e50cbebb3c4cfffdf10b3d0430fffdf10b3d042cfffdf10b3d042900ab67e30d3c1cb else
                0x100ab14f439b886fdf034c465e662ffea48f5cfe6563) else
              (if s < 43 then
                0xfffdf10b3d0478fffdf10b3d0474fffdf10b3d0470f9e50cbebb3c54f9e50cbebb3c50f9cf55b48b224cfdf034c465e644fffdf10b3d0430fffdf10b3d042cfffdf10b3d042900ab14f439b820b else
                (if s < 44 then
                  0x100ab67e30d3c8aff46b19bacda56ffea48f5cfe65300ab67e30d3c224 else
                  0x100ab14f439b88cfdf034c465e668ffea48f5cfe6583))) else
            (if s < 47 then
              (if s < 46 then
                0xffea48f5cfe67efdf034c465e63b00ab14f439b8263 else
                0x100ab67e30d3c90ffea48f5cfe68501567cd746f45cfdf034c465e64d00ab67e30d3c285) else
              (if s < 48 then
                0x100ab14f439b892ffeaa16e09b08b0000587839ca870000587839ca82f9e6c33b446e66f9e6c33b446e62f7d6f7ffaa545e7 else
                (if s < 49 then
                  0xffea48f5cfe680fdf034c465e64100ab14f439b82c3 else
                  0x100ab67e30d3c970000587839ca8affeaa16e09b0870000587839ca82f9e6c33b446e66fb3d40128b6262f9e6c33b446e5efdf034c465e65300ab67e30d3c2e9)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x100ab14f439b898ffea48f5cfe68cfdf034c465e6643 else
                0x10000587839ca8b0000587839ca86ffeaa16e09b082f9e6c33b446e66f9e6c33b446e62f9e6c33b446e5efdf034c465e64700ab14f439b8328) else
              (if s < 53 then
                0x100ab67e30d3c9cffea48f5cfe68901567cd746f468fdf034c465e65900ab67e30d3c345 else
                (if s < 54 then
                  0x100ab14f439b89effea48f5cfe68efdf034c465e66a3 else
                  0xfe9b9ca773226d00ab67e30d3c38ffea48f5cfe62501567cd746f4044))) else
            (if s < 57 then
              (if s < 56 then
                0xfdf034c465e67f00ab14f439b83affea48f5cfe62a3 else
                0xfdf034c465e690f9e4b446817278f9e4b446817274fa8fc93abb2a70fffdf10b3d0454fffdf10b3d0450fffdf10b3d044cffe8927946b430fffe498376ce2cfffe498376ce28a) else
              (if s < 58 then
                0xfe9b9ca773227300ab67e30d3c3effea48f5cfe62701567cd746f40a4 else
                (if s < 59 then
                  0xfdf034c465e684f9e4b446817278f9e4b446817274f9e4b446817270fffdf10b3d0454fffdf10b3d0450fffdf10b3d044d00ab14f439b840fffe498376ce30ffe8927946b42cfffe498376ce28b else
                  0xfdf034c465e69700ab14f439b876ffea48f5cfe6323))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xf88050edf49478f9e4b446817274f9e4b446817270fffdf10b3d0454fffdf10b3d0450fffdf10b3d044d00ab67e30d3c44fffe498376ce30fffe498376ce2cffe8927946b42901567cd746f410b else
                0xfdf034c465e68b00ab14f439b846ffea48f5cfe62e3) else
              (if s < 63 then
                0xfdf034c465e69d00ab14f439b87cffea48f5cfe6343 else
                (if s < 64 then
                  0x100ab67e30d3c7efdf034c465e66effea48f5cfe65b00ab67e30d3c4b01567cd746f4165 else
                  0xfdf034c465e680ffea48f5cfe66100ab14f439b84c3))) else
            (if s < 67 then
              (if s < 66 then
                0xfdf034c465e692f9e6c33b446e8af9e6c33b446e86fa91d82f7e2682ffeaa16e09b0670000587839ca630000587839ca5e7 else
                0x100ab67e30d3c84fdf034c465e674ffea48f5cfe65d00ab67e30d3c5101567cd746f41c5) else
              (if s < 68 then
                0xf9e6c33b446e8af7d6f7ffaa5486f9e6c33b446e830000587839ca66ffeaa16e09b0630000587839ca5f00ab14f439b8527 else
                (if s < 69 then
                  0xfdf034c465e69900ab14f439b888ffea48f5cfe6683 else
                  0xfa922b1e51aa8af9e6c33b446e86f9e6c33b446e82fdf034c465e67b0000587839ca670000587839ca62ffeaa16e09b05f00ab67e30d3c5701567cd746f4229)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfdf034c465e68cffea48f5cfe66500ab14f439b8583 else
                0xfdf034c465e69f00ab14f439b88effea48f5cfe66a3) else
              (if s < 73 then
                0x10095b0d8dd2290fdf034c465e67100ab67e30d3c5d01567cd746f4284 else
                (if s < 74 then
                  0xffea48f5cfe696fdf034c465e68300ab14f439b85e3 else
                  0xf9d164a94e1e9cf9e71bb37e3898f882656c1dd6943))) else
            (if s < 78 then
              (if s < 76 then
                0x100ab67e30d3c96ffea48f5cfe692fdf034c465e67700ab67e30d3c6301567cd746f42e5 else
                (if s < 77 then
                  0xf9e71bb37e389cf9d164a94e1e98f9e71bb37e3894fdf034c465e68900ab14f439b8645 else
                  0xffea48f5cfe69efe9b49b89f9e9a2)) else
              (if s < 79 then
                0xfa9283968b749cf9e71bb37e3898f9d164a94e1e94fdf034c465e67d00ab67e30d3c6901567cd746f4346 else
                (if s < 80 then
                  0xffea48f5cfe69afdf034c465e68f00ab14f439b86a3 else
                  0xfe8592ae6f84a01)))))))

theorem fork6_valid : fork6.valid = true := by decide +kernel

def fork7 : Block where
  ops := [
    ⟨-121038580455,[(false,3,1),(false,1,0),(true,1,2)],18,true,true,false,(1,1)⟩,
    ⟨-18508332430,[(false,1,3),(true,1,2),(false,0,1)],19,true,false,false,(1,1)⟩,
    ⟨81325203854,[(false,3,1),(false,1,2),(true,1,0)],22,false,false,true,(1,1)⟩,
    ⟨-209355835078,[(false,1,2),(true,1,3),(false,0,1)],23,false,false,false,(1,1)⟩,
    ⟨-208955569199,[(true,0,1),(false,1,3),(true,1,2)],38,true,false,false,(1,1)⟩,
    ⟨-358291710028,[(false,1,0),(true,1,2),(true,3,1)],39,true,true,false,(1,1)⟩,
    ⟨204675511240,[(true,0,1),(false,1,2),(true,1,3)],42,false,false,false,(1,1)⟩,
    ⟨202295466935,[(false,1,2),(true,1,0),(true,3,1)],43,false,false,true,(1,1)⟩,
    ⟨-249650375109,[(false,2,1),(false,1,3),(true,1,0)],66,true,false,true,(1,1)⟩,
    ⟨358562967607,[(false,1,0),(true,1,3),(true,2,1)],87,true,true,true,(1,1)⟩,
    ⟨164663397583,[(false,1,2),(false,1,0),(true,1,2)],24,true,true,false,(1,1)⟩,
    ⟨697360602460,[(false,1,2),(true,1,0),(false,1,0)],25,false,false,true,(1,1)⟩,
    ⟨330677922525,[(false,1,0),(true,1,2),(false,1,2)],25,true,true,false,(1,1)⟩,
    ⟨-295402868838,[(false,1,0),(true,1,3),(false,3,1)],65,true,true,true,(1,1)⟩,
    ⟨487230928402,[(false,1,2),(false,1,0)],126,true,true,false,(1,1)⟩,
    ⟨-1359448280351,[(false,2,1)],2,false,true,true,(2,1)⟩,
    ⟨-701278085087,[(true,2,1)],3,false,true,true,(2,1)⟩,
    ⟨851324355275,[(false,2,0)],4,true,true,true,(2,1)⟩,
    ⟨322231515067,[(true,2,0)],5,true,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfff6455c577c001 else
                0x101fddeff7ba81300717139f61206fd86f522e5c2023) else
              (if s < 3 then
                0xff27b86e7cec6cffcaf23cbbac48ff96e6842b053cffc5dfad963b3903becdb75ab02500aaa2333cfc19014b5a47e66015012e26e96b380d007b2cf80d2508ff135c106f8204a else
                (if s < 4 then
                  0xfdf8665cdbd413018c6dc585960700717139f612023 else
                  0xffc5dfad963b6cffc5dfad963b3900dba3fe83b925022435b3887718feadb3a752be15002656b40ccf0d007b2cf80d25047))) else
            (if s < 7 then
              (if s < 6 then
                0x1002f19bfdbb77eff32bf010afa6effe3d189d5195b0012eb49b0d04effcaf23cbbac4afff6c0e5f6a742ff7abc2070dc3f0012ef5c218e3b02227ac2f50c2b00dcdd6c0cd2270108c895bd601f019ec48eb6211afdef32bed15917000846b9aa620f00960cfd6f760af else
                0xffd49450360c6cffd49450360c38fd99f8df5b3024fedfc7d74d111900c1caab324b1500928c50df760d002656b40ccf09012e26e96b38048) else
              (if s < 8 then
                0x1000eb4a29fd1730012eb49b0d05b0012eb49b0d04b000eb4a29fd13f0012eb49b0d03b006b035100a32afc40664626042701b2c47992651efed959ee57a21b0097c7ee02e116feb9712340420f000846b9aa620ac else
                (if s < 9 then
                  0x10025d69361a090ffe3d189d519850012eb49b0d0810004766c1611790011f03fa12774ff579a8a5cf171002f19bfdbb760ffff00e37f9954ffff00e37f9950ffc9f3203b454d000eb4a29fd144ff67ccc44f4e41034a2d07496531008d953377ff2cfdaad8e5aad529008f9f147a0720ff59eb189b561cff600b94047c112 else
                  0xfdf8665cdbd40701fddeff7ba8022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffd75eb77ddd6cfffbb0d1427248ffdbade63b6b3d00c28d4931de2500a240b476081902227ac2f50c1500c1caab324b0cfeadb3a752be09014b5a47e660049 else
                0xffbb389def9a7eff9521190f757300666b60d1c55affddf60e190b4f0012ef5c218e4b00195bb2467242ff8bbf5b2c763effd8cf09b7c93b00e31093c4a82b01b2c479926526ffbb389def9a1f00c8b4a2622b1b0097c7ee02e10efdef32bed1590ae) else
              (if s < 13 then
                0x100537c04b0376d00537c04b03738feea409dc03824fc40664626041900a240b4760814fedfc7d74d110d022435b388770900aaa2333cfc048 else
                (if s < 14 then
                  0x1002f19bfdbb77f00195bb2467272ffa844f7a2266effda926fcbc05b0012eb49b0d04efff271b739194afff6c0e5f6a742ffd8df34c7b43f0009b04218353b018568dc6faf2aff2876993a602700f7ce623de21f017128a321441b00c8b4a2622b16fed959ee57a20f019ec48eb6210b0 else
                  0xffe3d189d51990ff9f0a27c4b3810022d54bbc0878ff9e9ab2850b74ffb32ad0e0ea7100537c04b0375cff9538f4a20c54ff732f02bb1750ff9538f4a20c4d00a6f809606e450042adebc37d3101c2d0660d822cfeaf211e58e2290079a7c8908920fc40664626041cff59eb189b56110))) else
            (if s < 17 then
              (if s < 16 then
                0xffbb389def9a7effc5dfad963b72ffbf838281425aff7abc2070dc4affc5dfad963b3effbf838281423afe586cd116d52b0097c7ee02e12700f7ce623de21affbb389def9a1701b2c47992650f0108c895bd600ac else
                0x10012eb49b0d090ff9f0a27c4b385002668826a6f79004296f8955674ffeadbf0377c71000ac7a6172261002fa79c73c854ffc68e209ecd51002b586db63a4cff88420c9b1f4101972c48145130feca6be7a4f82d011ab44cb6732902227ac2f50c210079a7c890891d008f9f147a07110) else
              (if s < 18 then
                0x1002f19bfdbb796ffbb389def9a8b002f19bfdbb786ffbb389def9a82fffe5b2b54f176ff7273d3f5ef66ffc5dfad963b6300195bb246725eff67ccc44f4e56ffddf60e190b530000102b0feb4701fddeff7ba832fdc7a7c8550e2eff76713bdf3422e else
                (if s < 19 then
                  0xfffa1c27a74e6cfffbb0d1427248ffdbade63b6b3d0022bd70297138ffa87eb8348824feea409dc0381900c28d4931de14fd99f8df5b300d00dba3fe83b90903becdb75ab004a else
                  0x10022bd70297172ffe3d189d5195affe3d189d5194b0022bd7029713effe3d189d5193b0048aec1ed4f2afeb971234042270097c7ee02e11eff2876993a601b01b2c479926516fc40664626040f00dcdd6c0cd20ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10004766c1611910022d54bbc0885002668826a6f80ff6fecc996fa78ff9538f4a20c74ffbba1770c7b70ffeae03a636260ffcf59470bd15cff9e9ab2850b54ffce5a2a8b6a50ffcf59470bd14cffb7f664cb7d45002fa79c73c841010c4f8b2df930fff5affb18a02d00313edef71829011ab44cb67320feaf211e58e21cfdaad8e5aad5113 else
                0xfffe5b2b54f17effa844f7a2266effdf825b178b5b0012eb49b0d04effc6a30dfe1e4afff6c0e5f6a742ffbf838281423f000ea02d64003b00960cfd6f762b0048aec1ed4f26fe586cd116d51f018568dc6faf1b00e31093c4a817006b035100a30f02227ac2f50c0af) else
              (if s < 23 then
                0x10011f03fa12790ff9e9ab2850b85004296f8955680ff9538f4a20c79004296f8955671002b586db63a60ffcf59470bd15cffc9f3203b4550ff9538f4a20c45002b586db63a4100d2058ac92430fff5affb18a028feca6be7a4f82101c2d0660d821d008d953377ff10f else
                (if s < 24 then
                  0x1000eb4a29fd192ff9521190f758b00195bb2467286ffc5dfad963b830022bd7029717afffbb0d1427266ffbb389def9a62ff9a33a834e656fffbb0d1427246fffbeb435ee633018c6dc585962efdc7a7c8550e22c else
                  0xff579a8a5cf190ffb32ad0e0ea84ffeadbf0377c80ffbba1770c7b79004296f8955674ffd5b7e06ef871005ec15c4f7f60ff59d35074a55d002fa79c73c855002ea87ff36151002b586db63a4cff9538f4a20c44ffdc3bc2d37c41001f40b59eee3100d2058ac9242d010c4f8b2df92901972c481451210042adebc37d1d034a2d074965113))) else
            (if s < 27 then
              (if s < 26 then
                0xff32bf010afa96ffa844f7a22686ffa844f7a22677002f19bfdbb766ff8a7a0968d463002f19bfdbb757002f19bfdbb746fd86f522e5c232fffbeb435ee62f01fddeff7ba822a else
                0xff27b86e7cec9cffc5dfad963b98ffd49450360c94ffd75eb77ddd8d00537c04b03788fffa1c27a74e7cff8a7a0968d468ffbb389def9a64ffcf416b793a58ff0b396f292434a) else
              (if s < 28 then
                0xfff6455c577c361 else
                (if s < 29 then
                  0xff8a7a0968d46d01cd206af4e249002ca9d7e5ac3cfd86f522e5c2390022bd7029712500537c04b03718ffd49450360c0cffc5dfad963b08ffc5dfad963b049 else
                  0xff7273d3f5ef7efffbb0d1427273002f19bfdbb76f03a99e8ff8265b001b999c59d24f00fe4a995b0d4b018723cd031a4300d177ae31133eff61bdfcfff03b000ea02d64002affe3d189d51926ffbf838281421f0009b04218351affd8cf09b7c9170012eb49b0d00f0012ef5c218e0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xffbb389def9a6cfdf8665cdbd449018c6dc585963d002ca9d7e5ac38ffdbade63b6b24ffdbade63b6b14ff96e6842b05047 else
                0xffc5dfad963b7effbb389def9a72ff8a7a0968d46f00f7ce623de25b022435b388774efe5eff241c5c4b002656b40ccf42ff76713bdf343f00d177ae31133affbf838281422b0022bd70297126ffc5dfad963b1effd8df34c7b41aff8bbf5b2c7617000eb4a29fd10eff7abc2070dc0b0) else
              (if s < 33 then
                0x1002f19bfdbb791000ac7a6172280ffeae03a636279002b586db63a75005ec15c4f7f7102227ac2f50c6100a240b476085d01566620e0c4550183301657fb50fe6bea09d0744cffec08186f904500960cfd6f7640ffdc3bc2d37c31002b586db63a2d002fa79c73c828ff88420c9b1f20ff67ccc44f4e111 else
                (if s < 34 then
                  0x100195bb246727efdc78a13291e5afedfc7d74d114f0108b79146ab4b00928c50df7643002656b40ccf3f018723cd031a3afff6c0e5f6a72afff6c0e5f6a71b00195bb2467216fff6c0e5f6a70ab else
                  0x100537c04b03784ffcf59470bd178ffcf59470bd174ff59d35074a57100a240b4760860fc40664626045d01821dc09e3654ff336c9d890f51003662a087ec4cfeb97123404244ffec08186f9040ff9538f4a20c30ff9538f4a20c2cffb7f664cb7d2900a6f809606e1d000eb4a29fd1110))) else
            (if s < 37 then
              (if s < 36 then
                0xffe3d189d519970012eb49b0d09300666b60d1c58affda926fcbc086ffbf8382814282ffe3d189d5197affdf825b178b7703a99e8ff8266700f7ce623de262fdc78a13291e5f013686f2ca8a56feaeb40b8d4552ffe97a02057247002f19bfdbb732fffbb0d142722f0000102b0feb230 else
                0xffcf416b793a6cfdf8665cdbd43d01cd206af4e238fffbb0d1427224fffbb0d1427214ffcaf23cbbac046) else
              (if s < 38 then
                0xff67ccc44f4e7eff9a33a834e673002f19bfdbb76f013686f2ca8a5b0044aa305c204f02227ac2f50c4b0108b79146ab42fe5eff241c5c3f00fe4a995b0d3affc6a30dfe1e2affe3d189d51926ff7abc2070dc1efff271b739191b0012ef5c218e170012eb49b0d00effcaf23cbbac0b0 else
                (if s < 39 then
                  0xffff00e37f9990ff9538f4a20c85002fa79c73c880ff9e9ab2850b79002fa79c73c87101566620e0c46101821dc09e365d00a0848f998d51003662a087ec44fe6bea09d07441002b586db63a30ffcf59470bd129002b586db63a20ff9538f4a20c1cffc9f3203b4510f else
                  0xffddf60e190b7efeaeb40b8d455afc40664626044f0044aa305c204afedfc7d74d1143022435b388773f001b999c59d23b0012eb49b0d02b0012eb49b0d01affddf60e190b170012eb49b0d00ab)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffff00e37f9990ff732f02bb1784ffc68e209ecd80ffce5a2a8b6a78ffc9f3203b4575002ea87ff361710183301657fb60ff336c9d890f5d00a0848f998d550053151c680a5100a0848f998d4cff336c9d890f450183301657fb41002ea87ff36130ffc9f3203b452cffce5a2a8b6a28ffc68e209ecd20ff732f02bb171cffff00e37f99113 else
                0x10012eb49b0d096ffddf60e190b8b0012eb49b0d0870012eb49b0d077001b999c59d267022435b3887762fedfc7d74d115f0044aa305c2056fc406646260452feaeb40b8d4546ffddf60e190b22b) else
              (if s < 43 then
                0xffc9f3203b4590ff9538f4a20c85002b586db63a80ffcf59470bd179002b586db63a70fe6bea09d07461003662a087ec5d00a0848f998d5101821dc09e364501566620e0c441002fa79c73c830ff9e9ab2850b29002fa79c73c820ff9538f4a20c1cffff00e37f9910f else
                (if s < 44 then
                  0xffcaf23cbbac970012eb49b0d0930012ef5c218e8afff271b7391986ff7abc2070dc82ffe3d189d5197affc6a30dfe1e7700fe4a995b0d66fe5eff241c5c630108b79146ab5f02227ac2f50c570044aa305c2053013686f2ca8a47002f19bfdbb732ff9a33a834e62eff67ccc44f4e230 else
                  0xffcaf23cbbac9cfffbb0d142728cfffbb0d142727d01cd206af4e268fdf8665cdbd464ffcf416b793a346))) else
            (if s < 47 then
              (if s < 46 then
                0x10000102b0feb7efffbb0d1427273002f19bfdbb76effe97a0205725afeaeb40b8d454f013686f2ca8a4afdc78a13291e4300f7ce623de23f03a99e8ff8263affdf825b178b2affe3d189d51926ffbf838281421effda926fcbc01b00666b60d1c5170012eb49b0d00effe3d189d5190b0 else
                0x1000eb4a29fd19100a6f809606e84ffb7f664cb7d78ff9538f4a20c74ff9538f4a20c70ffec08186f9060feb9712340425d003662a087ec54ff336c9d890f5101821dc09e364cfc40664626044500a240b4760840ff59d35074a530ffcf59470bd12cffcf59470bd12900537c04b0371d0) else
              (if s < 48 then
                0xfff6c0e5f6a79700195bb246728afff6c0e5f6a786fff6c0e5f6a777018723cd031a67002656b40ccf6300928c50df765f0108b79146ab56fedfc7d74d1152fdc78a13291e4700195bb2467222b else
                (if s < 49 then
                  0xff67ccc44f4e90ff88420c9b1f81002fa79c73c879002b586db63a74ffdc3bc2d37c7100960cfd6f7660ffec08186f905cfe6bea09d074550183301657fb5101566620e0c44d00a240b476084502227ac2f50c41005ec15c4f7f31002b586db63a2cffeae03a636229000ac7a6172221002f19bfdbb7111 else
                  0xff7abc2070dc97000eb4a29fd192ff8bbf5b2c768affd8df34c7b486ffc5dfad963b830022bd7029717affbf838281427700d177ae311366ff76713bdf3463002656b40ccf5efe5eff241c5c57022435b388775300f7ce623de246ff8a7a0968d432ffbb389def9a2effc5dfad963b230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff96e6842b059cffdbade63b6b8cffdbade63b6b7d002ca9d7e5ac69018c6dc5859664fdf8665cdbd458ffbb389def9a347 else
                0x10012ef5c218e970012eb49b0d092ffd8cf09b7c98b0009b042183586ffbf8382814282ffe3d189d5197b000ea02d640076ff61bdfcfff06700d177ae311363018723cd031a5f00fe4a995b0d57001b999c59d25303a99e8ff82647002f19bfdbb732fffbb0d142722eff7273d3f5ef230) else
              (if s < 53 then
                0xffc5dfad963b9cffc5dfad963b98ffd49450360c9500537c04b037890022bd7029717cfd86f522e5c269002ca9d7e5ac6501cd206af4e258ff8a7a0968d4349 else
                (if s < 54 then
                  0xfff6455c577c6a1 else
                  0xff0b396f29246cffcf416b793a48ffbb389def9a3cff8a7a0968d438fffa1c27a74e2500537c04b03718ffd75eb77ddd14ffd49450360c0cffc5dfad963b08ff27b86e7cec04a))) else
            (if s < 57 then
              (if s < 56 then
                0x101fddeff7ba87efffbeb435ee672fd86f522e5c26f002f19bfdbb75b002f19bfdbb74aff8a7a0968d43f002f19bfdbb73affa844f7a2262affa844f7a2261aff32bf010afa0aa else
                0x1034a2d074965910042adebc37d8501972c48145181010c4f8b2df97900d2058ac92475001f40b59eee70ffdc3bc2d37c60ff9538f4a20c5d002b586db63a55002ea87ff36151002fa79c73c84cff59d35074a545005ec15c4f7f40ffd5b7e06ef831004296f895562cffbba1770c7b28ffeadbf0377c20ffb32ad0e0ea1cff579a8a5cf1113) else
              (if s < 58 then
                0xfdc7a7c8550e7f018c6dc5859672fffbeb435ee66efffbb0d142725aff9a33a834e64affbb389def9a3efffbb0d142723b0022bd70297126ffc5dfad963b1f00195bb246721aff9521190f7517000eb4a29fd10ec else
                (if s < 59 then
                  0x1008d953377ff9101c2d0660d8284feca6be7a4f880fff5affb18a07900d2058ac92471002b586db63a60ff9538f4a20c5cffc9f3203b4550ffcf59470bd145002b586db63a41004296f8955630ff9538f4a20c29004296f8955620ff9e9ab2850b1d0011f03fa12710f else
                  0x102227ac2f50c97006b035100a39300e31093c4a88b018568dc6faf86fe586cd116d5830048aec1ed4f7b00960cfd6f7677000ea02d640066ffbf8382814262fff6c0e5f6a75effc6a30dfe1e570012eb49b0d052ffdf825b178b46ffa844f7a22632fffe5b2b54f122f))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfdaad8e5aad590feaf211e58e285011ab44cb6738100313edef71878fff5affb18a075010c4f8b2df971002fa79c73c860ffb7f664cb7d5cffcf59470bd154ffce5a2a8b6a50ff9e9ab2850b4cffcf59470bd144ffeae03a636240ffbba1770c7b30ff9538f4a20c2cff6fecc996fa29002668826a6f210022d54bbc081d0004766c1611113 else
                0x100dcdd6c0cd296fc40664626049301b2c47992658aff2876993a60870097c7ee02e182feb9712340427b0048aec1ed4f76ffe3d189d519670022bd70297162ffe3d189d51956ffe3d189d519470022bd7029712ec) else
              (if s < 63 then
                0x103becdb75ab09d00dba3fe83b998fd99f8df5b309500c28d4931de8cfeea409dc03888ffa87eb834887d0022bd70297168ffdbade63b6b64fffbb0d1427258fffa1c27a74e34a else
                (if s < 64 then
                  0xff76713bdf347efdc7a7c8550e7301fddeff7ba86f0000102b0feb5affddf60e190b4eff67ccc44f4e4b00195bb2467242ffc5dfad963b3eff7273d3f5ef3afffe5b2b54f12affbb389def9a1f002f19bfdbb71affbb389def9a17002f19bfdbb70ae else
                  0x1008f9f147a07910079a7c890898502227ac2f50c81011ab44cb67378feca6be7a4f87501972c48145170ff88420c9b1f61002b586db63a54ffc68e209ecd51002fa79c73c84d000ac7a6172240ffeadbf0377c31004296f895562d002668826a6f28ff9f0a27c4b31d0012eb49b0d0110))) else
            (if s < 67 then
              (if s < 66 then
                0x10108c895bd609701b2c479926592ffbb389def9a8b00f7ce623de2870097c7ee02e17afe586cd116d576ffbf8382814266ffc5dfad963b62ff7abc2070dc56ffbf8382814246ffc5dfad963b2effbb389def9a22c else
                0xff59eb189b5690fc4066462604850079a7c8908980feaf211e58e27901c2d0660d82750042adebc37d7100a6f809606e5cff9538f4a20c54ff732f02bb1750ff9538f4a20c4d00537c04b03744ffb32ad0e0ea30ff9e9ab2850b2d0022d54bbc0828ff9f0a27c4b320ffe3d189d519110) else
              (if s < 68 then
                0x1019ec48eb62196fed959ee57a29300c8b4a2622b8b017128a321448700f7ce623de282ff2876993a607b018568dc6faf770009b042183566ffd8df34c7b462fff6c0e5f6a75efff271b73919570012eb49b0d052ffda926fcbc046ffa844f7a2263300195bb246722f002f19bfdbb7230 else
                (if s < 69 then
                  0x100aaa2333cfc9d022435b3887798fedfc7d74d119500a240b476088cfc406646260488feea409dc0387d00537c04b0376900537c04b037348 else
                  0xfdef32bed159970097c7ee02e19300c8b4a2622b86ffbb389def9a8301b2c47992657b00e31093c4a876ffd8cf09b7c966ff8bbf5b2c766300195bb246725f0012ef5c218e56ffddf60e190b5300666b60d1c546ff9521190f752effbb389def9a22e)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1014b5a47e6609cfeadb3a752be9900c1caab324b9502227ac2f50c8d00a240b476088900c28d4931de7cffdbade63b6b64fffbb0d1427258ffd75eb77ddd349 else
                0x101fddeff7ba89efdf8665cdbd49a2) else
              (if s < 73 then
                0xff600b94047c90ff59eb189b5685008f9f147a0780fdaad8e5aad579008d953377ff75034a2d07496570ff67ccc44f4e61000eb4a29fd15cffc9f3203b4554ffff00e37f9950ffff00e37f994d002f19bfdbb740ff579a8a5cf1310011f03fa1272d0004766c1611290012eb49b0d020ffe3d189d5191d0025d69361a0112 else
                (if s < 74 then
                  0x1000846b9aa6296feb971234042930097c7ee02e18afed959ee57a28701b2c479926582fc40664626047b006b035100a3770012eb49b0d067000eb4a29fd1630012eb49b0d0570012eb49b0d047000eb4a29fd12ec else
                  0x1012e26e96b389d002656b40ccf9900928c50df769500c1caab324b8cfedfc7d74d1188fd99f8df5b307cffd49450360c68ffd49450360c348))) else
            (if s < 78 then
              (if s < 76 then
                0x100960cfd6f7697000846b9aa6292fdef32bed1598b019ec48eb621870108c895bd608300dcdd6c0cd27b02227ac2f50c770012ef5c218e66ff7abc2070dc62fff6c0e5f6a75effcaf23cbbac570012eb49b0d052ffe3d189d51946ff32bf010afa33002f19bfdbb722f else
                (if s < 77 then
                  0x1007b2cf80d259d002656b40ccf94feadb3a752be8d022435b388778900dba3fe83b97cffc5dfad963b68ffc5dfad963b347 else
                  0x100717139f6129f018c6dc585969afdf8665cdbd48e3)) else
              (if s < 79 then
                0xff135c106f829d007b2cf80d2599012e26e96b3895014b5a47e6608d00aaa2333cfc8903becdb75ab07cffc5dfad963b68ff96e6842b0564ffcaf23cbbac58ff27b86e7cec34a else
                (if s < 80 then
                  0xfd86f522e5c29f00717139f6129b01fddeff7ba88e3 else
                  0xfff6455c577ca01)))))))

theorem fork7_valid : fork7.valid = true := by decide +kernel

def fork8 : Block where
  ops := [
    ⟨730322665553,[(false,2,0)],4,true,true,false,(0,1)⟩,
    ⟨517197305521,[(true,2,0)],5,true,true,false,(0,1)⟩,
    ⟨273998117137,[(false,1,0)],6,false,true,true,(3,0)⟩,
    ⟨221309196260,[(true,1,0)],7,false,true,true,(3,0)⟩,
    ⟨396149336730,[(false,3,0)],14,false,true,true,(4,1)⟩,
    ⟨400217181658,[(true,3,0)],15,false,true,true,(4,1)⟩,
    ⟨24762182457,[(false,3,2)],16,false,true,true,(4,1)⟩,
    ⟨25083981042,[(true,3,2)],17,false,true,true,(4,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10297acee1e6a001 else
                0x100b878ae5534370154153f00a213007f971ef22207000b87e1d672024) else
              (if s < 3 then
                0x10172d64970e86d00ba5d9b1bb4390244ebf82e042500f0d6b92d621500e6a53ba1ea0d00670e1cafc809021dca52cf50047 else
                (if s < 4 then
                  0x1021815cf2c4807007f971ef222022 else
                  0x100b878ae55343d0154153f00a21900670e1cafc80d00f22d1d785c0900670e1cafc8045))) else
            (if s < 7 then
              (if s < 6 then
                0x10172d64970e87300ba5d9b1bb43f0244ebf82e042b00f0d6b92d621b007f971ef2220f01b6bc361f880a6 else
                0x1027f23ebdc100d00670e1cafc80900e6a53ba1ea043) else
              (if s < 8 then
                0x100b878ae5534430154153f00a21f000b87e1d6720f007f971ef2220a4 else
                (if s < 9 then
                  0x10172d64970e87900ba5d9b1bb4450244ebf82e043100f0d6b92d62210236535511aa105 else
                  0x1000b87e1d6723701380fcd4756130154153f00a2023)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x100b878ae553449000b87e1d6723900f0d6b92d6225007f971ef222190244ebf82e041500f0d6b92d62046 else
                0x10172d64970e87f00ba5d9b1bb44b000b87e1d6723b0154153f00a22700e6a53ba1ea1f00670e1cafc81b01216bb7cb7c167) else
              (if s < 13 then
                0x1000b87e1d6723d00b878ae553419007f971ef222150154153f00a2084 else
                (if s < 14 then
                  0x100b878ae55344f000b87e1d6723f00f0d6b92d622b00670e1cafc81f032b9133cfee1b00670e1cafc81700f0d6b92d620a7 else
                  0x10172d64970e88500ba5d9b1bb451000b87e1d672410154153f00a22d007f971ef2222100ba5d9b1bb41c6))) else
            (if s < 17 then
              (if s < 16 then
                0x1000b87e1d67243011f86cb04fc1f00670e1cafc81b00e6a53ba1ea170154153f00a20e5 else
                0x100b878ae553455000b87e1d6724500f0d6b92d62310244ebf82e0421007f971ef2221d00f0d6b92d62106) else
              (if s < 18 then
                0x10172d64970e88b00ba5d9b1bb457000b87e1d672470154153f00a2330139f4ba0dd6225 else
                (if s < 19 then
                  0x10017362030566d000bae3e59e449023494c4ce9c2500f0d6b92d62150244ebf82e04045 else
                  0x10017362030566f00b878ae55345b000bae3e59e44b007f971ef2222b000bae3e59e4270154153f00a2166))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10172d64970e8910017362030567100ba5d9b1bb45d000bae3e59e44d00e6a53ba1ea3100670e1cafc82d02812f352602287 else
                0x100173620305673000bae3e59e44f01b4fda5dc7a2b007f971ef2222700f0d6b92d621b0244ebf82e040a6) else
              (if s < 23 then
                0x10017362030567500b878ae553461000bae3e59e45100670e1cafc83100f25379fbce2d00670e1cafc8290154153f00a21c7 else
                (if s < 24 then
                  0x10172d64970e8970017362030567700ba5d9b1bb463000bae3e59e453007f971ef22233021a2118763a2e6 else
                  0x100173620305679000bae3e59e455021c0bc28c423100670e1cafc82d00e6a53ba1ea2900f0d6b92d62210244ebf82e04107))) else
            (if s < 27 then
              (if s < 26 then
                0x10017362030567b00b878ae553467000bae3e59e457000bae3e59e433007f971ef2222f0154153f00a2226 else
                0x10172d64970e89d0017362030567d00ba5d9b1bb469000bae3e59e4590299b837685c345) else
              (if s < 28 then
                0x101d3ac5df2c437000b87e1d6721300b878ae5534023 else
                (if s < 29 then
                  0x100ba5d9b1bb46d0154153f00a249007f971ef2223d0172d64970e839000b87e1d6721500ba5d9b1bb4046 else
                  0x100b878ae55346f0244ebf82e045b00f0d6b92d624b00e6a53ba1ea4300670e1cafc83f0157e4d5dd2a3b000b87e1d672167)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10154153f00a23d007f971ef22239000b87e1d6721900b878ae5534084 else
                0x100ba5d9b1bb4730154153f00a24f00670e1cafc84302597b8512d23f00670e1cafc83b000b87e1d6721b00ba5d9b1bb40a7) else
              (if s < 33 then
                0x100b878ae5534750244ebf82e046100f0d6b92d6251007f971ef2224500f0d6b92d6241000b87e1d6721c6 else
                (if s < 34 then
                  0x101bb235bb06a4300670e1cafc83f00e6a53ba1ea3b000b87e1d6721f00b878ae55340e5 else
                  0x100ba5d9b1bb4790154153f00a2550172d64970e845007f971ef22241000b87e1d6722100ba5d9b1bb4106))) else
            (if s < 37 then
              (if s < 36 then
                0x100b878ae55347b0244ebf82e046700f0d6b92d625701706dd81f8447000b87e1d672225 else
                0x1000bae3e59e46d0096cd3f2278490154153f00a239000bae3e59e42500b878ae5534145) else
              (if s < 38 then
                0x100ba5d9b1bb47f000bae3e59e46f00f0d6b92d625b007f971ef2224f03cef861cf424b00f0d6b92d623b000bae3e59e42700ba5d9b1bb4168 else
                (if s < 39 then
                  0x100b878ae553481000bae3e59e4710154153f00a25d00e6a53ba1ea5500670e1cafc851007e443ce01e4d000bae3e59e4287 else
                  0x1000bae3e59e4730017362030564f007f971ef2224b0154153f00a23f000bae3e59e42b00b878ae55341a6)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x100ba5d9b1bb485000bae3e59e47500f0d6b92d626100670e1cafc85504b59d9d712c5100670e1cafc84d00f0d6b92d6241000bae3e59e42d00ba5d9b1bb41c9 else
                0x100b878ae553487000bae3e59e4770154153f00a263007f971ef2225700173620305653000bae3e59e42e6) else
              (if s < 43 then
                0x1000bae3e59e479007e443ce01e5500670e1cafc85100e6a53ba1ea4d0154153f00a245000bae3e59e43100b878ae5534207 else
                (if s < 44 then
                  0x100ba5d9b1bb48b000bae3e59e47b00f0d6b92d626703cef861cf4257007f971ef2225300f0d6b92d6247000bae3e59e43300ba5d9b1bb4228 else
                  0x100b878ae55348d000bae3e59e47d0154153f00a2690096cd3f227859000bae3e59e4345))) else
            (if s < 47 then
              (if s < 46 then
                0x1000b87e1d6727f01706dd81f845b00f0d6b92d624b0244ebf82e043b00b878ae5534265 else
                0x100ba5d9b1bb491000b87e1d67281007f971ef222610172d64970e85d0154153f00a24d00ba5d9b1bb4286) else
              (if s < 48 then
                0x100b878ae553493000b87e1d6728300e6a53ba1ea6700670e1cafc86301bb235bb06a5e5 else
                (if s < 49 then
                  0x1000b87e1d6728500f0d6b92d6261007f971ef2225d00f0d6b92d62510244ebf82e044100b878ae55342c6 else
                  0x100ba5d9b1bb497000b87e1d6728700670e1cafc86702597b8512d26300670e1cafc85f0154153f00a25300ba5d9b1bb42e7)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x100b878ae553499000b87e1d67289007f971ef222690154153f00a2644 else
                0x1000b87e1d6728b0157e4d5dd2a6700670e1cafc86300e6a53ba1ea5f00f0d6b92d62570244ebf82e044700b878ae5534327) else
              (if s < 53 then
                0x100ba5d9b1bb49d000b87e1d6728d0172d64970e869007f971ef222650154153f00a25900ba5d9b1bb4346 else
                (if s < 54 then
                  0x100b878ae55349f000b87e1d6728f01d3ac5df2c46a3 else
                  0x10299b837685c6d000bae3e59e44900ba5d9b1bb439001736203056250172d64970e8045))) else
            (if s < 57 then
              (if s < 56 then
                0x10154153f00a27f007f971ef22273000bae3e59e46f000bae3e59e44b00b878ae55343b001736203056266 else
                0x10244ebf82e049100f0d6b92d628100e6a53ba1ea7900670e1cafc875021c0bc28c4271000bae3e59e44d001736203056287) else
              (if s < 58 then
                0x1021a2118763a73007f971ef2226f000bae3e59e44f00ba5d9b1bb43f0017362030562b0172d64970e80a6 else
                (if s < 59 then
                  0x10154153f00a28500670e1cafc87900f25379fbce7500670e1cafc871000bae3e59e45100b878ae5534410017362030562c7 else
                  0x10244ebf82e049700f0d6b92d6287007f971ef2227b01b4fda5dc7a77000bae3e59e4530017362030562e6))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x102812f3526027900670e1cafc87500e6a53ba1ea71000bae3e59e45500ba5d9b1bb445001736203056310172d64970e8107 else
                0x10154153f00a28b000bae3e59e47b007f971ef22277000bae3e59e45700b878ae553447001736203056326) else
              (if s < 63 then
                0x10244ebf82e049d00f0d6b92d628d023494c4ce9c7d000bae3e59e459001736203056345 else
                (if s < 64 then
                  0x10139f4ba0dd67f0154153f00a26f000b87e1d6725b00ba5d9b1bb44b0172d64970e8165 else
                  0x100f0d6b92d6291007f971ef222850244ebf82e048100f0d6b92d6271000b87e1d6725d00b878ae55344c6))) else
            (if s < 67 then
              (if s < 66 then
                0x10154153f00a29300e6a53ba1ea8b00670e1cafc887011f86cb04fc83000b87e1d6725e5 else
                0x100ba5d9b1bb485007f971ef222810154153f00a275000b87e1d6726100ba5d9b1bb4510172d64970e81c6) else
              (if s < 68 then
                0x100f0d6b92d629700670e1cafc88b032b9133cfee8700670e1cafc88300f0d6b92d6277000b87e1d6726300b878ae5534527 else
                (if s < 69 then
                  0x10154153f00a299007f971ef2228d00b878ae553489000b87e1d672644 else
                  0x101216bb7cb7c8b00670e1cafc88700e6a53ba1ea830154153f00a27b000b87e1d6726700ba5d9b1bb4570172d64970e8227)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x100f0d6b92d629d0244ebf82e048d007f971ef2228900f0d6b92d627d000b87e1d6726900b878ae5534586 else
                0x10154153f00a29f01380fcd47568f000b87e1d6726a3) else
              (if s < 73 then
                0x10236535511aa9100f0d6b92d62810244ebf82e047100ba5d9b1bb45d0172d64970e8285 else
                (if s < 74 then
                  0x1007f971ef22297000b87e1d672930154153f00a28300b878ae55345e4 else
                  0x100e6a53ba1ea9d00670e1cafc899027f23ebdc10943))) else
            (if s < 78 then
              (if s < 76 then
                0x101b6bc361f8897007f971ef2229300f0d6b92d62870244ebf82e047700ba5d9b1bb4630172d64970e82e6 else
                (if s < 77 then
                  0x100670e1cafc89d00f22d1d785c9900670e1cafc8950154153f00a28900b878ae5534645 else
                  0x1007f971ef2229f021815cf2c489a2)) else
              (if s < 79 then
                0x1021dca52cf509d00670e1cafc89900e6a53ba1ea9500f0d6b92d628d0244ebf82e047d00ba5d9b1bb4690172d64970e8347 else
                (if s < 80 then
                  0x1000b87e1d6729f007f971ef2229b0154153f00a28f00b878ae55346a4 else
                  0x10297acee1e6aa01)))))))

theorem fork8_valid : fork8.valid = true := by decide +kernel

end Nematic.Tile.Catalog
