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

def tail15 : Block where
  ops := [
    ⟨-365657467218,[(false,3,2),(false,1,0),(true,1,2)],58,false,true,true,(1,1)⟩,
    ⟨161789086663,[(false,2,3),(true,2,1),(false,0,1)],59,false,false,true,(2,1)⟩,
    ⟨709960969863,[(false,2,3),(false,1,2),(true,1,0)],76,false,false,true,(1,1)⟩,
    ⟨-58671072764,[(false,1,0),(false,2,1),(true,2,3)],76,false,true,true,(2,1)⟩,
    ⟨-142190397123,[(false,1,2),(true,1,0),(false,2,3)],77,false,false,true,(1,1)⟩,
    ⟨572684131126,[(false,2,1),(true,2,3),(false,1,0)],77,false,true,true,(2,1)⟩,
    ⟨-153652024226,[(true,0,1),(false,2,3),(true,2,1)],78,false,false,true,(2,1)⟩,
    ⟨336697476018,[(true,3,2),(false,1,0),(true,1,2)],78,false,true,true,(1,1)⟩,
    ⟨-45269870766,[(false,2,3),(true,2,1),(true,0,1)],79,false,false,true,(2,1)⟩,
    ⟨-731067090982,[(false,1,0),(true,1,2),(true,3,2)],79,false,true,true,(1,1)⟩,
    ⟨-515846538318,[(true,1,0),(false,2,1),(true,2,3)],96,false,true,true,(2,1)⟩,
    ⟨264343697480,[(false,2,1),(true,2,3),(true,1,0)],97,false,true,true,(2,1)⟩,
    ⟨1817863302,[(true,3,2),(true,1,0)],98,true,true,true,(3,1)⟩,
    ⟨-79608237363,[(false,0,1),(true,2,3)],99,true,true,false,(0,1)⟩,
    ⟨131656878504,[(false,3,2),(true,1,0)],99,true,true,true,(3,1)⟩,
    ⟨50831849916,[(false,3,2),(false,1,0)],117,true,true,true,(3,1)⟩,
    ⟨-75830691473,[(false,2,1),(false,1,0),(true,1,2)],64,false,true,true,(1,1)⟩,
    ⟨-443753413220,[(false,1,2),(true,1,0),(false,0,1)],65,false,false,true,(1,1)⟩,
    ⟨586966792439,[(false,1,0),(true,1,2),(false,2,1)],65,false,true,true,(1,1)⟩,
    ⟨-770885075681,[(false,2,0)],6,false,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfeb0b2f76db6001 else
                0xfe9907567a3e130017aba0f378062) else
              (if s < 3 then
                0xff9073253f306cfed005166d9049001b211623193d00a54cf8ae8738fcdeb847dc1924fffe18d3f57218ff779306fed915008b1443ccb30d005a2eb8c0b00900770eb86e1004a else
                (if s < 4 then
                  0xfe9907567a3e070017aba0f378022 else
                  0x10022a7d3c18b6cff87e5267bb248fff575b497523d00a54cf8ae8738feca09f1205824fe63991a200b18ff779306fed914fffd5631506f0d0054fa5a06c809005a2eb8c0b004a))) else
            (if s < 7 then
              (if s < 6 then
                0xff6dcb517da56eff481feff1de4affdee4cab93d430004902c45043effdee4cab93d3afe9907567a3e2aff7ba700418327003dfb34f4231f0071824543c81b003dfb34f423170070de12cee40eb else
                0x100a1404fb7216d005ba0849a9a48fff575b497523d00502a16853539004c1aa343fe24ffca91c3a5cd190025e85b039714fe56650007cc0cfffd5631506f09008b1443ccb304a) else
              (if s < 8 then
                0x1007e987bf5967300d3bb5e1ee84effdc39a02c5e42ff8716be030c3effdc39a02c5e3b018210b223a62afe7cd52e8aff1f0092232c157f1affe3cdd810c1170070de12cee40aa else
                (if s < 9 then
                  0x100774303937978fff8aa879de374ff6675d91b88710111477ad73055003d8c1cb84850ff85ac0caa264cffaadd1dd6ae450025ab618bc741007a6d325b1031005f5529bd2c2cffdafc29feaf2900ae555404be21003387104fa51d00ca1084aa5010e else
                  0x10017aba0f37836fe9907567a3e022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff7b746303a16cff55c90177da49003d57027f3f3cffde72f3f0d1250088a9f278f718fe9907567a3e150025e85b03970cff779306fed908ff779306fed9049 else
                0x1001f890da43d72fff575b497526eff65fb88bc495aff0152d2f8c24effdee4cab93d4b00815e10b85b43017d5e5f07b03f00c1807c7b143aff12ea513b522afe875f79f3ad26ff87065fbf0b1affe3cdd810c10f003dfb34f4230ad) else
              (if s < 13 then
                0xfff941d99a606d004e64bbc3b248ffc288beca263900d70eae3ca9250088a9f278f714ffca91c3a5cd0cfe63991a200b08fffe18d3f572048 else
                (if s < 14 then
                  0x1002673f8c49972ff70ea179af36effbb1e6ae59b5affb283826bc24eff34adcc31174affd4a6c4254943007b63f194b13effd751eeb2283afff7a210fdf72affcccb176a4026ff87065fbf0b1efeb867faea421aff87065fbf0b170092232c157f0f0071824543c80af else
                  0xffd57b79c6be78ffce908ea66274ffdc39a02c5e70ffaadd1dd6ae5d00f3b1b472395500428104ff395100a54cf8ae874cff6d65dca0d44500c566d1b61830fe79b6686db12cffee5823796f290088a9f278f721003387104fa510d))) else
            (if s < 17 then
              (if s < 16 then
                0x1002d321f2a3973007acc56f2886effe0c9cc71625aff641ec6a8104f0089e6cea03a4b000efe0dd7004300cd871af07b3f004f003ae31e3aff209362c14e2b0073aec5d4a526ff87065fbf0b1afe7cd52e8aff0f003dfb34f4230ad else
                0x1001c70e771857900a1c789ccbb74ff97e54a7526710025ab618bc761003301d14f9a5500de03d5369750ff88cad2c7744d006302640b0640ffd63a58fde431005b90fb591a2cffb4ad4ceeb528fe9907567a3e210088a9f278f71d00ae555404be10e) else
              (if s < 18 then
                0x1008556a25b367afff256ee7a047700c06e0ed1a067009ac2ad45d96300459fcb1c875f00ab0203e6fd56ff9d340c50b252ffe8342055ed46ff1e5df8d57432fff256ee7a042ea else
                (if s < 19 then
                  0xffdefd63cc4d6cff7f1bb2a1264900ab0203e6fd3cff9d340c50b23900349d54cea02500d70eae3ca918ffde72f3f0d115004c1aa343fe0cfeca09f1205808fcdeb847dc1904a else
                  0x1008556a25b367effde325e6d7673004e64bbc3b25b00fd0e0f48344effb283826bc242ff0152d2f8c23eff641ec6a8103b0007c5a51a1d2b0073aec5d4a51effcccb176a401afe875f79f3ad16ff7ba70041830ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x100774303937990ffd57b79c6be85001c70e7718581001aca130b64790047932d32f375005979c93bca7100c2e2bf137e60ffa4677ae80e55003e64d18154510000d8b4c90c4d00428104ff3945003301d14f9a40ffccc38dab6830ffef30d8427b2cfe769052362828ffb4ad4ceeb520ffee5823796f1cffdafc29feaf112 else
                0xfff256ee7a047efff3649bb7e96eff55c90177da5afe78d6e6cf524affdee4cab93d430089e6cea03a3eff34adcc31173b0007c5a51a1d26ff209362c14e1efff7a210fdf71aff12ea513b5217018210b223a60efe9907567a3e0ad) else
              (if s < 23 then
                0xfff8aa879de390ffce908ea6628500a1c789ccbb810047932d32f3790030c104356e7500500e09e53370ff93551e302261004e64bbc3b25cff10a301c07054ffbd133b736650ff88bddb44be4d00f3b1b4723944ff88cad2c77440ff5ef83442a230ffdbc6aa2ea62cffef30d8427b29005b90fb591a20fe79b6686db11d005f5529bd2c113 else
                (if s < 24 then
                  0x1007e987bf59693001f890da43d8b002673f8c49987002d321f2a3982ffde325e6d767aff55c90177da67008556a25b3662ff1564d3d17c56ff55c90177da4700529b863ad432fe9907567a3e2efff256ee7a0422c else
                  0xff6675d91b8890ffdc39a02c5e84ff97e54a752681005979c93bca7900500e09e533750056244704ca71003d8c1cb84860fff256ee7a045cffc649f7fd0655007bf0ee399c50fff4726ab9fe4d00a54cf8ae874500de03d5369740febd17b3bc3830ff5ef83442a22cffccc38dab6828ffd63a58fde42100c566d1b6181d007a6d325b10113))) else
            (if s < 27 then
              (if s < 26 then
                0xff6dcb517da596fff575b497528aff70ea179af387007acc56f28882fff3649bb7e976ff87e5267bb266ff7a3c14f5b662ffd649e23f645f0133fff5dfb853004e64bbc3b24700529b863ad42eff1e5df8d57422c else
                0xff9073253f309d0022a7d3c18b9900a1404fb72194ff7b746303a18cfff941d99a6088ffdefd63cc4d7cfff256ee7a0469008556a25b366500529b863ad458ff63506d8a4c34a) else
              (if s < 28 then
                0xfe9907567a3e370017aba0f378122 else
                (if s < 29 then
                  0xfff256ee7a046cfe8b5e44f44248ff9d340c50b224ffc288beca261900502a1685350d00a54cf8ae870900a54cf8ae87047 else
                  0x100c06e0ed1a07eff55c90177da72ff87e5267bb26efea8b7a8b2405affe7ec2d8d594effc5e05b6fd54b000fb052380242ff98ae3c459c3eff315c788b383aff34adcc31172aff641ec6a81027004f003ae31e1effd751eeb2281b00c1807c7b1416ffdc39a02c5e0effdee4cab93d0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1008556a25b366d008556a25b3648fe9907567a3e3d00ab0203e6fd25003d57027f3f14fff575b497520cfff575b4975209001b21162319048 else
                0x1009ac2ad45d97f008556a25b3672ff7a3c14f5b66eff87065fbf0b5aff022bd0e6354effb83749e9d94affee5823796f42ff98ae3c459c3b0089e6cea03a2aff0152d2f8c22700cd871af07b1f007b63f194b11b017d5e5f07b016ff8716be030c0f0004902c45040af) else
              (if s < 33 then
                0x10025ab618bc78100c2e2bf137e78ff93551e302275003d8c1cb84870fe9907567a3e610088a9f278f75d003a75c6125754ffb93d7933b950ffb51f23b7214d0088a9f278f74500de03d5369730ff88cad2c7742d003301d14f9a29006302640b06210025ab618bc710f else
                (if s < 34 then
                  0x100459fcb1c877effd649e23f646f000fb05238025affe3cdd810c14f0047cc27832c4afe75b79d6d1c42ffee5823796f3f000fb05238023affdee4cab93d2affb283826bc227000efe0dd7001effd4a6c425491b00815e10b85b16ffdc39a02c5e0effdee4cab93d0af else
                  0xffaadd1dd6ae85004e64bbc3b274fff256ee7a04710088a9f278f760fe63991a200b55004c7d8fb92450ffbce8b21fd14d0088a9f278f74100a54cf8ae873100f3b1b472392d00428104ff3928ff6d65dca0d41cffaadd1dd6ae10d))) else
            (if s < 37 then
              (if s < 36 then
                0xff65fb88bc498affbb1e6ae59b86ffe0c9cc716283004e64bbc3b27aff55c90177da76fea8b7a8b24066ff87065fbf0b63000fb05238025f0081ebcc13575700041e557c9853011153e4f1ee47004e64bbc3b232ff55c90177da2effe8342055ed22e else
                0x100529b863ad46cfff29996591249008556a25b363cfe8b5e44f44238ff7f1bb2a12625004e64bbc3b218ff55c90177da15005ba0849a9a0cff87e5267bb208fed005166d9004a) else
              (if s < 38 then
                0x100ab0203e6fd7eff1564d3d17c730081ebcc13575b0067a75645444efe9907567a3e4b0047cc27832c42ffb83749e9d93effc5e05b6fd53afe78d6e6cf522b0089e6cea03a1eff34adcc31171affdee4cab93d16ff481feff1de0ad else
                (if s < 39 then
                  0x10111477ad7309100f3b1b4723985003301d14f9a80ffa4677ae80e78ff10a301c07074ffc649f7fd0671003a75c6125760fe63991a200b5d0030c104356e54ffe08028fad551003e276ddc5c4cffbce8b21fd144ffb51f23b72140fff4726ab9fe30ff88bddb44be2d0000d8b4c90c28ff88cad2c7742100a54cf8ae871cff85ac0caa26113 else
                  0xff9d340c50b27f0133fff5dfb86f00041e557c985b0067a75645444affe3cdd810c142ff022bd0e6353effe7ec2d8d593b00fd0e0f483426ff641ec6a8101effb283826bc21aff0152d2f8c21700d3bb5e1ee80ec)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1003d8c1cb8489100428104ff398500de03d5369781003e64d1815478ffbd133b736675007bf0ee399c70ffb93d7933b961004c7d8fb9245cffe08028fad554fef89550c50250ffe08028fad54d004c7d8fb92444ffb93d7933b941007bf0ee399c30ffbd133b73662d003e64d181542900de03d536972100428104ff391d003d8c1cb848113 else
                0x100d3bb5e1ee892ff0152d2f8c28affb283826bc286ff641ec6a8108300fd0e0f48347affe7ec2d8d5966ff022bd0e63562ffe3cdd810c15f0067a75645445700041e557c98470133fff5dfb832ff9d340c50b222c) else
              (if s < 43 then
                0xff85ac0caa269100a54cf8ae8784ff88cad2c774810000d8b4c90c78ff88bddb44be74fff4726ab9fe70ffb51f23b72160ffbce8b21fd15d003e276ddc5c54ffe08028fad5510030c104356e4cfe63991a200b45003a75c6125740ffc649f7fd0630ff10a301c0702cffa4677ae80e29003301d14f9a2100f3b1b472391d0111477ad730113 else
                (if s < 44 then
                  0xff481feff1de96ffdee4cab93d8aff34adcc3117870089e6cea03a82fe78d6e6cf5276ffc5e05b6fd566ffb83749e9d9630047cc27832c5efe9907567a3e570067a7564544530081ebcc135746ff1564d3d17c2f00ab0203e6fd22d else
                  0xfed005166d909cff87e5267bb299005ba0849a9a94ff55c90177da8d004e64bbc3b288ff7f1bb2a1267cfe8b5e44f44269008556a25b3664fff2999659125900529b863ad434a))) else
            (if s < 47 then
              (if s < 46 then
                0xffe8342055ed7eff55c90177da73004e64bbc3b26f011153e4f1ee5b00041e557c984f0081ebcc13574b000fb052380242ff87065fbf0b3efea8b7a8b2403aff55c90177da2b004e64bbc3b226ffe0c9cc71621effbb1e6ae59b1aff65fb88bc4916e else
                0xffaadd1dd6ae90ff6d65dca0d48500428104ff397900f3b1b472397500a54cf8ae87710088a9f278f760ffbce8b21fd155004c7d8fb92450fe63991a200b4d0088a9f278f740fff256ee7a0431004e64bbc3b22cffaadd1dd6ae1cd) else
              (if s < 48 then
                0xffdee4cab93d96ffdc39a02c5e9300815e10b85b8affd4a6c4254987000efe0dd70082ffb283826bc27affdee4cab93d77000fb052380266ffee5823796f62fe75b79d6d1c5f0047cc27832c56ffe3cdd810c153000fb052380246ffd649e23f643300459fcb1c8722f else
                (if s < 49 then
                  0x10025ab618bc791006302640b0681003301d14f9a78ff88cad2c7747500de03d53697710088a9f278f75cffb51f23b72154ffb93d7933b951003a75c612574d0088a9f278f744fe9907567a3e41003d8c1cb84830ff93551e30222d00c2e2bf137e290025ab618bc720f else
                  0x10004902c450496ff8716be030c93017d5e5f07b08b007b63f194b18700cd871af07b82ff0152d2f8c27b0089e6cea03a76ff98ae3c459c66ffee5823796f5effb83749e9d956ff022bd0e63552ff87065fbf0b46ff7a3c14f5b633008556a25b362f009ac2ad45d922f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1001b211623199cfff575b4975298fff575b4975295003d57027f3f8d00ab0203e6fd7cfe9907567a3e65008556a25b3659008556a25b36348 else
                0xffdee4cab93d96ffdc39a02c5e9300c1807c7b148affd751eeb22887004f003ae31e82ff641ec6a8107aff34adcc311776ff315c788b3866ff98ae3c459c63000fb05238025effc5e05b6fd556ffe7ec2d8d5952fea8b7a8b24046ff87e5267bb232ff55c90177da2f00c06e0ed1a0230) else
              (if s < 53 then
                0x100a54cf8ae879d00a54cf8ae879900502a16853594ffc288beca2688ff9d340c50b27cfe8b5e44f44258fff256ee7a04347 else
                (if s < 54 then
                  0x10017aba0f3788efe9907567a3e6a2 else
                  0xff63506d8a4c6d00529b863ad449008556a25b363cfff256ee7a0438ffdefd63cc4d24fff941d99a6018ff7b746303a11500a1404fb7210d0022a7d3c18b08ff9073253f3004a))) else
            (if s < 57 then
              (if s < 56 then
                0xff1e5df8d5747f00529b863ad473004e64bbc3b25b0133fff5dfb84effd649e23f6442ff7a3c14f5b63eff87e5267bb23afff3649bb7e92b007acc56f2881eff70ea179af31afff575b4975216ff6dcb517da50ac else
                0x1007a6d325b109100c566d1b61884ffd63a58fde480ffccc38dab6878ff5ef83442a274febd17b3bc387100de03d536976100a54cf8ae875cfff4726ab9fe55007bf0ee399c50ffc649f7fd064cfff256ee7a0445003d8c1cb848410056244704ca3100500e09e5332d005979c93bca28ff97e54a752620ffdc39a02c5e1cff6675d91b88113) else
              (if s < 58 then
                0xfff256ee7a047efe9907567a3e7300529b863ad46eff55c90177da5aff1564d3d17c4b008556a25b363eff55c90177da3affde325e6d7627002d321f2a391f002673f8c4991b001f890da43d17007e987bf5960ec else
                (if s < 59 then
                  0x1005f5529bd2c90fe79b6686db185005b90fb591a80ffef30d8427b78ffdbc6aa2ea674ff5ef83442a270ff88cad2c7746100f3b1b472395cff88bddb44be54ffbd133b736650ff10a301c0704d004e64bbc3b244ff93551e30224100500e09e533310030c104356e2d0047932d32f32900a1c789ccbb20ffce908ea6621cfff8aa879de3113 else
                  0xfe9907567a3e97018210b223a692ff12ea513b528afff7a210fdf786ff209362c14e830007c5a51a1d7aff34adcc3117670089e6cea03a62ffdee4cab93d5efe78d6e6cf5256ff55c90177da46fff3649bb7e932fff256ee7a0422d))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffdafc29feaf90ffee5823796f84ffb4ad4ceeb580fe769052362878ffef30d8427b74ffccc38dab6871003301d14f9a6100428104ff395d0000d8b4c90c55003e64d1815450ffa4677ae80e4d00c2e2bf137e41005979c93bca310047932d32f32d001aca130b6429001c70e7718520ffd57b79c6be1d007743039379112 else
                0xff7ba700418396fe875f79f3ad8affcccb176a40870073aec5d4a5830007c5a51a1d76ff641ec6a81066ff0152d2f8c262ffb283826bc25f00fd0e0f483453004e64bbc3b246ffde325e6d762f008556a25b3622c) else
              (if s < 63 then
                0xfcdeb847dc199cfeca09f1205899004c1aa343fe94ffde72f3f0d18d00d70eae3ca98900349d54cea07cff9d340c50b26900ab0203e6fd64ff7f1bb2a12658ffdefd63cc4d34a else
                (if s < 64 then
                  0xfff256ee7a0472ff1e5df8d5746effe8342055ed5aff9d340c50b24f00ab0203e6fd4b00459fcb1c8743009ac2ad45d93f00c06e0ed1a03afff256ee7a042b008556a25b3626a else
                  0x100ae555404be910088a9f278f784fe9907567a3e80ffb4ad4ceeb579005b90fb591a74ffd63a58fde471006302640b0660ff88cad2c7745500de03d5369751003301d14f9a4d0025ab618bc740ff97e54a75263100a1c789ccbb2d001c70e7718528e))) else
            (if s < 67 then
              (if s < 66 then
                0x1003dfb34f42396fe7cd52e8aff92ff87065fbf0b870073aec5d4a57aff209362c14e77004f003ae31e6700cd871af07b63000efe0dd7005f0089e6cea03a56ff641ec6a81052ffe0c9cc716247007acc56f28833002d321f2a392ed else
                0x1003387104fa5910088a9f278f780ffee5823796f78fe79b6686db17500c566d1b61870ff6d65dca0d45d00a54cf8ae875500428104ff395100f3b1b472394cffaadd1dd6ae44ffdc39a02c5e30ffce908ea6622cffd57b79c6be28d) else
              (if s < 68 then
                0x10071824543c8970092232c157f92ff87065fbf0b8afeb867faea4286ff87065fbf0b82ffcccb176a407afff7a210fdf776ffd751eeb22867007b63f194b162ffd4a6c425495eff34adcc311756ffb283826bc252ffbb1e6ae59b46ff70ea179af333002673f8c4992ef else
                (if s < 69 then
                  0xfffe18d3f5729cfe63991a200b98ffca91c3a5cd950088a9f278f78d00d70eae3ca97cffc288beca2669004e64bbc3b258fff941d99a60348 else
                  0x1003dfb34f42396ffe3cdd810c192ff87065fbf0b86fe875f79f3ad7aff12ea513b527700c1807c7b1467017d5e5f07b06300815e10b85b5effdee4cab93d56ff0152d2f8c252ff65fb88bc4946fff575b4975233001f890da43d2ed)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff779306fed99cff779306fed9990025e85b039794fe9907567a3e8d0088a9f278f788ffde72f3f0d17d003d57027f3f64ff55c90177da58ff7b746303a1349 else
                0xfe9907567a3e9f0017aba0f3786a2) else
              (if s < 73 then
                0x100ca1084aa5091003387104fa58500ae555404be80ffdafc29feaf79005f5529bd2c75007a6d325b10710025ab618bc760ffaadd1dd6ae5cff85ac0caa2655003d8c1cb848510111477ad7304cff6675d91b8830fff8aa879de32d00774303937928e else
                (if s < 74 then
                  0x10070de12cee496ffe3cdd810c18b0092232c157f86fe7cd52e8aff83018210b223a676ffdc39a02c5e66ff8716be030c62ffdc39a02c5e5f00d3bb5e1ee853007e987bf5962ea else
                  0x1008b1443ccb39cfffd5631506f98fe56650007cc950025e85b03978cffca91c3a5cd89004c1aa343fe7d00502a16853568fff575b4975265005ba0849a9a5900a1404fb72134a))) else
            (if s < 78 then
              (if s < 76 then
                0x10070de12cee493003dfb34f4238b0071824543c887003dfb34f42382ff7ba70041837afe9907567a3e76ffdee4cab93d670004902c450462ffdee4cab93d5eff481feff1de56ff6dcb517da532b else
                (if s < 77 then
                  0x1005a2eb8c0b09d0054fa5a06c898fffd5631506f94ff779306fed98cfe63991a200b88feca09f120587d00a54cf8ae8768fff575b4975264ff87e5267bb2590022a7d3c18b34a else
                  0x10017aba0f3789efe9907567a3e9a2)) else
              (if s < 79 then
                0x100770eb86e109d005a2eb8c0b099008b1443ccb394ff779306fed98cfffe18d3f57288fcdeb847dc197d00a54cf8ae8769001b2116231964fed005166d9058ff9073253f3034a else
                (if s < 80 then
                  0x10017aba0f3789afe9907567a3e8e2 else
                  0xfeb0b2f76db6a01)))))))

theorem tail15_valid : tail15.valid = true := by decide +kernel

def tail16 : Block where
  ops := [
    ⟨188841684200,[(false,3,2),(false,2,0),(true,2,1)],18,true,true,true,(2,1)⟩,
    ⟨-509015153239,[(false,2,0),(true,2,1),(false,3,2)],19,true,true,true,(2,1)⟩,
    ⟨-180527247668,[(false,3,2),(false,2,1),(true,2,0)],22,false,true,true,(2,1)⟩,
    ⟨-527352356175,[(false,2,1),(true,2,0),(false,3,2)],23,false,true,true,(2,1)⟩,
    ⟨-20029375411,[(true,3,2),(false,2,0),(true,2,1)],38,true,true,true,(2,1)⟩,
    ⟨475965278903,[(false,2,0),(true,2,1),(true,3,2)],39,true,true,true,(2,1)⟩,
    ⟨73016332146,[(true,3,2),(false,2,1),(true,2,0)],42,false,true,true,(2,1)⟩,
    ⟨41845153076,[(false,2,1),(true,2,0),(true,3,2)],43,false,true,true,(2,1)⟩,
    ⟨-268609168046,[(false,1,2),(false,2,0),(true,2,3)],66,true,true,false,(2,1)⟩,
    ⟨261815996390,[(false,2,3),(true,2,0),(true,1,2)],87,true,false,false,(2,1)⟩,
    ⟨591478847346,[(false,2,0),(false,2,1),(true,2,0)],24,false,true,true,(2,1)⟩,
    ⟨-774655582255,[(false,2,1),(true,2,0),(false,2,0)],25,false,true,true,(2,1)⟩,
    ⟨-457691329808,[(false,2,0),(true,2,1),(false,2,1)],25,true,true,true,(2,1)⟩,
    ⟨-179419117460,[(false,2,0),(true,2,1),(false,2,0)],27,true,true,true,(2,1)⟩,
    ⟨-512253471920,[(false,2,0),(false,2,1)],126,false,true,true,(2,1)⟩,
    ⟨-3999199599921,[(false,2,1)],2,false,true,true,(2,1)⟩,
    ⟨-3539738064905,[(true,2,1)],3,false,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xf7cb30e26c3e001 else
                0xff88bb50535012ff88bb50535006f8b9ba41c59e023) else
              (if s < 3 then
                0xff48b93c4d976d003a058d853d48ff897c5525a93cff853759a2b138ff6c6f2e865a25008813a5ff3018ff219aaaae9d14fded90e2da4f0cfe534597622608f5b3d1dd791204a else
                (if s < 4 then
                  0xf842759218ee12ff88bb505350022 else
                  0xff874396f0456d00788fe827eb48ff897c5525a93cff853759a2b138ff5b91e2ce6024ff4a22a04b2818f764103cc78b14fef757382e590cffac739310d808fe534597622604a))) else
            (if s < 7 then
              (if s < 6 then
                0xffc175a55d526effc175a55d524affd5f7bccecc42ffd5f7bccecc3effd5f7bccecc3b0010dd4bb7fa26fe599597d5d21eff97869d89da1af78a948948201700c6ac5607580ea else
                0xffc4390a002b6d00788fe827eb48ff897c5525a93cffc22cccb29738f1b76caeeeae24f95115a707c618ffab518da60f14f7d1e9345bc80cfef757382e5908fded90e2da4f04a) else
              (if s < 8 then
                0x1003cf5730fe673002bf7d76ce8430068ed4a7cce3f002bf7d76ce83b001272334ac22af2496898d58c26ff1eebcdb0991ef9385107b7f91afea7a71e03e916f98fae570fee0f00c6ac5607580ab else
                (if s < 9 then
                  0x1004b3b4c175979000e45d9077374ffcfbb7e64c571000c5644cbbf55000c5644cbbf50ffcdcbea29114d003cf5730fe644fe0e8e8d499c30fdfc1c59feda2cf056623e8c60290089b6e2f77220fa565aad17461cfb1d07031e9e10d else
                  0xf842759218ee06ff88bb505350022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10089b6e2f77225001272334ac218ffab518da60f0cf764103cc78b08ff219aaaae9d045 else
                0xff506b295d3772fff84e12f0606f003ee5074b9a5b0034211a37544f0044c97a99834affee24a41f7f42fe93eb086b0b3eff5b2f16717d3afe9f920deda72b0004413655a726ffac739310d81efe8d85f97b991affac739310d816fea7a71e03e90ef78a948948200af) else
              (if s < 13 then
                0x1003cf5730fe66d003cf5730fe638fa19653a076024f2496898d58c19001272334ac214f95115a707c60cff4a22a04b2809008813a5ff30048 else
                (if s < 14 then
                  0xffcbeaf70fcb72fff84e12f0606f0001ef943bb45b0035b601ca1c4f0044c97a99834b002de76ba89c42ff4d98b613f43effd7e7510a803affdf17fb34772afa1da6705d0726fe8d85f97b991eefdce55f516a1afe8d85f97b9916f9385107b7f90eff97869d89da0af else
                  0x100644372791b78ffe8c3a4c6877500274dff693571003cf5730fe65cff808d819efe54ff7ef89a0c3650ff808d819efe4d0079eae61fcc45001a7c837eaf30fedaf69637df2cf92073f7972b29001272334ac220f2496898d58c1cfa565aad174610e))) else
            (if s < 17 then
              (if s < 16 then
                0xff8ef583ffe572fff84e12f0606f0001ef943bb45b0035b601ca1c4f0044c97a99834affb5742c929142fe983003ee033eff5f7411f4753af80f1b5a02a32aff8cfc86a8f726ffac739310d81efe8d85f97b991affac739310d816ff1eebcdb0990efe599597d5d20af else
                0xffe6f7d99e3e78ffe6f7d99e3e74ffe6f7d99e3e70ff9a7c71f51b54ff9a7c71f51b50ff9a7c71f51b4cff5ca30aaf4330f79f189cc8312cffe659eda6b529001272334ac21d0089b6e2f77210b) else
              (if s < 18 then
                0xffc175a55d5276ff0eb3aec85a66ff0eb3aec85a62ff4ba921d8405efffe6b186d3853003cf5730fe646ff88bb50535032f803eb3776402e8 else
                (if s < 19 then
                  0xfffe6b186d386cfffe6b186d3838faa31c1cfed224fa19653a0760190089b6e2f77214f1b76caeeeae0cff5b91e2ce6008ff6c6f2e865a048 else
                  0xfffe6b186d38730035b601ca1c430034211a37543f0035b601ca1c3b0089b6e2f7722af98fae570fee26ff8cfc86a8f71efa1da6705d071b0004413655a716f2496898d58c0f0010dd4bb7fa0ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1004b3b4c17599100644372791b84ffe6f7d99e3e80ff695d37aca478ffb64383691a74ff95896ff7b8710011001ccf7260fffb5627fc4d5cffc689f7b6d3550007ac6cc80c51006a27e5c7044cff7ef89a0c3644ff9a7c71f51b40fee653ff175730ffac0af162cc2cf93b50a6c4ae28ffe659eda6b520f92073f7972b1cf056623e8c60113 else
                0xffc175a55d527effc175a55d524b0044c97a9983430044c97a99833f0044c97a99833b0089b6e2f77226f80f1b5a02a31effdf17fb34771afe9f920deda717001272334ac20ea) else
              (if s < 23 then
                0x1000e45d9077390ffe8c3a4c68784ffe6f7d99e3e80ffb64383691a78ffdf45ec8e9e710011001ccf7260fffb5627fc4d5d00824e12851f5500465bd250fc5100e761a5f2a24cff808d819efe44ff9a7c71f51b40ff12d4c81d4f30ffac739310d82cffac0af162cc28f79f189cc83120fedaf69637df1cfdfc1c59feda112 else
                (if s < 24 then
                  0x1003cf5730fe692ff506b295d378affcbeaf70fcb86ff8ef583ffe582fffe6b186d387b006ed1bdcab767006ed1bdcab763006ed1bdcab75eff82eb4abaa456ff4a30f5b0a232f803eb37764022b else
                  0xffcfbb7e64c59100274dff693584ffe6f7d99e3e80ff95896ff7b878ffdf45ec8e9e74ffbe8bd91d3c710011001ccf7260ffbccbcd599f5d001abe472ca655001d56619b3151007fd1da9a294cff808d819efe44ff9a7c71f51b40f732f03eef6430ff12d4c81d4f2cfee653ff175728ff5ca30aaf4321001a7c837eaf1cfe0e8e8d499c113))) else
            (if s < 27 then
              (if s < 26 then
                0xffc175a55d5296fff84e12f0608afff84e12f06086fff84e12f060830009be2a5d3466ffcb33cfba86630009be2a5d345ef8b9ba41c59e32ff4a30f5b0a22eff88bb50535022a else
                0xff48b93c4d979cff874396f04598ffc4390a002b95003cf5730fe688fffe6b186d387cffc175a55d5268ffc175a55d5258f74e1c2d26e2348) else
              (if s < 28 then
                0xf7cb30e26c3e361 else
                (if s < 29 then
                  0xffc175a55d526cff4a30f5b0a248ff88bb5053503cf8b9ba41c59e38fffe6b186d3825003cf5730fe618ffc22cccb2970cff853759a2b108ff853759a2b1049 else
                  0xff0eb3aec85a7f006ed1bdcab7730009be2a5d346efef38499b5835b0017746e72c24efeda9871dfb64afe9ff82cc65b42fef81680f0a93ef6fd73b096183b0044c97a99832b0035b601ca1c26ff5f7411f4751effd7e7510a801aff5b2f16717d17002bf7d76ce80effd5f7bccecc0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xf842759218ee48ff88bb50535038ff897c5525a90cff897c5525a908ff897c5525a9045 else
                0xff0eb3aec85a7f006ed1bdcab772ffcb33cfba866efee112666ac15aff1678dbcea04ef6de83a955f64aff41e30b9bc842ffac739310d83efef81680f0a93b0044c97a99832b0034211a375426fe983003ee031eff4d98b613f41afe93eb086b0b170068ed4a7cce0effd5f7bccecc0b0) else
              (if s < 33 then
                0x10011001ccf72790011001ccf72750011001ccf7271001272334ac25cfebb5617d15f54ffbc51aa758150f7ec550943ad4d0089b6e2f77244ff9a7c71f51b30ff9a7c71f51b2cff9a7c71f51b28b else
                (if s < 34 then
                  0xff4ba921d8407f006ed1bdcab7730009be2a5d346ef13ced328b0f5af91d6be28b3e4effa144c7e70e4af86700db36a642ff41e30b9bc83efe9ff82cc65b3b0044c97a99832b0035b601ca1c26ffb5742c92911f002de76ba89c1affee24a41f7f17002bf7d76ce80effd5f7bccecc0b0 else
                  0x1003cf5730fe684fffb5627fc4d78fffb5627fc4d74ffbccbcd599f71001272334ac260f2496898d58c5cffbcbd77f42554fa1318250b6b50ff06ee6da4c74cf98fae570fee450089b6e2f77240ff808d819efe30ff808d819efe2cff7ef89a0c36290079eae61fcc1d003cf5730fe6110))) else
            (if s < 37 then
              (if s < 36 then
                0x1003ee5074b9a8b0001ef943bb4870001ef943bb482fef38499b58366fee112666ac162f13ced328b0f5f00c6ac56075856fa19653a076052faa31c1cfed247003cf5730fe622a else
                0xffc175a55d526cf842759218ee3cff4a30f5b0a23900788fe827eb0d00788fe827eb09003a058d853d046) else
              (if s < 38 then
                0xff82eb4abaa47300c6ac5607585b0010dd4bb7fa4effa144c7e70e42f6de83a955f63efeda9871dfb63affc175a55d522b0044c97a99831f0044c97a99831b0044c97a998316ffc175a55d520ab else
                (if s < 39 then
                  0x1000c5644cbbf90ff808d819efe84ff9a7c71f51b80ffc689f7b6d37900824e12851f75001abe472ca670febb5617d15f60ffbcbd77f4255cffac739310d854fe230f69735150ffac739310d84cff06ee6da4c744f7ec550943ad41007fd1da9a293100e761a5f2a22d006a27e5c70428ff9a7c71f51b20ff808d819efe1cffcdcbea2911113 else
                  0xfffe6b186d387efa19653a07605af2496898d58c4f0010dd4bb7fa4af91d6be28b3e42ff1678dbcea03f0017746e72c23b0035b601ca1c1f0035b601ca1c1b0034211a375416a)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1000c5644cbbf90ff7ef89a0c3684ff9a7c71f51b810007ac6cc80c7900465bd250fc75001d56619b3170ffbc51aa758160fa1318250b6b5cfe230f69735154ef04ce701b4a50fe230f6973514cfa1318250b6b44ffbc51aa758141001d56619b313100465bd250fc2d0007ac6cc80c28ff9a7c71f51b20ff7ef89a0c361d000c5644cbbf113 else
                0x10034211a37548b0035b601ca1c870035b601ca1c830017746e72c266ff1678dbcea062f91d6be28b3e5f0010dd4bb7fa56f2496898d58c52fa19653a076046fffe6b186d3822a) else
              (if s < 43 then
                0xffcdcbea291190ff808d819efe84ff9a7c71f51b81006a27e5c7047900e761a5f2a275007fd1da9a2970f7ec550943ad60ff06ee6da4c75cffac739310d854fe230f69735150ffac739310d84cffbcbd77f42544febb5617d15f41001abe472ca63100824e12851f2cffc689f7b6d328ff9a7c71f51b20ff808d819efe1d000c5644cbbf113 else
                (if s < 44 then
                  0xffc175a55d52970044c97a99838b0044c97a9983870044c97a998382ffc175a55d5276feda9871dfb666f6de83a955f662ffa144c7e70e5f0010dd4bb7fa5300c6ac56075846ff82eb4abaa42eb else
                  0x1003a058d853d9d00788fe827eb9900788fe827eb94ff4a30f5b0a268f842759218ee64ffc175a55d52346))) else
            (if s < 47 then
              (if s < 46 then
                0x1003cf5730fe67efaa31c1cfed25afa19653a07604f00c6ac5607584af13ced328b0f42fee112666ac13efef38499b5833b0001ef943bb41f0001ef943bb41b003ee5074b9a16a else
                0x1003cf5730fe6910079eae61fcc84ff7ef89a0c3678ff808d819efe74ff808d819efe710089b6e2f77260f98fae570fee5cff06ee6da4c754fa1318250b6b50ffbcbd77f4254cf2496898d58c45001272334ac240ffbccbcd599f30fffb5627fc4d2cfffb5627fc4d29003cf5730fe61d0) else
              (if s < 48 then
                0xffd5f7bccecc97002bf7d76ce892ffee24a41f7f8b002de76ba89c86ffb5742c9291830035b601ca1c7b0044c97a998376fe9ff82cc65b66ff41e30b9bc862f86700db36a65effa144c7e70e56f91d6be28b3e52f13ced328b0f470009be2a5d3433006ed1bdcab72eff4ba921d840230 else
                (if s < 49 then
                  0xff9a7c71f51b78ff9a7c71f51b74ff9a7c71f51b710089b6e2f7725cf7ec550943ad54ffbc51aa758150febb5617d15f4d001272334ac2450011001ccf72310011001ccf722d0011001ccf7228b else
                  0xffd5f7bccecc970068ed4a7cce92fe93eb086b0b8aff4d98b613f486fe983003ee03830034211a37547b0044c97a998376fef81680f0a966ffac739310d862ff41e30b9bc85ef6de83a955f656ff1678dbcea052fee112666ac146ffcb33cfba8633006ed1bdcab72eff0eb3aec85a230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff897c5525a99cff897c5525a998ff897c5525a994ff88bb50535068f842759218ee585 else
                0xffd5f7bccecc97002bf7d76ce892ff5b2f16717d8affd7e7510a8086ff5f7411f475830035b601ca1c7b0044c97a998376f6fd73b0961866fef81680f0a962fe9ff82cc65b5efeda9871dfb6570017746e72c252fef38499b583470009be2a5d3433006ed1bdcab72eff0eb3aec85a230) else
              (if s < 53 then
                0xff853759a2b19cff853759a2b198ffc22cccb29795003cf5730fe688fffe6b186d387cf8b9ba41c59e68ff88bb50535064ff4a30f5b0a258ffc175a55d52349 else
                (if s < 54 then
                  0xf7cb30e26c3e6a1 else
                  0xf74e1c2d26e26cffc175a55d5248ffc175a55d5238fffe6b186d3825003cf5730fe618ffc4390a002b0cff874396f04508ff48b93c4d97048))) else
            (if s < 57 then
              (if s < 56 then
                0xff88bb5053507eff4a30f5b0a272f8b9ba41c59e6f0009be2a5d3442ffcb33cfba863f0009be2a5d343afff84e12f0601efff84e12f0601afff84e12f06016ffc175a55d520aa else
                0xfe0e8e8d499c91001a7c837eaf84ff5ca30aaf4380fee653ff175778ff12d4c81d4f74f732f03eef6470ff9a7c71f51b60ff808d819efe5d007fd1da9a2955001d56619b3151001abe472ca64cffbccbcd599f450011001ccf7240ffbe8bd91d3c30ffdf45ec8e9e2cff95896ff7b828ffe6f7d99e3e2100274dff69351cffcfbb7e64c5113) else
              (if s < 58 then
                0xf803eb3776407eff4a30f5b0a26eff82eb4abaa44b006ed1bdcab743006ed1bdcab73f006ed1bdcab73afffe6b186d3826ff8ef583ffe51effcbeaf70fcb1aff506b295d3717003cf5730fe60eb else
                (if s < 59 then
                  0xfdfc1c59feda90fedaf69637df84f79f189cc83180ffac0af162cc78ffac739310d874ff12d4c81d4f70ff9a7c71f51b60ff808d819efe5d00e761a5f2a25500465bd250fc5100824e12851f4cfffb5627fc4d450011001ccf7240ffdf45ec8e9e30ffb64383691a28ffe6f7d99e3e20ffe8c3a4c6871d000e45d90773112 else
                  0x1001272334ac292fe9f920deda78affdf17fb347786f80f1b5a02a3830089b6e2f7727b0044c97a9983670044c97a9983630044c97a99835effc175a55d5256ffc175a55d5222a))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xf056623e8c6090f92073f7972b84ffe659eda6b580f93b50a6c4ae78ffac0af162cc74fee653ff175770ff9a7c71f51b60ff7ef89a0c365d006a27e5c704550007ac6cc80c50ffc689f7b6d34cfffb5627fc4d450011001ccf7240ff95896ff7b830ffb64383691a2cff695d37aca428ffe6f7d99e3e2100644372791b1d004b3b4c1759113 else
                0x10010dd4bb7fa96f2496898d58c930004413655a78afa1da6705d0786ff8cfc86a8f782f98fae570fee7b0089b6e2f772770035b601ca1c670034211a3754630035b601ca1c5efffe6b186d382eb) else
              (if s < 63 then
                0xff6c6f2e865a9cff5b91e2ce6098f1b76caeeeae950089b6e2f7728cfa19653a076088faa31c1cfed27cfffe6b186d3868fffe6b186d38348 else
                (if s < 64 then
                  0xf803eb37764072ff88bb5053506f003cf5730fe65afffe6b186d384eff4ba921d84042ff0eb3aec85a3eff0eb3aec85a3affc175a55d522a8 else
                  0x10089b6e2f77291001272334ac284ffe659eda6b578f79f189cc83174ff5ca30aaf4370ff9a7c71f51b54ff9a7c71f51b50ff9a7c71f51b4cffe6f7d99e3e30ffe6f7d99e3e2cffe6f7d99e3e28b))) else
            (if s < 67 then
              (if s < 66 then
                0xfe599597d5d296ff1eebcdb09992ffac739310d88afe8d85f97b9986ffac739310d882ff8cfc86a8f77af80f1b5a02a376ff5f7411f47566fe983003ee0362ffb5742c92915f0044c97a9983570035b601ca1c530001ef943bb446fff84e12f06032ff8ef583ffe52ef else
                0xfa565aad174690f2496898d58c85001272334ac280f92073f7972b78fedaf69637df75001a7c837eaf710079eae61fcc5cff808d819efe54ff7ef89a0c3650ff808d819efe4d003cf5730fe64500274dff693530ffe8c3a4c6872d00644372791b28e) else
              (if s < 68 then
                0xff97869d89da96f9385107b7f992fe8d85f97b998aefdce55f516a86fe8d85f97b9982fa1da6705d077affdf17fb347776ffd7e7510a8066ff4d98b613f463002de76ba89c5f0044c97a9983570035b601ca1c530001ef943bb446fff84e12f06032ffcbeaf70fcb2ef else
                (if s < 69 then
                  0x1008813a5ff309cff4a22a04b2898f95115a707c695001272334ac28cf2496898d58c88fa19653a07607d003cf5730fe669003cf5730fe6348 else
                  0xf78a9489482096fea7a71e03e992ffac739310d88afe8d85f97b9986ffac739310d8830004413655a77afe9f920deda776ff5b2f16717d66fe93eb086b0b62ffee24a41f7f5f0044c97a9983570034211a375453003ee5074b9a46fff84e12f06032ff506b295d372ef)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff219aaaae9d9cf764103cc78b98ffab518da60f95001272334ac2890089b6e2f7727c5 else
                0xff88bb5053509ef842759218ee9a2) else
              (if s < 73 then
                0xfb1d07031e9e90fa565aad1746850089b6e2f77280f056623e8c6078fdfc1c59feda74fe0e8e8d499c71003cf5730fe65cffcdcbea291155000c5644cbbf51000c5644cbbf4cffcfbb7e64c531000e45d907732d004b3b4c175928d else
                (if s < 74 then
                  0x100c6ac56075896f98fae570fee92fea7a71e03e98af9385107b7f986ff1eebcdb09982f2496898d58c7b001272334ac277002bf7d76ce8670068ed4a7cce63002bf7d76ce85f003cf5730fe62eb else
                  0xfded90e2da4f9cfef757382e5998f7d1e9345bc894ffab518da60f8cf95115a707c688f1b76caeeeae7cffc22cccb29768ff897c5525a96500788fe827eb58ffc4390a002b34a))) else
            (if s < 78 then
              (if s < 76 then
                0x100c6ac56075892f78a948948208aff97869d89da86fe599597d5d2830010dd4bb7fa7affd5f7bccecc66ffd5f7bccecc62ffd5f7bccecc5effc175a55d5256ffc175a55d5232a else
                (if s < 77 then
                  0xfe53459762269cffac739310d898fef757382e5994f764103cc78b8cff4a22a04b2888ff5b91e2ce607cff853759a2b168ff897c5525a96500788fe827eb58ff874396f04534a else
                  0xff88bb5053509ef842759218ee8e2)) else
              (if s < 79 then
                0xf5b3d1dd79129cfe534597622698fded90e2da4f94ff219aaaae9d8d008813a5ff3088ff6c6f2e865a7cff853759a2b168ff897c5525a965003a058d853d58ff48b93c4d9734a else
                (if s < 80 then
                  0xf8b9ba41c59e9eff88bb5053509aff88bb5053508e3 else
                  0xf7cb30e26c3ea01)))))))

theorem tail16_valid : tail16.valid = true := by decide +kernel

def tail17 : Block where
  ops := [
    ⟨661544768130,[(false,3,1),(false,1,0),(true,1,2)],18,true,true,false,(2,1)⟩,
    ⟨-397394435204,[(false,1,3),(true,1,2),(false,0,1)],19,true,false,false,(2,1)⟩,
    ⟨-263558112940,[(false,3,1),(false,1,2),(true,1,0)],22,false,false,true,(2,1)⟩,
    ⟨384515700527,[(false,1,2),(true,1,3),(false,0,1)],23,false,false,false,(2,1)⟩,
    ⟨313277356407,[(true,0,1),(false,1,3),(true,1,2)],38,true,false,false,(2,1)⟩,
    ⟨-40601943896,[(false,1,0),(true,1,2),(true,3,1)],39,true,true,false,(2,1)⟩,
    ⟨-44417320793,[(true,0,1),(false,1,2),(true,1,3)],42,false,false,false,(2,1)⟩,
    ⟨-74307278584,[(false,1,2),(true,1,0),(true,3,1)],43,false,false,true,(2,1)⟩,
    ⟨-369560618478,[(false,2,1),(false,1,3),(true,1,0)],66,true,false,true,(2,1)⟩,
    ⟨230588517702,[(false,1,0),(true,1,3),(true,2,1)],87,true,true,true,(2,1)⟩,
    ⟨-95551107568,[(false,1,2),(false,1,0),(true,1,2)],24,true,true,false,(2,1)⟩,
    ⟨-1142817297498,[(false,1,2),(true,1,0),(false,1,0)],25,false,false,true,(2,1)⟩,
    ⟨-1680477062061,[(false,1,0),(true,1,2),(false,1,2)],25,true,true,false,(2,1)⟩,
    ⟨208483023875,[(false,1,2),(false,1,0)],126,true,true,false,(2,1)⟩,
    ⟨8423088309022,[(false,2,1)],2,false,true,true,(3,1)⟩,
    ⟨-5358283652096,[(true,2,1)],3,false,true,true,(3,1)⟩,
    ⟨-791421893608,[(true,2,0)],5,true,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10fb3637c7e42001 else
                0x100308a8e7c031300308a8e7c03070f524e5f863c023) else
              (if s < 3 then
                0xff8c33b6fe6d6cfffd005e1aab48ffe53ee069b03cffa9f4787a1238fca7c355ce0324ff3233c26a2b18fd4804a6cd2a14fdaa7f280eea0cfe6281f6bf0c090aa6c9758c8404a else
                (if s < 4 then
                  0x10f82d8ee023f1300308a8e7c03022 else
                  0xffa9f4787a126cffa9f4787a1238fea24e34130a25001a4b444a13190e3b666c473914ffe9c0b5ce100cfe6281f6bf0c047))) else
            (if s < 7 then
              (if s < 6 then
                0xffeeb2f0e9087efff38c4d9b536f009a072412825b0088ba14fb8a4efffd005e1aab4b005ca9da6bd642ffb92ea5d9fc3effc2a2b659543afe8f772888302afedbf6d5204726febf1cbfcac31efbddc25177811b0df22d9febf416fea4f7d80a410efe8f772888300af else
                0xffdfa49e07586cffdfa49e075839035e03b995ce24f62a9b85d61018fdb08f45bd7f14f6145c3ba4200cffe9c0b5ce1008fdaa7f280eea048) else
              (if s < 8 then
                0x10035b0258d46730088ba14fb8a5b0088ba14fb8a4b0035b0258d463f0088ba14fb8a3afe9fd240f8fe2b0593292f8e3c26ffe9c0b5ce101ef499e338530b1b001a4b444a1316f640dad008000efea4f7d80a410ac else
                (if s < 9 then
                  0x101117429f71491009a07241282850088ba14fb8a8100d0f34e8b3a7900013c04eb7275007d8267824f70ffeeb2f0e90861003e994e921e55003e994e921e51003b99acacc94d0035b0258d4644fff68bef80a840fbe6359f301c30fec83944c5e62d03375949746928fcfebedb052b20f4ef46b891991cf21a41a8a4b2112 else
                  0x10f82d8ee023f0700308a8e7c03022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff88b8528d2c6cffa37972237c48ffe53ee069b03cfd45b381ba8124ff434d758ad818fe8f7728883014fdb08f45bd7f0d0e3b666c473908fd4804a6cd2a049 else
                0x100037b64714172fff852dbe69a5b008f371184754effc2a2b659544affdfa49e075842ff53e8f0f4243eff6c972ed3663aff7ffc425ed82affe9c0b5ce1026fedfab7db9b61b001a4b444a130f0df22d9febf40ac) else
              (if s < 13 then
                0x10035b0258d466d0035b0258d4638f5539db716d5250593292f8e3c18ff434d758ad814f62a9b85d6100d001a4b444a1308ff3233c26a2b048 else
                (if s < 14 then
                  0xffeeb2f0e9087effdfa49e075872ff9a0561a4246f00f6b0fe7e585b0088ba14fb8a4f0000234c8f524b005ca9da6bd642ff98d343e1543f001f4c90c52a3afbfe1db370292af446d0baf5df26fece5e6ea2be1eff3483f67a841afedfab7db9b616f499e338530b0efbddc25177810b0 else
                  0x1009a0724128291009a0724128281007ea0eea6bd7900a277b510a67500e2f7ed2bf9710035b0258d465cfff2e54193895500821c5317fe50fff2e54193894d006b604b1a8c44feab6d41e3da3100bcc2f95ab92cf6738c4eef8728fea946517856210593292f8e3c1cf4ef46b89199110))) else
            (if s < 17 then
              (if s < 16 then
                0xffa9f4787a1272ffb92ea5d9fc5affb92ea5d9fc4affa9f4787a123effb92ea5d9fc3b0e36ec185aea2b001a4b444a1326fece5e6ea2be1affe9c0b5ce100efebf1cbfcac30aa else
                0x10088ba14fb8a91009a07241282850052525fe47d78ffb84b3bd1fb74ff52509d761f70ffd3f1d152b860fff5a88578a754ffdae765e25750ff9921f79c234cffdbcacfea5840fd69bd66d585310e6e6c3b668c2cfd07c882841c28fe8f7728883020fea9465178561cfcfebedb052b110) else
              (if s < 18 then
                0xffeeb2f0e90896ffeeb2f0e90887004839dce03776ffa08067faba66ffa9f4787a1262ffdfa49e07585efff68bef80a857008f3711847553002c3c150dee4700308a8e7c03330fdc5fd9f96e2eb else
                (if s < 19 then
                  0x10017ef6411a16cffa37972237c48ffe53ee069b03d008f3711847538f23ccaaaf4d224f5539db716d518fd45b381ba8115035e03b995ce0cfea24e34130a08fca7c355ce0304a else
                  0x1008f3711847573009a072412825b009a072412824b008f371184753f009a072412823afe1c35351fcf2af640dad0080027001a4b444a131ef446d0baf5df1affe9c0b5ce10170593292f8e3c0efedbf6d520470ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x100d0f34e8b3a91007ea0eea6bd850052525fe47d81010438a62ffc78fff2e541938975004537a1780670fff5a88578a7610048f0c919775d00a277b510a65500878a17ab95510048f0c919774d00821c5317fe44fff5a88578a740fdc48b7bded5310032b17ee7872cf6a63dcdd70e28fd07c882841c20f6738c4eef871d033759497469113 else
                0x1004839dce0377eff9a0561a4246f003d809635fe5b0088ba14fb8a4effa079d03e274b005ca9da6bd642ffb92ea5d9fc3eff661c287cd03afe8f772888302afe1c35351fcf270e36ec185aea1efbfe1db370291aff7ffc425ed816fe9fd240f8fe0efe8f772888300af) else
              (if s < 23 then
                0x100013c04eb729100a277b510a684ffb84b3bd1fb80fff2e541938978ffb84b3bd1fb70ff9921f79c23610048f0c919775d003b99acacc950fff2e541938944ff9921f79c2340feeb934d644d310032b17ee787290e6e6c3b668c2100bcc2f95ab91cfec83944c5e610f else
                (if s < 24 then
                  0x10035b0258d469300037b6471418affdfa49e075886ffa9f4787a1283008f371184757affa37972237c670056874a11da56ffa37972237c47008a117a7332330fdc5fd9f96e22a else
                  0x1007d8267824f9100e2f7ed2bf984ff52509d761f81004537a1780678ffb84b3bd1fb74fea4a13aec3e70ffe45b7661af6100a277b510a65cfff5a88578a755003441d40ac550ff9921f79c234cfff2e541938944ffec3474f94f410b965204a91630feeb934d644d2cfdc48b7bded528fd69bd66d58520feab6d41e3da1cfbe6359f301c113))) else
            (if s < 27 then
              (if s < 26 then
                0xfff38c4d9b5396ff9a0561a42486ff9a0561a42476ffeeb2f0e90867005986ebf72f62ffeeb2f0e90856ffeeb2f0e908470f524e5f863c33008a117a73322f00308a8e7c0322a else
                0xff8c33b6fe6d9cffa9f4787a1298ffdfa49e075894ff88b8528d2c8d0035b0258d46890017ef6411a17d005986ebf72f69005986ebf72f59106671546ca0349) else
              (if s < 28 then
                0x10fb3637c7e42361 else
                (if s < 29 then
                  0x1005986ebf72f6d008a117a73324900308a8e7c033d0f524e5f863c39008f37118475250035b0258d4618ffdfa49e07580cffa9f4787a1208ffa9f4787a12049 else
                  0xffa08067faba7effa37972237c72ffeeb2f0e9086efc1868f7ba3c5afdfc81da6e874efd2f5668ede84afd88f1cf320c42fee49db8d4ae3f0bcd9b17e5b83aff661c287cd02b009a0724128226ffb92ea5d9fc1f001f4c90c52a1aff6c972ed366170088ba14fb8a0effc2a2b659540b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10f82d8ee023f4900308a8e7c0338ffe53ee069b024ffe53ee069b014ffe53ee069b0045 else
                0xffa9f4787a127f005986ebf72f6efece5e6ea2be5b001a4b444a134f0e6af20b482e4affe9c0b5ce1042fee49db8d4ae3affb92ea5d9fc2b008f3711847526ffa9f4787a121eff98d343e1541aff53e8f0f424170035b0258d460effb92ea5d9fc0ae) else
              (if s < 33 then
                0xffeeb2f0e90890ffd3f1d152b880fff5a88578a778ff9921f79c2374ffe45b7661af70fe8f7728883060ff434d758ad85cfedec09239a454fbd92865e1d2510e00846343dd4cff12c2e70ed544fe8f7728883040ffec3474f94f30ff9921f79c232cfff5a88578a728ffdbcacfea5820fff68bef80a8111 else
                (if s < 34 then
                  0xffdfa49e07587f031c1afec0485af62a9b85d6104efd4e4b28ef514af6145c3ba42042ffe9c0b5ce103efd88f1cf320c3b005ca9da6bd62b005ca9da6bd61affdfa49e075817005ca9da6bd60ab else
                  0x10035b0258d46850048f0c91977790048f0c919777500a277b510a670ff434d758ad8610593292f8e3c5d0032b17ee78754f5bbff5b8ba25100bcc2f95ab94cf640dad0080044ff12c2e70ed540fff2e541938930fff2e54193892d00821c5317fe29006b604b1a8c1d0035b0258d46110))) else
            (if s < 37 then
              (if s < 36 then
                0x1009a07241282970088ba14fb8a92fff852dbe69a8b00f6b0fe7e5886ffb92ea5d9fc83009a072412827b003d809635fe76fc1868f7ba3c66fece5e6ea2be63031c1afec0485efd3de31111c956f4539bf4a87752f1c1c97e88d646ffeeb2f0e90832ffa37972237c2f002c3c150dee230 else
                0x1005986ebf72f6d0f82d8ee023f3d008a117a733238ffa37972237c24ffa37972237c14fffd005e1aab046) else
              (if s < 38 then
                0xfff68bef80a87f0056874a11da72ffeeb2f0e9086efd3de31111c95afed282c4a0ef4efe8f772888304afd4e4b28ef51430e6af20b482e3efd2f5668ede83affa079d03e272b009a0724128226ffb92ea5d9fc1f0000234c8f521affc2a2b65954170088ba14fb8a0efffd005e1aab0b0 else
                (if s < 39 then
                  0x1003e994e921e90fff2e541938984fff5a88578a78100a277b510a678fff5a88578a770fedec09239a4610032b17ee7875cfe8adbfb1f3a5100bcc2f95ab9450e00846343dd40ff9921f79c23310048f0c9197728ff9921f79c2320fff2e54193891d003b99acacc910f else
                  0x1008f371184757ef4539bf4a8775b0593292f8e3c4efed282c4a0ef4af62a9b85d61043001a4b444a133efdfc81da6e873b0088ba14fb8a2b0088ba14fb8a1b008f37118475170088ba14fb8a0ab)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1003e994e921e9100821c5317fe84ffdae765e2578100878a17ab9579003b99acacc975003441d40ac570fbd92865e1d260f5bbff5b8ba25cfe8adbfb1f3a54ffeed2018dd250fe8adbfb1f3a4cf5bbff5b8ba244fbd92865e1d241003441d40ac531003b99acacc92d00878a17ab9528ffdae765e2572100821c5317fe1d003e994e921e113 else
                0x10088ba14fb8a97008f371184758b0088ba14fb8a870088ba14fb8a76fdfc81da6e8767001a4b444a1362f62a9b85d6105efed282c4a0ef570593292f8e3c52f4539bf4a87747008f3711847522b) else
              (if s < 43 then
                0x1003b99acacc990fff2e541938984ff9921f79c23810048f0c9197778ff9921f79c23710e00846343dd6100bcc2f95ab95cfe8adbfb1f3a510032b17ee78744fedec09239a440fff5a88578a73100a277b510a628fff5a88578a720fff2e54193891d003e994e921e10f else
                (if s < 44 then
                  0xfffd005e1aab970088ba14fb8a92ffc2a2b659548b0000234c8f5286ffb92ea5d9fc83009a072412827affa079d03e2776fd2f5668ede8670e6af20b482e62fd4e4b28ef515efe8f7728883056fed282c4a0ef52fd3de31111c946ffeeb2f0e908330056874a11da2efff68bef80a8230 else
                  0xfffd005e1aab9cffa37972237c8cffa37972237c7d008a117a7332690f82d8ee023f65005986ebf72f346))) else
            (if s < 47 then
              (if s < 46 then
                0x1002c3c150dee7effa37972237c72ffeeb2f0e9086ef1c1c97e88d65af4539bf4a8774efd3de31111c94b031c1afec04842fece5e6ea2be3efc1868f7ba3c3b003d809635fe2b009a0724128226ffb92ea5d9fc1f00f6b0fe7e581afff852dbe69a170088ba14fb8a0f009a072412820b0 else
                0x10035b0258d4691006b604b1a8c8500821c5317fe78fff2e541938974fff2e541938970ff12c2e70ed560f640dad008005d00bcc2f95ab954f5bbff5b8ba2510032b17ee7874d0593292f8e3c44ff434d758ad84100a277b510a6310048f0c919772d0048f0c91977290035b0258d461d0) else
              (if s < 48 then
                0x1005ca9da6bd696ffdfa49e07588b005ca9da6bd687005ca9da6bd676fd88f1cf320c66ffe9c0b5ce1062f6145c3ba4205efd4e4b28ef5156f62a9b85d61053031c1afec04846ffdfa49e075822b else
                (if s < 49 then
                  0xfff68bef80a890ffdbcacfea5880fff5a88578a778ff9921f79c2374ffec3474f94f70fe8f7728883060ff12c2e70ed55d0e00846343dd54fbd92865e1d250fedec09239a44cff434d758ad844fe8f7728883040ffe45b7661af30ff9921f79c232cfff5a88578a728ffd3f1d152b820ffeeb2f0e908111 else
                  0xffb92ea5d9fc970035b0258d4692ff53e8f0f4248aff98d343e15486ffa9f4787a1283008f371184757affb92ea5d9fc76fee49db8d4ae66ffe9c0b5ce105f0e6af20b482e57001a4b444a1352fece5e6ea2be47005986ebf72f32ffa9f4787a1222e)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffe53ee069b09cffe53ee069b08cffe53ee069b07d00308a8e7c03690f82d8ee023f585 else
                0xffc2a2b65954970088ba14fb8a92ff6c972ed3668b001f4c90c52a86ffb92ea5d9fc83009a072412827aff661c287cd0770bcd9b17e5b866fee49db8d4ae62fd88f1cf320c5efd2f5668ede856fdfc81da6e8752fc1868f7ba3c46ffeeb2f0e90832ffa37972237c2effa08067faba230) else
              (if s < 53 then
                0xffa9f4787a129cffa9f4787a1298ffdfa49e0758950035b0258d4689008f371184757d0f524e5f863c6900308a8e7c0365008a117a733259005986ebf72f349 else
                (if s < 54 then
                  0x10fb3637c7e426a1 else
                  0x1106671546ca06d005986ebf72f49005986ebf72f390017ef6411a1250035b0258d4618ff88b8528d2c14ffdfa49e07580cffa9f4787a1208ff8c33b6fe6d049))) else
            (if s < 57 then
              (if s < 56 then
                0x100308a8e7c037f008a117a7332730f524e5f863c6effeeb2f0e9085affeeb2f0e9084b005986ebf72f3effeeb2f0e9083aff9a0561a4242aff9a0561a4241afff38c4d9b530aa else
                0xfbe6359f301c90feab6d41e3da84fd69bd66d58580fdc48b7bded578feeb934d644d750b965204a91670ffec3474f94f60fff2e54193895cff9921f79c2355003441d40ac550fff5a88578a74d00a277b510a644ffe45b7661af40fea4a13aec3e30ffb84b3bd1fb2d004537a1780628ff52509d761f2100e2f7ed2bf91d007d8267824f113) else
              (if s < 58 then
                0x10fdc5fd9f96e7f008a117a73326effa37972237c5b0056874a11da4affa37972237c3b008f3711847526ffa9f4787a121effdfa49e07581b00037b647141170035b0258d460ea else
                (if s < 59 then
                  0xfec83944c5e69100bcc2f95ab9850e6e6c3b668c810032b17ee78778feeb934d644d70ff9921f79c2360fff2e54193895d003b99acacc9510048f0c9197744ff9921f79c2340ffb84b3bd1fb30fff2e541938928ffb84b3bd1fb2100a277b510a61d00013c04eb7210f else
                  0xfe8f7728883096fe9fd240f8fe92ff7ffc425ed88afbfe1db37029870e36ec185aea82fe1c35351fcf7afe8f7728883076ff661c287cd066ffb92ea5d9fc63005ca9da6bd65effa079d03e27570088ba14fb8a53003d809635fe46ff9a0561a42433004839dce03722f))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x103375949746990f6738c4eef8784fd07c882841c80f6a63dcdd70e790032b17ee78774fdc48b7bded570fff5a88578a76100821c5317fe5d0048f0c919775500878a17ab955100a277b510a64d0048f0c9197744fff5a88578a741004537a1780630fff2e54193892d010438a62ffc290052525fe47d21007ea0eea6bd1d00d0f34e8b3a113 else
                0xfedbf6d52047970593292f8e3c92ffe9c0b5ce108af446d0baf5df87001a4b444a1382f640dad008007afe1c35351fcf77009a0724128267008f3711847563009a0724128257009a0724128247008f371184752ec) else
              (if s < 63 then
                0xfca7c355ce039cfea24e34130a99035e03b995ce94fd45b381ba818cf5539db716d588f23ccaaaf4d27d008f3711847568ffe53ee069b064ffa37972237c590017ef6411a134a else
                (if s < 64 then
                  0x10fdc5fd9f96e7300308a8e7c036f002c3c150dee5b008f371184754efff68bef80a84affdfa49e075842ffa9f4787a123effa08067faba3b004839dce0372affeeb2f0e9081affeeb2f0e9080ab else
                  0xfcfebedb052b90fea94651785684fe8f7728883080fd07c882841c790e6e6c3b668c74fd69bd66d58570ffdbcacfea5860ff9921f79c2354ffdae765e25750fff5a88578a74cffd3f1d152b840ff52509d761f30ffb84b3bd1fb2d0052525fe47d29009a072412821d0088ba14fb8a110))) else
            (if s < 67 then
              (if s < 66 then
                0xfebf1cbfcac396ffe9c0b5ce1092fece5e6ea2be87001a4b444a137b0e36ec185aea76ffb92ea5d9fc66ffa9f4787a1262ffb92ea5d9fc56ffb92ea5d9fc46ffa9f4787a122ea else
                0xf4ef46b89199910593292f8e3c84fea94651785680f6738c4eef877900bcc2f95ab974feab6d41e3da71006b604b1a8c5cfff2e54193895500821c5317fe50fff2e54193894d0035b0258d464500e2f7ed2bf93100a277b510a62d007ea0eea6bd29009a0724128221009a07241282110) else
              (if s < 68 then
                0xfbddc251778196f499e338530b92fedfab7db9b68aff3483f67a8486fece5e6ea2be82f446d0baf5df7afbfe1db3702977001f4c90c52a66ff98d343e15463005ca9da6bd65f0000234c8f52570088ba14fb8a5300f6b0fe7e5846ff9a0561a42432ffdfa49e07582effeeb2f0e908230 else
                (if s < 69 then
                  0xff3233c26a2b9d001a4b444a1398f62a9b85d61094ff434d758ad88d0593292f8e3c88f5539db716d57d0035b0258d46690035b0258d46348 else
                  0x10df22d9febf497001a4b444a1392fedfab7db9b686ffe9c0b5ce107aff7ffc425ed876ff6c972ed36666ff53e8f0f42462ffdfa49e07585effc2a2b6595457008f3711847552fff852dbe69a4700037b6471412ec)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfd4804a6cd2a9d0e3b666c473998fdb08f45bd7f94fe8f772888308cff434d758ad888fd45b381ba817cffe53ee069b064ffa37972237c58ff88b8528d2c349 else
                0x100308a8e7c039f0f82d8ee023f9a2) else
              (if s < 73 then
                0xf21a41a8a4b290f4ef46b8919984fcfebedb052b8103375949746978fec83944c5e674fbe6359f301c70fff68bef80a8610035b0258d465d003b99acacc955003e994e921e51003e994e921e4cffeeb2f0e90841007d8267824f3100013c04eb722d00d0f34e8b3a290088ba14fb8a21009a072412821d01117429f714112 else
                (if s < 74 then
                  0xfea4f7d80a4196f640dad0080093001a4b444a138af499e338530b86ffe9c0b5ce10830593292f8e3c7afe9fd240f8fe770088ba14fb8a670035b0258d46630088ba14fb8a570088ba14fb8a470035b0258d462ec else
                  0xfdaa7f280eea9cffe9c0b5ce1098f6145c3ba42094fdb08f45bd7f8cf62a9b85d61089035e03b995ce7cffdfa49e075868ffdfa49e0758348))) else
            (if s < 78 then
              (if s < 76 then
                0xfe8f7728883096fea4f7d80a41930df22d9febf48afbddc251778186febf1cbfcac382fedbf6d520477afe8f7728883076ffc2a2b6595466ffb92ea5d9fc63005ca9da6bd65efffd005e1aab570088ba14fb8a53009a0724128246fff38c4d9b5332ffeeb2f0e90822f else
                (if s < 77 then
                  0xfe6281f6bf0c9cffe9c0b5ce10950e3b666c47398d001a4b444a1388fea24e34130a7cffa9f4787a1268ffa9f4787a12347 else
                  0x100308a8e7c039f0f82d8ee023f8e2)) else
              (if s < 79 then
                0x10aa6c9758c849cfe6281f6bf0c98fdaa7f280eea94fd4804a6cd2a8cff3233c26a2b88fca7c355ce037cffa9f4787a1268ffe53ee069b064fffd005e1aab58ff8c33b6fe6d34a else
                (if s < 80 then
                  0x10f524e5f863c9f00308a8e7c039b00308a8e7c038e3 else
                  0x10fb3637c7e42a01)))))))

theorem tail17_valid : tail17.valid = true := by decide +kernel

def tail18 : Block where
  ops := [
    ⟨483844252297,[(false,3,2),(false,2,0),(true,2,1)],18,true,true,true,(3,1)⟩,
    ⟨-149431069299,[(false,2,0),(true,2,1),(false,3,2)],19,true,true,true,(3,1)⟩,
    ⟨40512394876,[(false,3,2),(false,2,1),(true,2,0)],22,false,true,true,(3,1)⟩,
    ⟨452714821440,[(false,2,1),(true,2,0),(false,3,2)],23,false,true,true,(3,1)⟩,
    ⟨195973665658,[(true,3,2),(false,2,0),(true,2,1)],38,true,true,true,(3,1)⟩,
    ⟨-127949643409,[(false,2,0),(true,2,1),(true,3,2)],39,true,true,true,(3,1)⟩,
    ⟨-183877179323,[(true,3,2),(false,2,1),(true,2,0)],42,false,true,true,(3,1)⟩,
    ⟨-47705294378,[(false,2,1),(true,2,0),(true,3,2)],43,false,true,true,(3,1)⟩,
    ⟨82737758506,[(false,1,2),(false,2,0),(true,2,3)],66,true,true,false,(3,1)⟩,
    ⟨154504047579,[(false,2,3),(true,2,0),(true,1,2)],87,true,false,false,(3,1)⟩,
    ⟨-255323282675,[(false,2,0),(false,2,1),(true,2,0)],24,false,true,true,(3,1)⟩,
    ⟨-91557173470,[(false,2,1),(true,2,0),(false,2,0)],25,false,true,true,(3,1)⟩,
    ⟨-1064245984274,[(false,2,0),(true,2,1),(false,2,1)],25,true,true,true,(3,1)⟩,
    ⟨-418120501775,[(false,2,0),(true,2,3),(false,3,2)],65,true,true,true,(3,1)⟩,
    ⟨-444760738229,[(false,2,0),(false,2,1)],126,false,true,true,(3,1)⟩,
    ⟨-2345456016270,[(false,1,0)],4,true,true,false,(2,1)⟩,
    ⟨-2173546232859,[(true,1,0)],5,true,true,false,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfaecb43e357a001 else
                0xff987231b64b12fb54420c7f2f062) else
              (if s < 3 then
                0xffcfa0e69f2d6cff8903c7d26048ffdd3536d58d3d006967e7f74038fe76f788fba824ff616410f55f18fff41d7e7d9e14f6fc3dd3c6c30cfc69627f7ca808fcc6e7e5f18604a else
                (if s < 4 then
                  0xff987231b64b12fb54420c7f2f022 else
                  0x1001db74528126cffd71a265b4548ffdd3536d58d3d006967e7f74038ff4415013f5a24ff114f8e1cc218ff8c8fb033e914fb61efac43ce0cf7c7acf3d0ae08fc69627f7ca804a))) else
            (if s < 7 then
              (if s < 6 then
                0xff9ea61375f1730013438e012a6eff9ea61375f14f0013438e012a4b00096eba167c4300096eba167c3f00096eba167c3aff9ea61375f12aff943c74465d26ffec88de14ad1f003c9d60ed4a1b005416ac5e6216fba4568f57cc0ed else
                0x10041b06dd3ed6cffd71a265b4548ffdd3536d58d3d008d6110a31b38fea114bed8b224ff78dd5c667718ffb8ab0a60ab14fab8023f7fd20cfb61efac43ce08f6fc3dd3c6c304a) else
              (if s < 8 then
                0x10023f928abdb730070a75d6289430094a0860e643f0070a75d62893aff5cffbd99582afee56b35d97b1efea9f8c1bc881afe7ddd678fc616fba4568f57cc0a9 else
                (if s < 9 then
                  0x1003f8655569079007ce71934c47500902aa735ee70ffa1771531b0550002d101bbbf510016148fbce94d0023f928abdb44fe37f8b502e530ff3c52e3f39c2cfed08f5839f928ffc48d8be30d20ffe886b48ee81cfb8cdd43e6b410d else
                  0xfbbbcfdac8e412ff987231b64b06ff987231b64b023)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffc48d8be30d24fb18cf98623c18ffb8ab0a60ab0cff8c8fb033e908fff41d7e7d9e045 else
                0x100719000f24072ff5e10e5aced6f009e0f4024e05b009cc89f09644eff8a4a68eddc4b00fe086e05a44300b00506c40d3f0072d6a20dbc3aff8b490f186d2afe8911addb4e26f7c7acf3d0ae1efafec1dc72da1afc0bdd1907ca16fe7ddd678fc60f005416ac5e620af) else
              (if s < 13 then
                0x10023f928abdb6d0023f928abdb38ffc48d8be30d24fb18cf98623c14ff78dd5c66770cff114f8e1cc208ff616410f55f047 else
                (if s < 14 then
                  0x10082459b9cf172ffbf6ad236fc6f007a161779055b00658be85c5f4effeba45577eb4b00eabd74db8e4300e4ac5ef1ad3f008384d18f813affa420db44052afeaef926486a26fafec1dc72da1ef46775f5d97e1afafec1dc72da16fea9f8c1bc880f003c9d60ed4a0af else
                  0x100c24176e1de79005031efad1e75009e484e3603710023f928abdb5d009708d8caba55006ceba2edb051009708d8caba4d0047f25157b644fefa647bba7530fe8032c304ce2cff35d6efd76828fb18cf98623c20ffe886b48ee810d))) else
            (if s < 17 then
              (if s < 16 then
                0x1005e4c72f11672ffbf6ad236fc6f007a161779055b00658be85c5f4effeba45577eb4b004ddc943816430023d255a25a3effe6a3f0ec093affdf934f60f82afe82ddcc1ba826fc0bdd1907ca1efafec1dc72da1af7c7acf3d0ae16fee56b35d97b0effec88de14ad0af else
                0xffde9ecafec178ffde9ecafec174ffde9ecafec170ffb26547bdd254ffb26547bdd250ffb26547bdd24cffbfded54f6730ff58510705b22cff846c61327428fb18cf98623c1cffc48d8be30d10b) else
              (if s < 18 then
                0xff9ea61375f17b0013438e012a7700469d1ecccd6700469d1ecccd63006a964778a85eff9ea61375f15700373cb6ad05530023f928abdb46ff3718452c3c32ffabb5bfb7752efbbbcfdac8e422b else
                (if s < 19 then
                  0xffd5e2ca22f66cffd5e2ca22f638fb44eaf28efe24ffc48d8be30d18ffc48d8be30d14fea114bed8b20cff4415013f5a08fe76f788fba8048 else
                  0xff9ea61375f17f00373cb6ad0572ff9ea61375f14b00658be85c5f43009cc89f09643f00658be85c5f3afb805d66abf12afe82ddcc1ba81efeaef926486a1afe8911addb4e16ff943c74465d0ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1003f865556909100c24176e1de84ffde9ecafec1810267a2efa83c7900fc94c127197500394471d2c770ffd53010e84560ffcc4704496b5d0035c909ce7a55003071f28f3950ffae7c9faada4d00ce458f77bf44ffb26547bdd240f604c02aed4430fb23e9a440a12cf9794256655a28ff846c61327420ff35d6efd7681cfed08f5839f9113 else
                0x10013438e012a7eff9ea61375f1730013438e012a4affeba45577eb42ff8a4a68eddc3effeba45577eb3afb805d66abf126ffdf934f60f81effa420db44051aff8b490f186d16ff5cffbd99580eff9ea61375f10ac) else
              (if s < 23 then
                0x1007ce71934c491005031efad1e84ffde9ecafec18100fc94c1271978ff9e099d35bd70ffd53010e84561002da0f0d37a5cffcbfeb1551b54ff8bd4c98e1f50ffb94fc1bcb44d009708d8caba44ffb26547bdd240fbc0a079510730f7c7acf3d0ae2cfb23e9a440a128ff58510705b220fe8032c304ce1cff3c52e3f39c112 else
                (if s < 24 then
                  0xff9ea61375f1970023f928abdb9300719000f2408b0082459b9cf187005e4c72f1168300373cb6ad057aff9ea61375f176ffe2359b616f66ff80dbaed76062ffe2359b616f5f0026871c025456ff9ea61375f152fb67859a805932ff3d4c26ebe22effabb5bfb77522f else
                  0x100902aa735ee91009e484e360384ffde9ecafec18100394471d2c778ff9e099d35bd74ff3c133a6b7a70ffd53010e845610040e47ed4a45cffca149be21b54ffd80112a40450ffb765ac49b44d0035aeec40ab44ffb26547bdd240fb7563d99a4430fbc0a07951072cf604c02aed4428ffbfded54f6720fefa647bba751cfe37f8b502e5113))) else
            (if s < 27 then
              (if s < 26 then
                0x10013438e012a96ff5e10e5aced8affbf6ad236fc86ffbf6ad236fc82fff4e48af9d66700082818fb0062fff4e48af9d65eff9ea61375f156fb67859a80592eff3718452c3c22a else
                0xffcfa0e69f2d9d001db7452812990041b06dd3ed950023f928abdb88ffd5e2ca22f67cffb1e9a1771b68ffb1e9a1771b58fa50878123b0348) else
              (if s < 28 then
                0xfaecb43e357a361 else
                (if s < 29 then
                  0xffb1e9a1771b6cff4a5bd32d6648fb54420c7f2f3cffd5e2ca22f6250023f928abdb19008d6110a31b0d006967e7f74009006967e7f740048 else
                  0x100469d1ecccd7effe2359b616f72fff4e48af9d66efe4fe48104685afe8c2e5d1df74f0048fb3758384af6179174d51642fbf68bdd6eec3efbe13aa1d60e3affeba45577eb2b00658be85c5f26ffe6a3f0ec091f008384d18f811b0072d6a20dbc170070a75d62890f00096eba167c0b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xff987231b64b48fb54420c7f2f38ffdd3536d58d0cffdd3536d58d08ffdd3536d58d045 else
                0x100469d1ecccd7eff80dbaed7607300082818fb006efef2e4c36b105afdfeb91667264efff4b0f70fad4afb1413180bb842f7c7acf3d0ae3efbf68bdd6eec3aff8a4a68eddc2b009cc89f0964270023d255a25a1f00e4ac5ef1ad1b00b00506c40d170094a0860e640f00096eba167c0b0) else
              (if s < 33 then
                0xffd53010e84578ffd53010e84574ffd53010e84570ff5cffbd99585cff61bfc11c2e54ff8ddb1b48f050ffc94d8f65e34cfb805d66abf144ffb26547bdd230ffb26547bdd22cffb26547bdd228b else
                (if s < 34 then
                  0x1006a964778a87effe2359b616f72fff4e48af9d66efe4fe48104685afec7a0d13aea4f003181ebe7204afa1c49170fa642fb1413180bb83ef6179174d5163affeba45577eb2b00658be85c5f27004ddc9438161f00eabd74db8e1b00fe086e05a4170070a75d62890f00096eba167c0b0 else
                  0x10023f928abdb84ffcc4704496b79002da0f0d37a750040e47ed4a470ff5cffbd995860ff452460afe254ff8f0501c8d950ff52340cf1664cfb805d66abf1410035aeec40ab31009708d8caba2d00ce458f77bf290047f25157b61d0023f928abdb10e))) else
            (if s < 37 then
              (if s < 36 then
                0x1009e0f4024e08b007a1617790587007a1617790582fe4fe481046866fef2e4c36b1062fe4fe48104685effe886b48ee856ffc48d8be30d52fb44eaf28efe470023f928abdb22a else
                0xffb1e9a1771b6cfbbbcfdac8e448ff987231b64b3cff4a5bd32d6638ffd71a265b450cffd71a265b4508ff8903c7d260047) else
              (if s < 38 then
                0xff9ea61375f17f0026871c025472ff9ea61375f16effe886b48ee85afb500c4f0f414eff3d4c26ebe24b003181ebe72042fff4b0f70fad3f0048fb3758383b0013438e012a2aff9ea61375f126ffeba45577eb1effeba45577eb1aff8a4a68eddc170013438e012a0af else
                (if s < 39 then
                  0xffa1771531b091009708d8caba84ffb26547bdd2810035c909ce7a78ffcbfeb1551b74ffca149be21b70ff61bfc11c2e60ff452460afe25cf7c7acf3d0ae54fb99603acfb050fc0bdd1907ca4cff52340cf16644ffc94d8f65e340ffb765ac49b430ffb94fc1bcb42cffae7c9faada28ffb26547bdd221009708d8caba1d0016148fbce9113 else
                  0x100373cb6ad057eff9ea61375f172ffc48d8be30d5afb500c4f0f414afec7a0d13aea42fdfeb91667263efe8c2e5d1df73b00658be85c5f1f00658be85c5f1b009cc89f096416ff9ea61375f10ab)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10002d101bbbf91006ceba2edb084ffb26547bdd281003071f28f3978ff8bd4c98e1f74ffd80112a40470ff8ddb1b48f060ff8f0501c8d95cfb99603acfb054f5487846d91650fb99603acfb04cff8f0501c8d944ff8ddb1b48f040ffd80112a40430ff8bd4c98e1f2d003071f28f3928ffb26547bdd221006ceba2edb01d0002d101bbbf113 else
                0xff9ea61375f197009cc89f09648b00658be85c5f8700658be85c5f82fe8c2e5d1df766fdfeb916672662fec7a0d13aea5efb500c4f0f4156ffc48d8be30d46ff9ea61375f12f00373cb6ad0522b) else
              (if s < 43 then
                0x10016148fbce991009708d8caba84ffb26547bdd280ffae7c9faada78ffb94fc1bcb474ffb765ac49b470ffc94d8f65e360ff52340cf1665cfc0bdd1907ca54fb99603acfb050f7c7acf3d0ae4cff452460afe244ff61bfc11c2e40ffca149be21b30ffcbfeb1551b2d0035c909ce7a28ffb26547bdd221009708d8caba1cffa1771531b0113 else
                (if s < 44 then
                  0x10013438e012a96ff8a4a68eddc8affeba45577eb86ffeba45577eb82ff9ea61375f17b0013438e012a770048fb37583866fff4b0f70fad63003181ebe7205eff3d4c26ebe256fb500c4f0f4152ffe886b48ee846ff9ea61375f1330026871c02542eff9ea61375f122f else
                  0xff8903c7d2609cffd71a265b4598ffd71a265b4594ff4a5bd32d6668ff987231b64b64fbbbcfdac8e458ffb1e9a1771b347))) else
            (if s < 47 then
              (if s < 46 then
                0x10023f928abdb7efb44eaf28efe5affc48d8be30d4effe886b48ee84afe4fe481046842fef2e4c36b103efe4fe48104683b007a161779051f007a161779051b009e0f4024e016a else
                0x10023f928abdb910047f25157b68500ce458f77bf79009708d8caba750035aeec40ab70fb805d66abf160ff52340cf16654ff8f0501c8d950ff452460afe24cff5cffbd9958410040e47ed4a431002da0f0d37a2cffcc4704496b290023f928abdb1ce) else
              (if s < 48 then
                0x100096eba167c970070a75d62899300fe086e05a48b00eabd74db8e87004ddc9438168300658be85c5f7affeba45577eb76f6179174d51666fb1413180bb862fa1c49170fa65f003181ebe72056fec7a0d13aea52fe4fe481046846fff4e48af9d632ffe2359b616f2f006a964778a8230 else
                (if s < 49 then
                  0xffb26547bdd278ffb26547bdd274ffb26547bdd270fb805d66abf15cffc94d8f65e354ff8ddb1b48f050ff61bfc11c2e4cff5cffbd995844ffd53010e84530ffd53010e8452cffd53010e84528b else
                  0x100096eba167c970094a0860e649300b00506c40d8b00e4ac5ef1ad870023d255a25a83009cc89f09647aff8a4a68eddc76fbf68bdd6eec66f7c7acf3d0ae62fb1413180bb85efff4b0f70fad56fdfeb916672652fef2e4c36b104700082818fb0032ff80dbaed7602f00469d1ecccd230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffdd3536d58d9cffdd3536d58d98ffdd3536d58d94fb54420c7f2f68ff987231b64b585 else
                0x100096eba167c970070a75d6289930072d6a20dbc8b008384d18f8186ffe6a3f0ec098300658be85c5f7affeba45577eb76fbe13aa1d60e66fbf68bdd6eec62f6179174d5165f0048fb37583856fe8c2e5d1df752fe4fe481046846fff4e48af9d632ffe2359b616f2f00469d1ecccd230) else
              (if s < 53 then
                0x1006967e7f7409d006967e7f74099008d6110a31b950023f928abdb88ffd5e2ca22f67cfb54420c7f2f64ff4a5bd32d6658ffb1e9a1771b348 else
                (if s < 54 then
                  0xfaecb43e357a6a1 else
                  0xfa50878123b06cffb1e9a1771b48ffb1e9a1771b38ffd5e2ca22f6250023f928abdb190041b06dd3ed0d001db745281208ffcfa0e69f2d048))) else
            (if s < 57 then
              (if s < 56 then
                0xff3718452c3c7efb67859a805972ff9ea61375f14afff4e48af9d64300082818fb003efff4e48af9d63affbf6ad236fc1effbf6ad236fc1aff5e10e5aced170013438e012a0aa else
                0xfe37f8b502e590fefa647bba7584ffbfded54f6780f604c02aed4478fbc0a079510774fb7563d99a4470ffb26547bdd2610035aeec40ab5cffb765ac49b454ffd80112a40450ffca149be21b4d0040e47ed4a444ffd53010e84540ff3c133a6b7a30ff9e099d35bd2d00394471d2c728ffde9ecafec121009e484e36031d00902aa735ee113) else
              (if s < 58 then
                0xffabb5bfb7757eff3d4c26ebe272fb67859a80596eff9ea61375f14f0026871c02544affe2359b616f42ff80dbaed7603effe2359b616f3aff9ea61375f12b00373cb6ad0527005e4c72f1161f0082459b9cf11b00719000f240170023f928abdb0eff9ea61375f10af else
                (if s < 59 then
                  0xff3c52e3f39c90fe8032c304ce84ff58510705b280fb23e9a440a178f7c7acf3d0ae74fbc0a079510770ffb26547bdd261009708d8caba5cffb94fc1bcb454ff8bd4c98e1f50ffcbfeb1551b4d002da0f0d37a44ffd53010e84540ff9e099d35bd3100fc94c1271928ffde9ecafec121005031efad1e1d007ce71934c4112 else
                  0xff9ea61375f196ff5cffbd995892ff8b490f186d8affa420db440586ffdf934f60f882fb805d66abf17affeba45577eb66ff8a4a68eddc62ffeba45577eb5f0013438e012a56ff9ea61375f12f0013438e012a22c))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfed08f5839f990ff35d6efd76884ff846c61327480f9794256655a78fb23e9a440a174f604c02aed4470ffb26547bdd26100ce458f77bf5cffae7c9faada55003071f28f39510035c909ce7a4cffcc4704496b44ffd53010e8454100394471d2c73100fc94c127192d0267a2efa83c28ffde9ecafec12100c24176e1de1d003f86555690113 else
                0xff943c74465d96fe8911addb4e8afeaef926486a86fe82ddcc1ba882fb805d66abf17700658be85c5f67009cc89f09646300658be85c5f5eff9ea61375f15700373cb6ad052eff9ea61375f122b) else
              (if s < 63 then
                0xfe76f788fba89cff4415013f5a98fea114bed8b294ffc48d8be30d8cffc48d8be30d88fb44eaf28efe7cffd5e2ca22f668ffd5e2ca22f6348 else
                (if s < 64 then
                  0xfbbbcfdac8e47effabb5bfb77572ff3718452c3c6f0023f928abdb5b00373cb6ad054eff9ea61375f14b006a964778a84300469d1ecccd3f00469d1ecccd3b0013438e012a2aff9ea61375f126b else
                  0xffc48d8be30d90fb18cf98623c84ff846c61327478ff58510705b274ffbfded54f6770ffb26547bdd254ffb26547bdd250ffb26547bdd24cffde9ecafec130ffde9ecafec12cffde9ecafec128b))) else
            (if s < 67 then
              (if s < 66 then
                0xffec88de14ad96fee56b35d97b92f7c7acf3d0ae8afafec1dc72da86fc0bdd1907ca82fe82ddcc1ba87affdf934f60f876ffe6a3f0ec09670023d255a25a63004ddc9438165effeba45577eb5700658be85c5f53007a1617790546ffbf6ad236fc33005e4c72f1162ef else
                0xffe886b48ee890fb18cf98623c80ff35d6efd76878fe8032c304ce74fefa647bba75710047f25157b65d009708d8caba55006ceba2edb051009708d8caba4d0023f928abdb45009e484e360331005031efad1e2d00c24176e1de28d) else
              (if s < 68 then
                0x1003c9d60ed4a96fea9f8c1bc8892fafec1dc72da8af46775f5d97e86fafec1dc72da82feaef926486a7affa420db440577008384d18f816700e4ac5ef1ad6300eabd74db8e5effeba45577eb5700658be85c5f53007a1617790546ffbf6ad236fc330082459b9cf12ef else
                (if s < 69 then
                  0xff616410f55f9cff114f8e1cc298ff78dd5c667794fb18cf98623c8cffc48d8be30d7d0023f928abdb690023f928abdb347 else
                  0x1005416ac5e6296fe7ddd678fc692fc0bdd1907ca8afafec1dc72da86f7c7acf3d0ae82fe8911addb4e7aff8b490f186d770072d6a20dbc6700b00506c40d6300fe086e05a45eff8a4a68eddc57009cc89f096453009e0f4024e046ff5e10e5aced3300719000f2402ef)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfff41d7e7d9e9cff8c8fb033e998ffb8ab0a60ab94fb18cf98623c88ffc48d8be30d7c5 else
                0xff987231b64b9eff987231b64b9afbbbcfdac8e48e3) else
              (if s < 73 then
                0xfb8cdd43e6b490ffe886b48ee884ffc48d8be30d80fed08f5839f978ff3c52e3f39c74fe37f8b502e5710023f928abdb5d0016148fbce9550002d101bbbf50ffa1771531b04d00902aa735ee31007ce71934c42d003f8655569028d else
                (if s < 74 then
                  0xfba4568f57cc96fe7ddd678fc68afea9f8c1bc8886fee56b35d97b82ff5cffbd9958770070a75d6289670094a0860e64630070a75d62895f0023f928abdb2e9 else
                  0xf6fc3dd3c6c39cfb61efac43ce98fab8023f7fd294ffb8ab0a60ab8cff78dd5c667788fea114bed8b27d008d6110a31b68ffdd3536d58d64ffd71a265b45590041b06dd3ed34a))) else
            (if s < 78 then
              (if s < 76 then
                0xfba4568f57cc93005416ac5e628b003c9d60ed4a86ffec88de14ad82ff943c74465d7aff9ea61375f17700096eba167c6700096eba167c6300096eba167c5f0013438e012a56ff9ea61375f1530013438e012a32ff9ea61375f12ed else
                (if s < 77 then
                  0xfc69627f7ca89cf7c7acf3d0ae98fb61efac43ce94ff8c8fb033e98cff114f8e1cc288ff4415013f5a7d006967e7f74068ffdd3536d58d64ffd71a265b4559001db745281234a else
                  0xfb54420c7f2f9eff987231b64b8e2)) else
              (if s < 79 then
                0xfcc6e7e5f1869cfc69627f7ca898f6fc3dd3c6c394fff41d7e7d9e8cff616410f55f88fe76f788fba87d006967e7f74068ffdd3536d58d64ff8903c7d26058ffcfa0e69f2d34a else
                (if s < 80 then
                  0xfb54420c7f2f9aff987231b64b8e2 else
                  0xfaecb43e357aa01)))))))

theorem tail18_valid : tail18.valid = true := by decide +kernel

def tail19 : Block where
  ops := [
    ⟨19009302749,[(true,3,2),(true,1,0)],112,true,true,true,(3,2)⟩,
    ⟨63211963774,[(false,3,2),(true,1,0)],113,true,true,true,(3,2)⟩,
    ⟨189660877688,[(false,3,2),(false,1,0)],123,true,true,true,(3,2)⟩,
    ⟨150505003273,[(false,2,0)],6,true,true,true,(2,2)⟩,
    ⟨269855736814,[(false,3,1)],6,true,true,true,(3,2)⟩,
    ⟨1172009613801,[(true,2,0)],7,true,true,true,(2,2)⟩,
    ⟨696280135553,[(true,3,1)],7,true,true,true,(3,2)⟩,
    ⟨641811534645,[(false,3,0)],8,true,true,true,(3,2)⟩,
    ⟨620861238760,[(true,3,0)],9,true,true,true,(3,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10246ee240748001 else
                0x1012adde5a66a370046159832121300585156a6f007007da94f87dc024) else
              (if s < 3 then
                0x1024bfa53023a6d01211c6d5bd0390267d80725e4250221c26ef3d2150075c0cab1ec0d001d6f740afc0903ddf79fe27a047 else
                (if s < 4 then
                  0x1007da94f87dc370170f37dd87c0700585156a6f0023 else
                  0x1012adde5a66a3d007da94f87dc3900461598321219001d6f740afc0d0075c0cab1ec09001d6f740afc046))) else
            (if s < 7 then
              (if s < 6 then
                0x1024bfa53023a7301211c6d5bd03f007da94f87dc3b0267d80725e42b0221c26ef3d21b00585156a6f00f0342dedc4fa20a7 else
                0x101c1e45ef6de6d01443b0f6f023d02d29e01527a0d001d6f740afc090075c0cab1ec045) else
              (if s < 8 then
                0x101c1e45ef6de6f012adde5a66a4301443b0f6f023f0046159832121f01443b0f6f020f00585156a6f00a6 else
                (if s < 9 then
                  0x1024bfa53023a7901c1e45ef6de7101211c6d5bd04501443b0f6f02410267d80725e4310221c26ef3d22104df6b426594107 else
                  0x100585156a6f03701a887352e4613004615983212023)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1012adde5a66a4900585156a6f03d0221c26ef3d22502e58156adc0150221c26ef3d2045 else
                0x1024bfa53023a7f01211c6d5bd04b0075c0cab1ec43001d6f740afc3f001d6f740afc3b00461598321227019ec5bce3ac167) else
              (if s < 13 then
                0x1007da94f87dc4900585156a6f039012adde5a66a19004615983212084 else
                (if s < 14 then
                  0x1012adde5a66a4f007da94f87dc4b001d6f740afc430075c0cab1ec3f001d6f740afc3b0221c26ef3d22b0267d80725e41b0221c26ef3d20a8 else
                  0x1024bfa53023a8501211c6d5bd051007da94f87dc4d00585156a6f0450046159832122d01211c6d5bd01c6))) else
            (if s < 17 then
              (if s < 16 then
                0x101c1e45ef6de7f01443b0f6f024f001d6f740afc43001d6f740afc3f0075c0cab1ec3b026f18f5156c1f0046159832120e7 else
                0x101c1e45ef6de81012adde5a66a5501443b0f6f025100585156a6f0410221c26ef3d23103ac131694e6210221c26ef3d2107) else
              (if s < 18 then
                0x1024bfa53023a8b01c1e45ef6de8301211c6d5bd05701443b0f6f025300585156a6f047004615983212330265577ccad2227 else
                (if s < 19 then
                  0x100585156a6f06d03ca49a42218250221c26ef3d2150267d80725e4044 else
                  0x100585156a6f073012adde5a66a5b007da94f87dc27004615983212164))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1024bfa53023a91007e9ae093a67900264989ecb67500264989ecb67101211c6d5bd05d0008da15e1ba550008da15e1ba510008da15e1ba4d0008da15e1ba310008da15e1ba2d01edb56af77828b else
                0x100585156a6f06f007da94f87dc5b034ca0549a3c2b0221c26ef3d21b0267d80725e40a5) else
              (if s < 23 then
                0x100264989ecb679007e9ae093a67500264989ecb671012adde5a66a61007da94f87dc5d0008da15e1ba550008da15e1ba510008da15e1ba4d0008da15e1ba310008da15e1ba2d0008da15e1ba290046159832121cc else
                (if s < 24 then
                  0x1024bfa53023a9700585156a6f07b01211c6d5bd063007da94f87dc5f016732058de22e5 else
                  0x101c1e45ef6de9100264989ecb67900264989ecb675007e9ae093a67101443b0f6f02610008da15e1ba550008da15e1ba510008da15e1ba4d0499b579eaf8310008da15e1ba2d0008da15e1ba290221c26ef3d2210267d80725e410d))) else
            (if s < 27 then
              (if s < 26 then
                0x101c1e45ef6de9300585156a6f077012adde5a66a6701443b0f6f026301443b0f6f0233004615983212226 else
                0x1024bfa53023a9d01c1e45ef6de9500585156a6f07d01211c6d5bd06901443b0f6f026502ab6d14fce4346) else
              (if s < 28 then
                0x10046159832123700585156a6f013007da94f87dc07012adde5a66a024 else
                (if s < 29 then
                  0x101211c6d5bd06d00461598321249024bfa53023a3900585156a6f019007da94f87dc0901211c6d5bd0046 else
                  0x1012adde5a66a6f0267d80725e45b0221c26ef3d24b0221c26ef3d23b0075c0cab1ec1f001d6f740afc1b001d6f740afc17007da94f87dc0a8)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x101443b0f6f026d0207f9f728f03d00585156a6f01501443b0f6f020d012adde5a66a085 else
                0x101211c6d5bd07301443b0f6f026f0046159832124f040ddeb1f9183f001d6f740afc1f0075c0cab1ec1b001d6f740afc1701443b0f6f020f01211c6d5bd00a9) else
              (if s < 33 then
                0x1012adde5a66a7501443b0f6f02710267d80725e4610221c26ef3d25103e3a6cdeab04100585156a6f02101443b0f6f02107 else
                (if s < 34 then
                  0x1007da94f87dc7300461598321243001d6f740afc1f001d6f740afc1b0075c0cab1ec17012adde5a66a0e6 else
                  0x101211c6d5bd079007da94f87dc7500461598321255024bfa53023a4500585156a6f01d01211c6d5bd0106))) else
            (if s < 37 then
              (if s < 36 then
                0x1012adde5a66a7b007da94f87dc770267d80725e4670221c26ef3d2570221c26ef3d24700585156a6f0226 else
                0x100585156a6f04900461598321239007da94f87dc19012adde5a66a144) else
              (if s < 38 then
                0x101211c6d5bd07f0221c26ef3d25b00585156a6f04f04b3d25a281e4b0221c26ef3d23b007da94f87dc1b01211c6d5bd0167 else
                (if s < 39 then
                  0x1012adde5a66a810008da15e1ba790008da15e1ba750008da15e1ba710046159832125d007e9ae093a65500264989ecb65100264989ecb64d0008da15e1ba310008da15e1ba2d0008da15e1ba29007da94f87dc1cc else
                  0x101443b0f6f027f01c1e45ef6de4f00585156a6f04b0046159832123f01443b0f6f021f012adde5a66a1a6)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x101211c6d5bd08501443b0f6f02810008da15e1ba790008da15e1ba750008da15e1ba710221c26ef3d26100264989ecb65506f45199b2a25100264989ecb64d0221c26ef3d2410008da15e1ba310008da15e1ba2d0008da15e1ba2901443b0f6f022101211c6d5bd01cf else
                0x1012adde5a66a8701443b0f6f02830046159832126300585156a6f05701c1e45ef6de5301443b0f6f02226) else
              (if s < 43 then
                0x1007da94f87dc850008da15e1ba790008da15e1ba750008da15e1ba7100264989ecb65500264989ecb651007e9ae093a64d004615983212450008da15e1ba310008da15e1ba2d0008da15e1ba29012adde5a66a20c else
                (if s < 44 then
                  0x101211c6d5bd08b007da94f87dc870221c26ef3d26704b3d25a281e5700585156a6f0530221c26ef3d24701211c6d5bd0227 else
                  0x1012adde5a66a8d007da94f87dc890046159832126900585156a6f0584))) else
            (if s < 47 then
              (if s < 46 then
                0x100585156a6f07f0221c26ef3d25b0221c26ef3d24b0267d80725e43b007da94f87dc2b012adde5a66a266 else
                0x101211c6d5bd09100585156a6f085024bfa53023a5d0046159832124d007da94f87dc2d01211c6d5bd0286) else
              (if s < 48 then
                0x1012adde5a66a930075c0cab1ec8b001d6f740afc87001d6f740afc830046159832125f007da94f87dc2e6 else
                (if s < 49 then
                  0x101443b0f6f029100585156a6f08103e3a6cdeab0610221c26ef3d2510267d80725e44101443b0f6f0231012adde5a66a2c7 else
                  0x101211c6d5bd09701443b0f6f0293001d6f740afc8b0075c0cab1ec87001d6f740afc83040ddeb1f918630046159832125301443b0f6f023301211c6d5bd02e9)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1012adde5a66a9901443b0f6f029500585156a6f08d0207f9f728f06501443b0f6f02345 else
                0x1007da94f87dc97001d6f740afc8b001d6f740afc870075c0cab1ec830221c26ef3d2670221c26ef3d2570267d80725e447012adde5a66a328) else
              (if s < 53 then
                0x101211c6d5bd09d007da94f87dc9900585156a6f089024bfa53023a690046159832125901211c6d5bd0346 else
                (if s < 54 then
                  0x1012adde5a66a9f007da94f87dc9b00585156a6f08f0046159832126a4 else
                  0x102ab6d14fce46d01443b0f6f023d01211c6d5bd03900585156a6f02501c1e45ef6de0d024bfa53023a046))) else
            (if s < 57 then
              (if s < 56 then
                0x10046159832127f01443b0f6f026f01443b0f6f023f012adde5a66a3b00585156a6f02b01c1e45ef6de0e6 else
                0x10267d80725e4910221c26ef3d2810008da15e1ba790008da15e1ba750499b579eaf8710008da15e1ba550008da15e1ba510008da15e1ba4d01443b0f6f0241007e9ae093a63100264989ecb62d00264989ecb62901c1e45ef6de10d) else
              (if s < 58 then
                0x1016732058de273007da94f87dc4301211c6d5bd03f00585156a6f027024bfa53023a0a5 else
                (if s < 59 then
                  0x1004615983212850008da15e1ba790008da15e1ba750008da15e1ba710008da15e1ba550008da15e1ba510008da15e1ba4d007da94f87dc45012adde5a66a4100264989ecb631007e9ae093a62d00264989ecb628c else
                  0x10267d80725e4970221c26ef3d287034ca0549a3c77007da94f87dc4700585156a6f0325))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x101edb56af778790008da15e1ba750008da15e1ba710008da15e1ba550008da15e1ba510008da15e1ba4d01211c6d5bd04500264989ecb63100264989ecb62d007e9ae093a629024bfa53023a10b else
                0x10046159832128b007da94f87dc7b012adde5a66a4700585156a6f02e4) else
              (if s < 63 then
                0x10267d80725e49d0221c26ef3d28d03ca49a422187d00585156a6f0344 else
                (if s < 64 then
                  0x10265577ccad27f0046159832126f00585156a6f05b01443b0f6f024f01211c6d5bd04b01c1e45ef6de1f024bfa53023a167 else
                  0x10221c26ef3d29103ac131694e6810221c26ef3d27100585156a6f06101443b0f6f0251012adde5a66a4d01c1e45ef6de207))) else
            (if s < 67 then
              (if s < 66 then
                0x100461598321293026f18f5156c830075c0cab1ec67001d6f740afc63001d6f740afc5f01443b0f6f025301c1e45ef6de227 else
                0x101211c6d5bd0850046159832127500585156a6f05d007da94f87dc5501211c6d5bd051024bfa53023a1c6) else
              (if s < 68 then
                0x10221c26ef3d2970267d80725e4870221c26ef3d277001d6f740afc670075c0cab1ec63001d6f740afc5f007da94f87dc57012adde5a66a528 else
                (if s < 69 then
                  0x100461598321299012adde5a66a8900585156a6f069007da94f87dc584 else
                  0x1019ec5bce3ac8b0046159832127b001d6f740afc67001d6f740afc630075c0cab1ec5f01211c6d5bd057024bfa53023a227)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x10221c26ef3d29d02e58156adc08d0221c26ef3d27d00585156a6f065012adde5a66a585 else
                0x10046159832129f01a887352e468f00585156a6f06a3) else
              (if s < 73 then
                0x104df6b426594910221c26ef3d2810267d80725e47101443b0f6f026101211c6d5bd05d01c1e45ef6de31024bfa53023a287 else
                (if s < 74 then
                  0x100585156a6f09701443b0f6f02930046159832128301443b0f6f0263012adde5a66a5f01c1e45ef6de326 else
                  0x10075c0cab1ec9d001d6f740afc9902d29e01527a9501443b0f6f026501c1e45ef6de345))) else
            (if s < 78 then
              (if s < 76 then
                0x10342dedc4fa29700585156a6f0930221c26ef3d2870267d80725e477007da94f87dc6701211c6d5bd063024bfa53023a2e7 else
                (if s < 77 then
                  0x1001d6f740afc9d0075c0cab1ec99001d6f740afc9500461598321289007da94f87dc69012adde5a66a646 else
                  0x100585156a6f09f0170f37dd87c9b007da94f87dc6a3)) else
              (if s < 79 then
                0x103ddf79fe27a9d001d6f740afc990075c0cab1ec950221c26ef3d28d0267d80725e47d01211c6d5bd069024bfa53023a347 else
                (if s < 80 then
                  0x1007da94f87dc9f00585156a6f09b0046159832128f012adde5a66a6a4 else
                  0x10246ee240748a01)))))))

theorem tail19_valid : tail19.valid = true := by decide +kernel

def tail20 : Block where
  ops := [
    ⟨3971776836,[(false,1,0),(true,3,2)],109,true,false,true,(3,0)⟩,
    ⟨-3971776836,[(false,2,3),(true,0,1)],109,true,true,false,(0,1)⟩,
    ⟨-374620415010,[(false,3,2)],2,false,true,true,(1,1)⟩,
    ⟨128232051915,[(true,3,2)],3,false,true,true,(1,1)⟩,
    ⟨1174228058106,[(false,3,0)],4,true,true,false,(1,1)⟩,
    ⟨2022155871747,[(true,3,0)],5,true,true,false,(1,1)⟩,
    ⟨839683200589,[(false,1,3)],8,false,true,false,(3,0)⟩,
    ⟨1234835359087,[(true,1,3)],9,false,true,false,(3,0)⟩,
    ⟨159910560270,[(false,1,2)],14,false,true,false,(3,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10345d1856866001 else
                0x10222cae47ff437012306a0e872022) else
              (if s < 3 then
                0x105d06ea84bfa6d03ada3c3cc0638fffe2686fd780cfffe2686fd780904ced0ebb1f0045 else
                (if s < 4 then
                  0x101870209ac9a37004a76d3041c13017458a8b7b0063 else
                  0x10222cae47ff43d01870209ac9a39004a76d3041c14fffe2686fd780cff4fb44b353408fffe2686fd78046))) else
            (if s < 7 then
              (if s < 6 then
                0x105d06ea84bfa7303ada3c3cc063f01870209ac9a3b004a76d3041c1702ff318803c20a5 else
                0x103c605e237786d023f03d88ade3d004a76d3041c2503b1830840060cfffe2686fd7808fffe2686fd78046) else
              (if s < 8 then
                0x103c605e237786f0222cae47ff443023f03d88ade3f004a76d3041c270190919cc29a0e5 else
                (if s < 9 then
                  0x105d06ea84bfa7903c605e237787103ada3c3cc0645023f03d88ade41004a76d3041c29053e35608ea0106 else
                  0xff518dc437bc3703a9ccee2c8e13004a76d3041c063)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10222cae47ff448ff518dc437bc3901870209ac9a15004a76d3041c084 else
                0x105d06ea84bfa7f03ada3c3cc064afffe2686fd7842fffe2686fd783eff4fb44b35343b0534a5cd78a017004a76d3041c0a7) else
              (if s < 13 then
                0x101870209ac9a48ff518dc437bc3d026d41b78410183 else
                (if s < 14 then
                  0x10222cae47ff44f01870209ac9a4afffe2686fd7842ff4fb44b35343efffe2686fd783b004a76d3041c1a6 else
                  0x105d06ea84bfa8503ada3c3cc065101870209ac9a4cff518dc437bc4103f81a96d0221c5))) else
            (if s < 17 then
              (if s < 16 then
                0x103c605e237787f023f03d88ade4eff4fb44b353442fffe2686fd783efffe2686fd783b004a76d3041c2b0461cebd0ad21e7 else
                0x103c605e23778810222cae47ff455023f03d88ade50ff518dc437bc45004a76d3041c2d023f03d88ade206) else
              (if s < 18 then
                0x105d06ea84bfa8b03c605e237788303ada3c3cc0657023f03d88ade52ff518dc437bc47004a76d3041c2f05eca79c56e4227 else
                (if s < 19 then
                  0xff8f1db0e3da6d003d8fecac1e4903e75cdad8ac25004a76d3041c0c4 else
                  0x10001d979028872ff8d4437e1526f0222cae47ff45b0001d97902884f003bb673a9964b0001d97902882b01c2b87d563027004a76d3041c0e8))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x105d06ea84bfa90fffe2686fd7874ff8b6abedeca7103ada3c3cc065d0001d979028855003bb673a9964d0001d97902883105705c41223629004a76d3041c109 else
                0xff8d4437e152730001d97902886f01870209ac9a5b003bb673a9964f0001d97902884b025e8158298a2b0001d979028827004a76d3041c1e8) else
              (if s < 23 then
                0xfffe2686fd7878ff8d4437e15274fffe2686fd78710222cae47ff46101870209ac9a5d003d8fecac1e51003d8fecac1e2d004a76d3041c208 else
                (if s < 24 then
                  0x105d06ea84bfa970001d97902887aff8d4437e1527703ada3c3cc066301870209ac9a5f0001d979028857003bb673a996530001d97902883303e95a37759c2f004a76d3041c22a else
                  0x103c605e2377890ff8b6abedeca78fffe2686fd7875023f03d88ade61003bb673a996550001d97902884d04e7fc03b884310001d9790288288))) else
            (if s < 27 then
              (if s < 26 then
                0x103c605e2377892ff8d4437e1527b0001d9790288770222cae47ff467023f03d88ade63003bb673a996570001d97902885302c5311f3890330001d97902882e9 else
                0x105d06ea84bfa9d03c605e2377894ff8f1db0e3da7d03ada3c3cc0669023f03d88ade65003d8fecac1e590674ae5c071e347) else
              (if s < 28 then
                0x1004a76d3041c36ff518dc437bc1301870209ac9a070222cae47ff4024 else
                (if s < 29 then
                  0x103ada3c3cc066d061ae57b501638ff518dc437bc1501870209ac9a0903ada3c3cc06045 else
                  0x10222cae47ff46f004a76d3041c3afffe2686fd781efffe2686fd781aff4fb44b35341701870209ac9a0a6)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1023f03d88ade6d004a76d3041c4903c605e237783cff518dc437bc19023f03d88ade0d0222cae47ff4086 else
                0x103ada3c3cc0673023f03d88ade6f004a76d3041c4b0996748a83723efffe2686fd781eff4fb44b35341afffe2686fd7817023f03d88ade0f03ada3c3cc060a9) else
              (if s < 33 then
                0x10222cae47ff475023f03d88ade71004a76d3041c4d03c605e2377840ff518dc437bc1d023f03d88ade106 else
                (if s < 34 then
                  0x101870209ac9a73004a76d3041c5aff4fb44b35341efffe2686fd781afffe2686fd78170222cae47ff40e6 else
                  0x103ada3c3cc067901870209ac9a75004a76d3041c5d05d06ea84bfa44ff518dc437bc2103ada3c3cc06106))) else
            (if s < 37 then
              (if s < 36 then
                0x10222cae47ff47b01870209ac9a77004a76d3041c5eff518dc437bc224 else
                0x1003d8fecac1e6cff8f1db0e3da49004a76d3041c3d003d8fecac1e2501870209ac9a190222cae47ff4146) else
              (if s < 38 then
                0x103ada3c3cc067f0001d979028873003bb673a9966f0001d97902884f055db2e02d4c4b004a76d3041c3f0001d97902882b003bb673a9962701870209ac9a1b03ada3c3cc0616a else
                (if s < 39 then
                  0x10222cae47ff4810001d979028879003bb673a99670fffe2686fd7850ff8b6abedeca4d004a76d3041c410001d979028831003bb673a9962901870209ac9a1c9 else
                  0x1023f03d88ade7f003bb673a996730001d97902886f039dc0ed1ce64f0001d97902884b003bb673a9962b0001d979028827023f03d88ade1f0222cae47ff41a9)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x103ada3c3cc0685023f03d88ade81003d8fecac1e74fffe2686fd7855096e2f9568e050fffe2686fd784d003d8fecac1e2d023f03d88ade2103ada3c3cc061c9 else
                0x10222cae47ff487023f03d88ade830001d97902887b003bb673a996770001d979028857039dc0ed1ce6530001d979028833003bb673a9962f023f03d88ade229) else
              (if s < 43 then
                0x101870209ac9a85003bb673a996790001d979028871004a76d3041c60ff8b6abedeca54fffe2686fd7851003bb673a996310001d9790288290222cae47ff4209 else
                (if s < 44 then
                  0x103ada3c3cc068b01870209ac9a87003bb673a9967b0001d979028877004a76d3041c63055db2e02d4c570001d979028853003bb673a996330001d97902882f03ada3c3cc0622a else
                  0x10222cae47ff48d01870209ac9a89003d8fecac1e7d004a76d3041c64ff8f1db0e3da59003d8fecac1e346))) else
            (if s < 47 then
              (if s < 46 then
                0xff518dc437bc7f004a76d3041c4301870209ac9a2b0222cae47ff4264 else
                0x103ada3c3cc0690ff518dc437bc8105d06ea84bfa5d004a76d3041c4501870209ac9a2d03ada3c3cc06286) else
              (if s < 48 then
                0x10222cae47ff492fffe2686fd788afffe2686fd7886ff4fb44b353483004a76d3041c4701870209ac9a2e6 else
                (if s < 49 then
                  0x1023f03d88ade90ff518dc437bc8503c605e2377861004a76d3041c55023f03d88ade310222cae47ff42c6 else
                  0x103ada3c3cc0697023f03d88ade92fffe2686fd788aff4fb44b353486fffe2686fd78830996748a837263004a76d3041c57023f03d88ade3303ada3c3cc062e9)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x10222cae47ff499023f03d88ade94ff518dc437bc8903c605e2377865004a76d3041c59023f03d88ade346 else
                0x101870209ac9a96ff4fb44b35348afffe2686fd7886fffe2686fd7883004a76d3041c670222cae47ff4326) else
              (if s < 53 then
                0x103ada3c3cc069d01870209ac9a98ff518dc437bc8d061ae57b50166903ada3c3cc06345 else
                (if s < 54 then
                  0x10222cae47ff49f01870209ac9a9aff518dc437bc8f004a76d3041c6a4 else
                  0x10674ae5c071e6d003d8fecac1e49023f03d88ade3d03ada3c3cc0638ff8f1db0e3da2503c605e237780d05d06ea84bfa047))) else
            (if s < 57 then
              (if s < 56 then
                0x10001d97902887302c5311f38906f0001d97902884f003bb673a9964b023f03d88ade3f0222cae47ff43b0001d97902882aff8d4437e1522703c605e237780e9 else
                0x10001d97902887904e7fc03b884710001d979028855003bb673a9964d023f03d88ade40fffe2686fd782cff8b6abedeca2903c605e23778108) else
              (if s < 58 then
                0x1004a76d3041c7f03e95a37759c730001d97902886f003bb673a9964f0001d97902884b01870209ac9a4303ada3c3cc063eff8d4437e1522b0001d97902882705d06ea84bfa0aa else
                (if s < 59 then
                  0x1004a76d3041c81003d8fecac1e75003d8fecac1e5101870209ac9a450222cae47ff440fffe2686fd7830ff8d4437e1522cfffe2686fd78288 else
                  0x1004a76d3041c830001d97902887b025e8158298a770001d979028857003bb673a9965301870209ac9a470001d979028832ff8d4437e1522e8))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1004a76d3041c9105705c412236790001d979028871003bb673a996550001d97902884d03ada3c3cc0644ff8b6abedeca30fffe2686fd782d05d06ea84bfa109 else
                0x1004a76d3041c9301c2b87d56307b0001d979028877003bb673a996570001d9790288530222cae47ff446ff8d4437e152330001d97902882e8) else
              (if s < 63 then
                0x1004a76d3041c9503e75cdad8ac7d003d8fecac1e58ff8f1db0e3da344 else
                (if s < 64 then
                  0x105eca79c56e47f004a76d3041c72ff518dc437bc5b023f03d88ade4f03ada3c3cc064b03c605e237781f05d06ea84bfa167 else
                  0x1023f03d88ade81004a76d3041c74ff518dc437bc5d023f03d88ade510222cae47ff44d03c605e23778206))) else
            (if s < 67 then
              (if s < 66 then
                0x10461cebd0ad283004a76d3041c76fffe2686fd7866fffe2686fd7862ff4fb44b35345f023f03d88ade5303c605e23778227 else
                0x103f81a96d02284ff518dc437bc6101870209ac9a5503ada3c3cc065105d06ea84bfa1c5) else
              (if s < 68 then
                0x1004a76d3041c86fffe2686fd7866ff4fb44b353462fffe2686fd785f01870209ac9a570222cae47ff4526 else
                (if s < 69 then
                  0x1026d41b7841088ff518dc437bc6501870209ac9a583 else
                  0x1004a76d3041c970534a5cd78a08aff4fb44b353466fffe2686fd7862fffe2686fd785f03ada3c3cc065705d06ea84bfa227)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1004a76d3041c9901870209ac9a8cff518dc437bc690222cae47ff4584 else
                0x1004a76d3041c9b03a9ccee2c8e8eff518dc437bc6a3) else
              (if s < 73 then
                0x1053e35608ea091004a76d3041c79023f03d88ade6103ada3c3cc065d03c605e237783105d06ea84bfa286 else
                (if s < 74 then
                  0x10190919cc29a93004a76d3041c7b023f03d88ade630222cae47ff45f03c605e23778325 else
                  0xfffe2686fd789cfffe2686fd789903b18308400695004a76d3041c7d023f03d88ade6503c605e23778346))) else
            (if s < 78 then
              (if s < 76 then
                0x102ff318803c297004a76d3041c8b01870209ac9a6703ada3c3cc066305d06ea84bfa2e5 else
                (if s < 77 then
                  0xfffe2686fd789cff4fb44b353498fffe2686fd7895004a76d3041c8d01870209ac9a690222cae47ff4646 else
                  0x1017458a8b7b09b004a76d3041c8f01870209ac9a6a3)) else
              (if s < 79 then
                0x104ced0ebb1f09cfffe2686fd7898fffe2686fd789503ada3c3cc066905d06ea84bfa345 else
                (if s < 80 then
                  0x1012306a0e8729f0222cae47ff46a2 else
                  0x10345d1856866a01)))))))

theorem tail20_valid : tail20.valid = true := by decide +kernel

def tail21 : Block where
  ops := [
    ⟨2243494881213,[(false,1,0)],2,false,true,true,(3,0)⟩,
    ⟨2939276417938,[(true,1,0)],3,false,true,true,(3,0)⟩,
    ⟨580818462001,[(false,3,1)],4,true,true,true,(4,1)⟩,
    ⟨1427348601316,[(true,3,1)],5,true,true,true,(4,1)⟩,
    ⟨254949791277,[(false,0,2)],8,false,true,false,(2,0)⟩,
    ⟨604218310100,[(false,3,0)],8,false,true,true,(4,1)⟩,
    ⟨227552994335,[(true,0,2)],9,false,true,false,(2,0)⟩,
    ⟨858922230721,[(true,3,0)],9,false,true,true,(4,1)⟩,
    ⟨155842715342,[(true,1,2)],15,false,true,false,(3,0)⟩,
    ⟨61017408603,[(false,3,2)],16,false,true,true,(4,1)⟩,
    ⟨60695610018,[(true,3,2)],17,false,true,true,(4,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x106cfab0c4a94001 else
                0x101195c6f7ba8370076b8622c5a130414b56e4f7a07012ae0cc5318024) else
              (if s < 3 then
                0x102a953f1c32a6d018ff78247823900e0aed07498250069f66e483e15096d6a7c069e0d0558b50db72409087d83ca99fc047 else
                (if s < 4 then
                  0x1010e76f4ca623701ac7ea930b8070414b56e4f7a023 else
                  0x101195c6f7ba83d010e76f4ca62390076b8622c5a190558b50db7240d0989d4538f54090558b50db724046))) else
            (if s < 7 then
              (if s < 6 then
                0x102a953f1c32a73018ff78247823f010e76f4ca623b00e0aed074982b0069f66e483e1b0414b56e4f7a0f021657c818760a7 else
                0x103a7202b3e2a6d0298a93673c83d004891e63d9c25004891e63d9c1909e66ed399400d0558b50db72409096d6a7c069e047) else
              (if s < 8 then
                0x103a7202b3e2a6f01195c6f7ba8430298a93673c83f004891e63d9c270076b8622c5a1f004891e63d9c1b02fda4f43a1a0f0414b56e4f7a0a8 else
                (if s < 9 then
                  0x102a953f1c32a7903a7202b3e2a71018ff7824782450298a93673c84100e0aed0749831004891e63d9c290069f66e483e21004891e63d9c1d090c48531954109 else
                  0x1001c69d788b637063c88d29584130076b8622c5a023)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x101195c6f7ba849001c69d788b6390069f66e483e250414b56e4f7a1901ef25c53efa150069f66e483e046 else
                0x102a953f1c32a7f018ff78247824b001c69d788b63b0076b8622c5a27096d6a7c069e1f0558b50db7241b07f72384c908167) else
              (if s < 13 then
                0x1010e76f4ca6249001c69d788b63d004891e63d9c250161ee55b944190414b56e4f7a15004891e63d9c0d0076b8622c5a087 else
                (if s < 14 then
                  0x101195c6f7ba84f010e76f4ca624b001c69d788b63f0069f66e483e2b004891e63d9c270558b50db7241f0a96ab32b8d21b0558b50db72417004891e63d9c0f0069f66e483e0aa else
                  0x102a953f1c32a85018ff782478251010e76f4ca624d001c69d788b6410076b8622c5a2d004891e63d9c290414b56e4f7a2101d88968851e1d004891e63d9c109))) else
            (if s < 17 then
              (if s < 16 then
                0x103a7202b3e2a7f0298a93673c84f001c69d788b643090abab3a6941f0558b50db7241b096d6a7c069e170076b8622c5a0e7 else
                0x103a7202b3e2a8101195c6f7ba8550298a93673c851001c69d788b6450069f66e483e3103795806e860210414b56e4f7a1d0069f66e483e108) else
              (if s < 18 then
                0x102a953f1c32a8b03a7202b3e2a83018ff7824782570298a93673c853001c69d788b6470076b8622c5a33083d56270ac4227 else
                (if s < 19 then
                  0x10038ad528dfa6d001c437b054449070b54a220a225004891e63d9c190069f66e483e15004891e63d9c0d00e0aed07498047 else
                  0x10038ad528dfa6f01195c6f7ba85b001c437b05444b0414b56e4f7a2b01734c560d4227004891e63d9c1b0076b8622c5a17004891e63d9c0e8))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x102a953f1c32a910038ad528dfa71018ff78247825d001c437b05444d096d6a7c069e310558b50db7242d08d2b148384229004891e63d9c1d004891e63d9c109 else
                0x10038ad528dfa73010e76f4ca625b001c437b05444f019f9658c92a2b0414b56e4f7a270069f66e483e1b00e0aed074980a7) else
              (if s < 23 then
                0x10038ad528dfa7501195c6f7ba861010e76f4ca625d001c437b0544510558b50db724310989adf70be22d0558b50db724290076b8622c5a1c8 else
                (if s < 24 then
                  0x102a953f1c32a970038ad528dfa77018ff782478263010e76f4ca625f001c437b0544530414b56e4f7a330222f35f79202e7 else
                  0x103a7202b3e2a910038ad528dfa790298a93673c861001c437b0544550990f49cf416310558b50db7242d096d6a7c069e290069f66e483e2100e0aed07498109))) else
            (if s < 27 then
              (if s < 26 then
                0x103a7202b3e2a930038ad528dfa7b01195c6f7ba8670298a93673c863001c437b05445702b4ecb1790c330414b56e4f7a2f0076b8622c5a228 else
                0x102a953f1c32a9d03a7202b3e2a950038ad528dfa7d018ff7824782690298a93673c865001c437b05445908d052043c62347) else
              (if s < 28 then
                0x1048b6dd07bd437001c69d788b613010e76f4ca620701195c6f7ba8024 else
                (if s < 29 then
                  0x1018ff78247826d0076b8622c5a490414b56e4f7a3d02a953f1c32a39001c69d788b615010e76f4ca6209018ff7824782047 else
                  0x101195c6f7ba86f00e0aed074985b0069f66e483e4b096d6a7c069e430558b50db7243f05c2ab7bff623b001c69d788b617010e76f4ca620a8)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10298a93673c86d041dd88d6a843d0414b56e4f7a39001c69d788b6190298a93673c80d01195c6f7ba8086 else
                0x1018ff7824782730298a93673c86f0076b8622c5a4f0558b50db724430fbdde9907f23f0558b50db7243b001c69d788b61b0298a93673c80f018ff78247820a9) else
              (if s < 33 then
                0x101195c6f7ba8750298a93673c87100e0aed07498610069f66e483e510414b56e4f7a4504111699866841001c69d788b61d0298a93673c8108 else
                (if s < 34 then
                  0x1010e76f4ca6273004891e63d9c5b004891e63d9c4f0617ff56211a430558b50db7243f096d6a7c069e3b001c69d788b61f01195c6f7ba80e8 else
                  0x1018ff782478279010e76f4ca6275004891e63d9c5d0076b8622c5a55004891e63d9c5102f1e5d800c6450414b56e4f7a41001c69d788b621018ff7824782109))) else
            (if s < 37 then
              (if s < 36 then
                0x101195c6f7ba87b010e76f4ca627700e0aed0749867004891e63d9c5f0069f66e483e57004891e63d9c5304c73dc2d55447001c69d788b6228 else
                0x1001c437b05446d044d62c0dd74490076b8622c5a39001c437b054425010e76f4ca621901195c6f7ba8146) else
              (if s < 38 then
                0x1018ff78247827f001c437b05446f0069f66e483e5b0414b56e4f7a4f03c2b014c5bc4b0069f66e483e3b001c437b054427010e76f4ca621b018ff7824782169 else
                (if s < 39 then
                  0x101195c6f7ba881001c437b0544710076b8622c5a5d096d6a7c069e550558b50db7245105916260451e4d001c437b054429010e76f4ca621c8 else
                  0x10298a93673c87f001c437b054473004891e63d9c5b04285f6409c04f0414b56e4f7a4b004891e63d9c430076b8622c5a3f001c437b05442b0298a93673c81f01195c6f7ba81aa)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1018ff7824782850298a93673c881001c437b0544750069f66e483e61004891e63d9c5d0558b50db72455111fcca24820510558b50db7244d004891e63d9c450069f66e483e41001c437b05442d0298a93673c821018ff78247821cd else
                0x101195c6f7ba8870298a93673c883001c437b0544770076b8622c5a63004891e63d9c5f0414b56e4f7a5704285f6409c053004891e63d9c47001c437b05442f0298a93673c822a) else
              (if s < 43 then
                0x1010e76f4ca6285001c437b05447905916260451e550558b50db72451096d6a7c069e4d0076b8622c5a45001c437b05443101195c6f7ba8208 else
                (if s < 44 then
                  0x1018ff78247828b010e76f4ca6287001c437b05447b0069f66e483e6703c2b014c5bc570414b56e4f7a530069f66e483e47001c437b054433018ff7824782229 else
                  0x101195c6f7ba88d010e76f4ca6289001c437b05447d0076b8622c5a69044d62c0dd7459001c437b0544346))) else
            (if s < 47 then
              (if s < 46 then
                0x1001c69d788b67f04c73dc2d5545b004891e63d9c4f0069f66e483e4b004891e63d9c4300e0aed074983b010e76f4ca622b01195c6f7ba8268 else
                0x1018ff782478291001c69d788b6810414b56e4f7a6102f1e5d800c65d004891e63d9c510076b8622c5a4d004891e63d9c45010e76f4ca622d018ff7824782289) else
              (if s < 48 then
                0x101195c6f7ba893001c69d788b683096d6a7c069e670558b50db724630617ff56211a5f004891e63d9c53004891e63d9c47010e76f4ca622e8 else
                (if s < 49 then
                  0x10298a93673c891001c69d788b685041116998668610414b56e4f7a5d0069f66e483e5100e0aed07498410298a93673c83101195c6f7ba82c8 else
                  0x1018ff7824782970298a93673c893001c69d788b6870558b50db724670fbdde9907f2630558b50db7245f0076b8622c5a530298a93673c833018ff78247822e9)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x101195c6f7ba8990298a93673c895001c69d788b6890414b56e4f7a69041dd88d6a84650298a93673c8346 else
                0x1010e76f4ca6297001c69d788b68b05c2ab7bff62670558b50db72463096d6a7c069e5f0069f66e483e5700e0aed074984701195c6f7ba8328) else
              (if s < 53 then
                0x1018ff78247829d010e76f4ca6299001c69d788b68d02a953f1c32a690414b56e4f7a650076b8622c5a59018ff7824782347 else
                (if s < 54 then
                  0x101195c6f7ba89f010e76f4ca629b001c69d788b68f048b6dd07bd46a4 else
                  0x108d052043c626d001c437b0544490298a93673c83d018ff7824782390038ad528dfa2503a7202b3e2a0d02a953f1c32a047))) else
            (if s < 57 then
              (if s < 56 then
                0x10076b8622c5a7f0414b56e4f7a7302b4ecb1790c6f001c437b05444b0298a93673c83f01195c6f7ba83b0038ad528dfa2703a7202b3e2a0e8 else
                0x100e0aed07498910069f66e483e81096d6a7c069e790558b50db724750990f49cf41671001c437b05444d0298a93673c8410038ad528dfa2903a7202b3e2a109) else
              (if s < 58 then
                0x10222f35f7920730414b56e4f7a6f001c437b05444f010e76f4ca6243018ff78247823f0038ad528dfa2b02a953f1c32a0a7 else
                (if s < 59 then
                  0x10076b8622c5a850558b50db724790989adf70be2750558b50db72471001c437b054451010e76f4ca624501195c6f7ba8410038ad528dfa2c8 else
                  0x100e0aed07498970069f66e483e870414b56e4f7a7b019f9658c92a77001c437b054453010e76f4ca62470038ad528dfa2e7))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1004891e63d9c91004891e63d9c8508d2b1483842790558b50db72475096d6a7c069e71001c437b054455018ff7824782450038ad528dfa3102a953f1c32a109 else
                0x1004891e63d9c930076b8622c5a8b004891e63d9c8701734c560d427b0414b56e4f7a77001c437b05445701195c6f7ba8470038ad528dfa328) else
              (if s < 63 then
                0x100e0aed074989d004891e63d9c950069f66e483e8d004891e63d9c89070b54a220a27d001c437b0544590038ad528dfa347 else
                (if s < 64 then
                  0x1083d56270ac47f0076b8622c5a6f001c69d788b65b0298a93673c84f018ff78247824b03a7202b3e2a1f02a953f1c32a167 else
                  0x10069f66e483e910414b56e4f7a8503795806e860810069f66e483e71001c69d788b65d0298a93673c85101195c6f7ba84d03a7202b3e2a208))) else
            (if s < 67 then
              (if s < 66 then
                0x10076b8622c5a93096d6a7c069e8b0558b50db72487090abab3a69483001c69d788b65f0298a93673c85303a7202b3e2a227 else
                0x1004891e63d9c9101d88968851e850414b56e4f7a81004891e63d9c790076b8622c5a75001c69d788b661010e76f4ca6255018ff78247825102a953f1c32a1c9) else
              (if s < 68 then
                0x10069f66e483e97004891e63d9c930558b50db7248b0a96ab32b8d2870558b50db72483004891e63d9c7b0069f66e483e77001c69d788b663010e76f4ca625701195c6f7ba852a else
                (if s < 69 then
                  0x10076b8622c5a99004891e63d9c950414b56e4f7a8d0161ee55b94489004891e63d9c7d001c69d788b665010e76f4ca62587 else
                  0x107f72384c9088b0558b50db72487096d6a7c069e830076b8622c5a7b001c69d788b667018ff78247825702a953f1c32a227)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x10069f66e483e9d01ef25c53efa8d0414b56e4f7a890069f66e483e7d001c69d788b66901195c6f7ba8586 else
                0x10076b8622c5a9f063c88d295848f001c69d788b66a3) else
              (if s < 73 then
                0x1090c4853195491004891e63d9c850069f66e483e81004891e63d9c7900e0aed07498710298a93673c861018ff78247825d03a7202b3e2a3102a953f1c32a289 else
                (if s < 74 then
                  0x10414b56e4f7a9702fda4f43a1a93004891e63d9c870076b8622c5a83004891e63d9c7b0298a93673c86301195c6f7ba85f03a7202b3e2a328 else
                  0x1096d6a7c069e9d0558b50db7249909e66ed3994095004891e63d9c89004891e63d9c7d0298a93673c86503a7202b3e2a347))) else
            (if s < 78 then
              (if s < 76 then
                0x1021657c81876970414b56e4f7a930069f66e483e8700e0aed0749877010e76f4ca6267018ff78247826302a953f1c32a2e7 else
                (if s < 77 then
                  0x10558b50db7249d0989d4538f54990558b50db724950076b8622c5a89010e76f4ca626901195c6f7ba8646 else
                  0x10414b56e4f7a9f01ac7ea930b89b010e76f4ca626a3)) else
              (if s < 79 then
                0x1087d83ca99fc9d0558b50db72499096d6a7c069e950069f66e483e8d00e0aed074987d018ff78247826902a953f1c32a347 else
                (if s < 80 then
                  0x1012ae0cc53189f0414b56e4f7a9b0076b8622c5a8f01195c6f7ba86a4 else
                  0x106cfab0c4a94a01)))))))

theorem tail21_valid : tail21.valid = true := by decide +kernel

end Nematic.Tile.Catalog
