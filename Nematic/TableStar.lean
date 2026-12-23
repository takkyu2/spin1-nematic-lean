module

public import Nematic.ShortRow

/-!
# Four-site actions for star
-/

@[expose] public section
noncomputable section
namespace Nematic.Tile.Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def star0 : Block where
  ops := [
    ⟨-100026099400,[(false,1,2),(false,2,3),(true,2,0)],18,false,false,true,(1,1)⟩,
    ⟨-46640874231,[(false,3,2),(false,2,1),(true,2,0)],18,false,true,true,(1,1)⟩,
    ⟨-1408565189916,[(false,2,1),(true,2,0),(false,3,2)],19,false,true,true,(1,1)⟩,
    ⟨-1262506005847,[(false,1,2),(false,2,0),(true,2,3)],22,true,true,false,(1,1)⟩,
    ⟨370302920946,[(false,3,2),(false,2,0),(true,2,1)],22,true,true,true,(1,1)⟩,
    ⟨1299050289725,[(false,2,0),(true,2,3),(false,1,2)],23,true,true,false,(1,1)⟩,
    ⟨-2446795915233,[(false,2,0),(true,2,1),(false,3,2)],23,true,true,true,(1,1)⟩,
    ⟨-124493321127,[(true,1,2),(false,2,3),(true,2,0)],38,false,false,true,(1,1)⟩,
    ⟨-60651352355,[(true,3,2),(false,2,1),(true,2,0)],38,false,true,true,(1,1)⟩,
    ⟨1161456018381,[(false,2,3),(true,2,0),(true,1,2)],39,false,false,true,(1,1)⟩,
    ⟨-1638710467253,[(false,2,1),(true,2,0),(true,3,2)],39,false,true,true,(1,1)⟩,
    ⟨33083941444,[(true,3,2),(false,2,0),(true,2,1)],42,true,true,true,(1,1)⟩,
    ⟨-143483819815,[(false,2,0),(true,2,3),(true,1,2)],43,true,true,false,(1,1)⟩,
    ⟨-1885816101287,[(false,2,0),(true,2,1),(true,3,2)],43,true,true,true,(1,1)⟩,
    ⟨-1137892090850,[(false,0,2),(false,2,3),(true,2,1)],66,false,false,false,(1,1)⟩,
    ⟨233853999469,[(false,0,2),(false,2,1),(true,2,3)],66,false,true,false,(1,1)⟩,
    ⟨176310296765,[(false,2,3),(true,2,1),(true,0,2)],87,false,false,false,(1,1)⟩,
    ⟨795830693488,[(false,2,1),(true,2,3),(true,0,2)],87,false,true,false,(1,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x0 else
                0x0) else
              (if s < 3 then
                0xfa1d4cb95bf26cfba56e9fb64d48ffd71d25e9893cfea0c0f3bc1c38fcc6843c82262501433ba5359818ffddd9f7964114ffc787c0bf0e0cfead2ef59fed08fd2bc9e0f24a04a else
                (if s < 4 then
                  0x0 else
                  0xf949bc6aaea76cfccb61d88ba448fdc64f99401f3cfeb80af8e2e438fd16bd9b719f25005637c628f218fff523fcbd0914fe1c875f69110cfead2ef59fed049))) else
            (if s < 7 then
              (if s < 6 then
                0x101d0769de1e57eff0319b0cb666effc74dad82115b01c65855b1864efeab78bcdd194affd3bbaf65e243001e30e65dc63effddd9f796413affe878f38e7627009fcb9beb911effc6772546b11afea0c0f3bc1c1701377916048a0ed else
                0xfa92b8d98b156cfd01d4a1651148fcbd5ff1dc3d3d00d3844649c738fd2698db365724ff4d481ec5101900d77c1b0c3614fa272f700a5e0cfe1c875f691108ffc787c0bf0e04a) else
              (if s < 8 then
                0x100041d799f347f0144def53d3a72ffb05b8d4a8e5afe24937a11a94f01c65855b1864aff4d481ec510430164a3f28cbf3f010f82fad7623b005f7fb27a2a2afcbd5ff1dc3d1efdef5c82e0dc1afed35cba43351701377916048a0ad else
                (if s < 9 then
                  0x10112448fa66a90feb8aba9f15085008504ce34018100427b3cc5a6790044f09d971c74ffcd0f1c96837100c1d49a51246100d8c6ba88a75d003007a38a8e54ffbf9c1809d350fed3a1a1dbca4d00f16fcb102645000c10884d1640fd9943b99f7230fc77ef6cd4242cfd392f1aeb4129000c10884d162100f16fcb10261d0234f96961c6113 else
                  0x0)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x100cb0e1928656d00e2581e4f2d3cffe8b5fad9383900d77c1b0c360cfff523fcbd0908ffddd9f79641046 else
                0xfc148cfeb2d872fd3db1a180b56f0159c7ef49c85afec125f85cb34efe3e1096a3624b001caeeb6fa342fc64daf960243efead2ef59fed3afd453800a92c2afe27844c8f3226ffc74dad82111afed35cba43350efea0c0f3bc1c0ad) else
              (if s < 13 then
                0xffe41437a8c46cfef710589c1e3d00ed03df0ca638ff4d481ec5100d005637c628f20901433ba53598046 else
                (if s < 14 then
                  0xff77a93acc9f7efe48ec63ebfc72fc38491cc7356f004b5bc2e5fb5afe89089218cb4efe055e4425734b00a193890eed42fe012f6b0d883f00407fbfa3043afe82753ea54b2afe48ec99e65926ffb05b8d4a8e1effc74dad821116fdef5c82e0dc0effc6772546b10af else
                  0xfeb8aba9f150910111790d069681016c57e76f0378ff37f88235df750040ef59b78f70fec2c9f221af6100cb9b91b57f5cfebfbeedc52854ff80fe9bdc4550febfbeedc5284d01fb700b707344ffcbb999859140fee1c7ec2abb30fee1c0bc0ced2cffe64ba78b1d290111790d06962100f16fcb1026111))) else
            (if s < 17 then
              (if s < 16 then
                0xfe68f5a5e26c72fc45aefbffe56f007468ac86b85afed8ad04ce3d4efe9d90491d8c4afe1c875f691142fb731f99bd5f3efde4807f9de53aff3bc07353bb2afd766fbb5be426ffb05b8d4a8e1afcbd5ff1dc3d0f009fcb9beb910ad else
                0x1008504ce3401910111790d069684ffca0881383f79001d77ab655375001011cc2ca371019ba352fd9d60fec2c9f221af5cfdb8307f0efc54fed984cbda4a50fdb8307f0efc4cfeda13f7487745010b6507efea4100ab2c1a7d4d31002853aea84a2cffbd9a7f546e290111790d06961d000c10884d16111) else
              (if s < 18 then
                0x101d0769de1e59700041d799f3492ff77a93acc9f86ff0c1ad41e647aff7c0df6b25176fca7677bc3c066fedb456ed77d62fd8cc6be86d05f005f7fb27a2a56ffe878f38e765301377916048a470164e83733aa330008823584e62ed else
                (if s < 19 then
                  0xffbfa1e0d53f6d000fdb3fc4b83cffafc6a1108738fd2698db36570cfd16bd9b719f08fcc6843c8226046 else
                  0xff0c1ad41e647effe878f38e7672ff2d8321758b4effde97b2a8d94afed8ad04ce3d42fec125f85cb33efed8ad04ce3d3afd766fbb5be41efe48ec99e6591afe27844c8f3216ffe878f38e760ab))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x100427b3cc5a691016c57e76f0384ffca0881383f80fb01c9cc43b678fd986bf2936574faa026154c5970ff0267a5f0c160ffe64ba78b1d5cfd6435fab23854ffe44c6e3fbe50fe50a08ec89d4cfea837e1539e44fec9a98c159240fa984035628a30fe50a08ec89d2cfc5e7082e2ec28ffbd9a7f546e20ffe64ba78b1d1cfd392f1aeb41113 else
                0xff7c0df6b2517f005f7fb27a2a6f00b94b34ae704efec2c2c203e14afe3e1096a36242fe9d90491d8c3efe3e1096a3623aff3bc07353bb1efe82753ea54b1afd453800a92c17005f7fb27a2a0eb) else
              (if s < 23 then
                0x10044f09d971c90ff37f88235df85001d77ab655380fd986bf2936578fbf64115b25e70fff1e0e5cedd610007b3f4e2445cfb4dd71730ef54fbd5764340db50fb144e7271fd4cfebfbeedc52844fdb8307f0efc40fe745624742830fe50a08ec89d29002853aea84a20fee1c0bc0ced1cfc77ef6cd424111 else
                (if s < 24 then
                  0x10144def53d3a92fc148cfeb2d88afe48ec63ebfc86fe68f5a5e26c82ffe878f38e767afe31a294bf9166fe7f5f62bfc662fe27844c8f325efd9ccf892e8a57010d0d21031652ffc74dad821146ff107f900416330008823584e622d else
                  0xffcd0f1c9683910040ef59b78f85001011cc2ca380faa026154c5978fbf64115b25e74f8ab819059107100ab2c1a7d4d60fead7a55927e5cfe745624742854ffce795f2c5750fe7140488ea34cffd137facbbe44fe17b031892640fe5b42b2453030fe74562474282cfa984035628a2900ab2c1a7d4d20fee1c7ec2abb1cfd9943b99f72113))) else
            (if s < 27 then
              (if s < 26 then
                0xff0319b0cb6696fd3db1a180b58afc38491cc73586fc45aefbffe583005f7fb27a2a76ff3bc07353bb66fd5c8205cff462fd79859741695f01e7c0a308ad56ff63f5ea4ef852ffb05b8d4a8e46ff107f9004162f0164e83733aa22d else
                0xfa1d4cb95bf29cf949bc6aaea798fa92b8d98b159500cb0e1928658cffe41437a8c488ffbfa1e0d53f7d0008823584e6690164e83733aa64ff107f90041659007de9fcbca634a) else
              (if s < 28 then
                0x0 else
                (if s < 29 then
                  0x10008823584e66cfeda0cc72aa949012e756e5a3d3cffafc6a110872500ed03df0ca618ffe8b5fad9381500d3844649c70cfeb80af8e2e408fea0c0f3bc1c049 else
                  0xfca7677bc3c07efe31a294bf9172ff3bc07353bb6efc38491cc7354efd3a8037882f4b00a2012f87a83efe3e1096a3622afed8ad04ce3d26fde4807f9de51f00407fbfa3041afead2ef59fed17010f82fad7620effddd9f796410ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10164e83733aa6d003672c8d96d49012e756e5a3d39000fdb3fc4b824fef710589c1e1900e2581e4f2d14fcbd5ff1dc3d0cfdc64f99401f08ffd71d25e989049 else
                0xfedb456ed77d7efe7f5f62bfc672fd5c8205cff46eff77a93acc9f5afc49cc759f194efde5039c94bd4afed5a80b44f74300a2012f87a83afe9d90491d8c2afec125f85cb326fb731f99bd5f1efe012f6b0d881afc64daf96024170164a3f28cbf0f001e30e65dc60af) else
              (if s < 33 then
                0x100c1d49a512490fec2c9f221af85019ba352fd9d80ff0267a5f0c178fff1e0e5cedd7500ab2c1a7d4d710111790d06965d001d77ab6553550095169a60a450ffe704e28be64cffe3039eac5944fe17b031892630fdb8307f0efc2cfec9a98c159229010b6507efea20ffcbb99985911d000c10884d16111 else
                (if s < 34 then
                  0xfd8cc6be86d07efe27844c8f3272fd79859741696efc0f3c3326784efe48ec63ebfc4afed5a80b44f73efe3e1096a3622afed8ad04ce3d26fe1c875f69111f00a193890eed1b001caeeb6fa316ff4d481ec5100effd3bbaf65e20ad else
                  0x100d8c6ba88a79100cb9b91b57f84fec2c9f221af80ffe64ba78b1d790007b3f4e24474fead7a55927e710111790d069661005debbb0b365500250391605350ff37f88235df4cffe3039eac5940ffd137facbbe30febfbeedc5282cfea837e1539e28feda13f748772101fb700b70731d00f16fcb1026111))) else
            (if s < 37 then
              (if s < 36 then
                0xffc74dad821196ffb05b8d4a8e930159c7ef49c88b004b5bc2e5fb87007468ac86b882ff77a93acc9f63010e6c2c63cd5700290ce9a0bd52ffb05b8d4a8e32ffc74dad82112f01377916048a22b else
                0xff107f9004166d003672c8d96d3cfeda0cc72aa938fd01d4a165110cfccb61d88ba408fba56e9fb64d046) else
              (if s < 38 then
                0x1005f7fb27a2a7efd9ccf892e8a7301e7c0a308ad6f010e6c2c63cd5b0047f8a608a04efe48ec63ebfc42fde5039c94bd3efd3a8037882f3afec2c2c203e12affde97b2a8d926fe9d90491d8c1efe055e4425731afe3e1096a3621701c65855b1860efeab78bcdd190af else
                (if s < 39 then
                  0x1003007a38a8e90febfbeedc52884fdb8307f0efc80fd6435fab23878fb4dd71730ef74fe745624742871001d77ab655361005debbb0b365cf98ead0845c350ff37f88235df44ffe704e28be640fe7140488ea330fb144e7271fd2cfe50a08ec89d28fdb8307f0efc20febfbeedc5281cfed3a1a1dbca111 else
                  0xffe878f38e767f010d0d21031672ff63f5ea4ef86f00290ce9a0bd5b0047f8a608a04afc0f3c33267842fc49cc759f193efc38491cc7353b00b94b34ae702aff2d8321758b26fed8ad04ce3d1efe89089218cb1afec125f85cb316fe24937a11a90f01c65855b1860af)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffbf9c1809d390ff80fe9bdc4584fed984cbda4a80ffe44c6e3fbe78fbd5764340db74ffce795f2c57710095169a60a4610025039160535cf98ead0845c354f4bf8fec433050f98ead0845c34d002503916053450095169a60a440ffce795f2c5730fbd5764340db2cffe44c6e3fbe28fed984cbda4a20ff80fe9bdc451cffbf9c1809d3113 else
                0x101c65855b18696fe24937a11a992fec125f85cb38afe89089218cb86fed8ad04ce3d82ff2d8321758b7b00b94b34ae7076fc38491cc73566fc49cc759f1962fc0f3c3326785f0047f8a608a05700290ce9a0bd46ff63f5ea4ef833010d0d2103162effe878f38e7622f) else
              (if s < 43 then
                0xfed3a1a1dbca90febfbeedc52884fdb8307f0efc80fe50a08ec89d78fb144e7271fd74fe7140488ea370ffe704e28be660ff37f88235df5cf98ead0845c351005debbb0b3645001d77ab655340fe745624742830fb4dd71730ef2cfd6435fab23828fdb8307f0efc20febfbeedc5281d003007a38a8e111 else
                (if s < 44 then
                  0xfeab78bcdd199701c65855b18692fe3e1096a3628afe055e44257386fe9d90491d8c82ffde97b2a8d97afec2c2c203e176fd3a8037882f66fde5039c94bd62fe48ec63ebfc5f0047f8a608a053010e6c2c63cd4701e7c0a308ad32fd9ccf892e8a2f005f7fb27a2a22f else
                  0xfba56e9fb64d9cfccb61d88ba498fd01d4a1651194feda0cc72aa969003672c8d96d64ff107f900416346))) else
            (if s < 47 then
              (if s < 46 then
                0x101377916048a7effc74dad821172ffb05b8d4a8e6f00290ce9a0bd4f010e6c2c63cd4aff77a93acc9f3f007468ac86b81f004b5bc2e5fb1b0159c7ef49c816ffb05b8d4a8e0effc74dad82110ab else
                0x100f16fcb10269101fb700b707384feda13f7487780fea837e1539e78febfbeedc52874ffd137facbbe70ffe3039eac5960ff37f88235df5500250391605351005debbb0b364d0111790d069640fead7a55927e310007b3f4e2442cffe64ba78b1d28fec2c9f221af2100cb9b91b57f1d00d8c6ba88a7111) else
              (if s < 48 then
                0xffd3bbaf65e296ff4d481ec51093001caeeb6fa38b00a193890eed86fe1c875f691182fed8ad04ce3d7afe3e1096a36276fed5a80b44f762fe48ec63ebfc56fc0f3c33267852fd798597416932fe27844c8f322efd8cc6be86d022d else
                (if s < 49 then
                  0x1000c10884d1690ffcbb999859185010b6507efea80fec9a98c159278fdb8307f0efc74fe17b031892670ffe3039eac595cffe704e28be6550095169a60a451001d77ab65534d0111790d06964500ab2c1a7d4d30fff1e0e5cedd2cff0267a5f0c129019ba352fd9d20fec2c9f221af1d00c1d49a5124111 else
                  0x1001e30e65dc6970164a3f28cbf92fc64daf960248afe012f6b0d8886fb731f99bd5f82fec125f85cb37afe9d90491d8c7700a2012f87a866fed5a80b44f75efde5039c94bd56fc49cc759f1952ff77a93acc9f46fd5c8205cff432fe7f5f62bfc62efedb456ed77d22f)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffd71d25e9899cfdc64f99401f98fcbd5ff1dc3d9500e2581e4f2d8cfef710589c1e89000fdb3fc4b87d012e756e5a3d69003672c8d96d590164e83733aa349 else
                0xffddd9f7964197010f82fad76292fead2ef59fed8b00407fbfa30486fde4807f9de582fed8ad04ce3d7afe3e1096a3627700a2012f87a862fd3a8037882f56fc38491cc73552ff3bc07353bb32fe31a294bf912efca7677bc3c022d) else
              (if s < 53 then
                0xfea0c0f3bc1c9cfeb80af8e2e49900d3844649c794ffe8b5fad9388d00ed03df0ca688ffafc6a110877d012e756e5a3d64feda0cc72aa9590008823584e6349 else
                (if s < 54 then
                  0x0 else
                  0x1007de9fcbca66cff107f900416490164e83733aa3d0008823584e638ffbfa1e0d53f24ffe41437a8c41900cb0e19286514fa92b8d98b150cf949bc6aaea708fa1d4cb95bf204a))) else
            (if s < 57 then
              (if s < 56 then
                0x10164e83733aa7eff107f90041672ffb05b8d4a8e5aff63f5ea4ef84f01e7c0a308ad4afd798597416942fd5c8205cff43eff3bc07353bb3b005f7fb27a2a2afc45aefbffe51efc38491cc7351afd3db1a180b516ff0319b0cb660ad else
                0xfd9943b99f7290fee1c7ec2abb8500ab2c1a7d4d80fa984035628a78fe745624742874fe5b42b2453070fe17b031892660ffd137facbbe5cfe7140488ea354ffce795f2c5750fe74562474284cfead7a55927e4500ab2c1a7d4d40f8ab8190591030fbf64115b25e2cfaa026154c5929001011cc2ca3210040ef59b78f1cffcd0f1c9683113) else
              (if s < 58 then
                0x10008823584e67eff107f9004166effc74dad82115b010d0d2103164efd9ccf892e8a4afe27844c8f3242fe7f5f62bfc63efe31a294bf913affe878f38e7626fe68f5a5e26c1efe48ec63ebfc1afc148cfeb2d8170144def53d3a0ed else
                (if s < 59 then
                  0xfc77ef6cd42490fee1c0bc0ced85002853aea84a80fe50a08ec89d78fe745624742870fdb8307f0efc60febfbeedc5285cfb144e7271fd54fbd5764340db50fb4dd71730ef4d0007b3f4e24444fff1e0e5cedd40fbf64115b25e30fd986bf2936529001d77ab655320ff37f88235df1d0044f09d971c111 else
                  0x1005f7fb27a2a92fd453800a92c8afe82753ea54b86ff3bc07353bb82fe3e1096a36266fe9d90491d8c62fe3e1096a3625efec2c2c203e15700b94b34ae7053005f7fb27a2a32ff7c0df6b25122b))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfd392f1aeb4190ffe64ba78b1d84ffbd9a7f546e80fc5e7082e2ec78fe50a08ec89d74fa984035628a70fec9a98c159260fea837e1539e5cfe50a08ec89d54ffe44c6e3fbe50fd6435fab2384cffe64ba78b1d44ff0267a5f0c140faa026154c5930fd986bf293652cfb01c9cc43b628ffca0881383f21016c57e76f031d00427b3cc5a6113 else
                0xffe878f38e7696fe27844c8f328afe48ec99e65986fd766fbb5be482fed8ad04ce3d66fec125f85cb362fed8ad04ce3d5effde97b2a8d956ff2d8321758b52ffe878f38e762eff0c1ad41e6422b) else
              (if s < 63 then
                0xfcc6843c82269cfd16bd9b719f98fd2698db365794ffafc6a1108769000fdb3fc4b864ffbfa1e0d53f346 else
                (if s < 64 then
                  0x10008823584e6730164e83733aa6f01377916048a5affe878f38e764f005f7fb27a2a4afd8cc6be86d042fedb456ed77d3efca7677bc3c03aff7c0df6b2512aff0c1ad41e6426ff77a93acc9f1b00041d799f340f01d0769de1e50ad else
                  0x1000c10884d16910111790d069684ffbd9a7f546e79002853aea84a7500ab2c1a7d4d71010b6507efea60feda13f748775cfdb8307f0efc54fed984cbda4a50fdb8307f0efc4cfec2c9f221af45019ba352fd9d41001011cc2ca331001d77ab65532cffca0881383f290111790d06961d008504ce3401111))) else
            (if s < 67 then
              (if s < 66 then
                0x1009fcb9beb9196fcbd5ff1dc3d92ffb05b8d4a8e86fd766fbb5be47aff3bc07353bb76fde4807f9de566fb731f99bd5f62fe1c875f69115efe9d90491d8c56fed8ad04ce3d53007468ac86b846fc45aefbffe532fe68f5a5e26c2ed else
                0x100f16fcb1026910111790d069680ffe64ba78b1d78fee1c0bc0ced74fee1c7ec2abb70ffcbb99985916101fb700b70735cfebfbeedc52854ff80fe9bdc4550febfbeedc5284d00cb9b91b57f44fec2c9f221af410040ef59b78f30ff37f88235df2d016c57e76f03290111790d069620feb8aba9f150111) else
              (if s < 68 then
                0xffc6772546b196fdef5c82e0dc92ffc74dad82118affb05b8d4a8e82fe48ec99e6597afe82753ea54b7700407fbfa30466fe012f6b0d886300a193890eed5efe055e44257356fe89089218cb53004b5bc2e5fb46fc38491cc73532fe48ec63ebfc2eff77a93acc9f22f else
                (if s < 69 then
                  0x101433ba535989d005637c628f298ff4d481ec5109500ed03df0ca668fef710589c1e64ffe41437a8c4346 else
                  0xfea0c0f3bc1c96fed35cba433592ffc74dad821186fe27844c8f327afd453800a92c76fead2ef59fed66fc64daf9602463001caeeb6fa35efe3e1096a36256fec125f85cb3530159c7ef49c846fd3db1a180b532fc148cfeb2d82ed)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffddd9f796419cfff523fcbd099900d77c1b0c3694ffe8b5fad9386900e2581e4f2d6500cb0e192865346 else
                0x0) else
              (if s < 73 then
                0x10234f96961c69100f16fcb102685000c10884d1680fd392f1aeb4178fc77ef6cd42474fd9943b99f7271000c10884d166100f16fcb10265cfed3a1a1dbca54ffbf9c1809d351003007a38a8e4d00d8c6ba88a74500c1d49a512440ffcd0f1c9683310044f09d971c2d00427b3cc5a629008504ce340120feb8aba9f1501d0112448fa66a113 else
                (if s < 74 then
                  0x101377916048a96fed35cba43358afdef5c82e0dc86fcbd5ff1dc3d83005f7fb27a2a77010f82fad762670164a3f28cbf62ff4d481ec5105f01c65855b18656fe24937a11a952ffb05b8d4a8e470144def53d3a2f00041d799f3422d else
                  0xffc787c0bf0e9cfe1c875f691198fa272f700a5e9500d77c1b0c368cff4d481ec51088fd2698db36577d00d3844649c768fcbd5ff1dc3d64fd01d4a1651158fa92b8d98b1534a))) else
            (if s < 78 then
              (if s < 76 then
                0x101377916048a92fea0c0f3bc1c8affc6772546b187009fcb9beb9182ffe878f38e767affddd9f7964167001e30e65dc662ffd3bbaf65e25efeab78bcdd195701c65855b18652ffc74dad821146ff0319b0cb663301d0769de1e522d else
                (if s < 77 then
                  0xfead2ef59fed9cfe1c875f691194fff523fcbd098d005637c628f288fd16bd9b719f7cfeb80af8e2e468fdc64f99401f64fccb61d88ba458f949bc6aaea7349 else
                  0x0)) else
              (if s < 79 then
                0xfd2bc9e0f24a9cfead2ef59fed98ffc787c0bf0e94ffddd9f796418d01433ba5359888fcc6843c82267cfea0c0f3bc1c68ffd71d25e98964fba56e9fb64d58fa1d4cb95bf234a else
                (if s < 80 then
                  0x0 else
                  0x0)))))))

theorem star0_valid : star0.valid = true := by decide +kernel

def star1 : Block where
  ops := [
    ⟨-278004678655,[(false,2,3),(false,1,0),(true,1,2)],28,true,true,false,(1,1)⟩,
    ⟨3388964605054,[(false,1,0),(true,1,2),(false,2,3)],29,true,true,false,(1,1)⟩,
    ⟨2527848414986,[(false,2,3),(false,1,2),(true,1,0)],36,false,false,true,(1,1)⟩,
    ⟨-5492673406323,[(false,1,2),(true,1,0),(false,2,3)],37,false,false,true,(1,1)⟩,
    ⟨-1122409267,[(true,2,3),(false,1,0),(true,1,2)],48,true,true,false,(1,1)⟩,
    ⟨1390189543911,[(false,1,0),(true,1,2),(true,2,3)],49,true,true,false,(1,1)⟩,
    ⟨-1920376711075,[(true,2,3),(false,1,2),(true,1,0)],56,false,false,true,(1,1)⟩,
    ⟨220883293685,[(false,1,2),(true,1,0),(true,2,3)],57,false,false,true,(1,1)⟩,
    ⟨-1514290074801,[(false,0,1),(false,2,1),(true,2,3)],72,false,true,false,(2,1)⟩,
    ⟨-288779155339,[(false,2,1),(true,2,3),(false,0,1)],73,false,true,false,(2,1)⟩,
    ⟨-1248452507150,[(true,0,1),(false,2,3),(true,2,1)],80,false,false,false,(2,1)⟩,
    ⟨-1400298358344,[(false,2,3),(true,2,1),(true,0,1)],81,false,false,false,(2,1)⟩,
    ⟨421010276644,[(false,2,3),(true,2,1),(false,1,2)],65,false,false,true,(2,1)⟩,
    ⟨-326862983568,[(false,2,1),(true,2,3),(false,3,2)],65,false,true,true,(2,1)⟩,
    ⟨-10027177357920,[(false,3,2)],2,false,true,true,(3,1)⟩,
    ⟨682450209749,[(true,3,2)],3,false,true,true,(3,1)⟩,
    ⟨-1807011054893,[(true,3,1)],7,false,true,true,(3,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xedc2bb4f9b40001 else
                0xedc2bb4f9b40021) else
              (if s < 3 then
                0x1023f90e98ad36cfe23fba905934901cf05bec6363d024c8f81bf0a38f7c1b6dfea1324fe9c980fc9f318fb0123271a8d14fdb9507769c00cfd4db2a8d99708e85e20a14e6e04a else
                (if s < 4 then
                  0xedc2bb4f9b40061 else
                  0xff4767d9511f6cfe40e0a0d85d48feb9f7b6b9b83d024c8f81bf0a38f81f56367cdc24fedd526e89f218fb0123271a8d14fd974a2543aa0cedc2bb4f9b4008fd4db2a8d99704a))) else
            (if s < 7 then
              (if s < 6 then
                0x102f8291039b46effe31b082d364afb0123271a8d42fe16312f270b3efb0123271a8d3affa260a96d3727024c8f81bf0a1f020bd522ff0b1b024c8f81bf0a1702d453a94c7f0eedc2bb4f9b400ab else
                0xfb8fa51c639c6cfdb14698b40f48fbd28960b0823d020bd522ff0b38fb06d061663024ff3f58998b1618fe16312f270b14e66be76f1a820cfd974a2543aa08fdb9507769c004a) else
              (if s < 8 then
                0xff7bc6266d4372fccc771ca53a6effbc80852d424effb3e572ae704afedd526e89f242fbb529b9c0bd3efedd526e89f23b02d18e8d39c02b0015eb9daf9426feb9f7b6b9b81f02310be9c75a1afeb9f7b6b9b816eb3d5324932e0f02d453a94c7f0ae else
                (if s < 9 then
                  0xf98da967a7b778fa11e3413a7474f9d6836e196270ffefee30c3375500336dab95f550ffca6e26719b4cffbf45a1400145002d9fb2034841040b83714877310139f4e40eb72d00f2412b2b822903150e080c7e2100214bcc41251cf0e5fa772c2c10e else
                  0xedc2bb4f9b40361)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10458bbc90e656d0143adc101e74903150e080c7e3cedc2bb4f9b40390143adc101e724fe16312f270b0cfb0123271a8d08fb0123271a8d048 else
                0xff2cdd69c2b672feb9f7b6b9b86ef99dbb36e4805afb7ce5f7cd9f4efb0123271a8d4b00e9279188fd43035316ba37cc3eeb106df874d73afce04de803ac2afeb9f7b6b9b80f024c8f81bf0a0ab) else
              (if s < 13 then
                0x1002108e5a5f26cffffbd1964cd48ee24c17a9c643cffbf45a1400138ffffbd1964cd24ff3f58998b160cfedd526e89f208fe9c980fc9f3048 else
                (if s < 14 then
                  0x1004c72dd3c35730374b9aac9416ef9de7595a47f5afd1df028c71c4efc44d0e81c744af8bbc8042e7142ebde11f206243ef4df98bcbf0c3afe409dba3d2a2b0143adc101e72702310be9c75a0f020bd522ff0b0ac else
                  0xfe9c55292ec078fd7cbfb5b54174ff3f58998b1670ffbf45a140015d024c4c9b23d75500ab426a2a5a51024c8f81bf0a4cff7e8b42800244ee24c17a9c6440ffffbd1964cd30fe9f6d472b4f2d00214bcc412510c))) else
            (if s < 17 then
              (if s < 16 then
                0xfcb68b7ef5a67f0041559545d772fe76bb22822d6efd5589c8b2215af9eaaa2c07894efdd2f49aef804aebbc0b9fe00e42ffc07eef327a3efcd028e5e0c33afdf4c61386cd2affbcc36bc87526fcb68b7ef5a61efeb9f7b6b9b80f024c8f81bf0a0ae else
                0xfcb68b7ef5a680fb3490d2b08278faa539b1276774ff8d4c9bbee77103150e080c7e610062062b01245cfeed65624fad54fe8badf2c9da510031132351944cee24c17a9c6445062a1c1018fc4100336dab95f530ffa4168a0cda2d01771b6c97dc28fcb68b7ef5a62103150e080c7e110) else
              (if s < 18 then
                0xfcb68b7ef5a682ffbcc36bc8757afe5352b9d9bf77041b95408540670106873878c2630127d304b9e75f02d1d173d4f356fb2b2a05108a52f0f91523e8e346ffbcc36bc87532fe5352b9d9bf2efcb68b7ef5a622c else
                (if s < 19 then
                  0xf18a608b89756d02813541fe5e4902e7bd1184873cfe5eb2e86b503903c4a01c651224ffffbd1964cd190143adc101e714fb06d06166300cf81f56367cdc08f7c1b6dfea1304a else
                  0xffbcc36bc8757efe5e7001d01d72ef167154e27e6effffbd1964cd5affbc3d9e920f4f013dca6797aa4afd1df028c71c42fb92d1957d333efd1e330f624f3b01436ada66b42b013dca6797aa26ffbcc36bc8751f0143adc101e71b0015eb9daf940effa260a96d370af))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xf98da967a7b790fe9c55292ec084fb3490d2b08280fb926525e2ec78ff6ac291215974e86fbc6f6e1170fff031175e6a60fce00b0168795500336dab95f551013dca6797aa4d00ab426a2a5a44ff0350ffff4140fe13e9d9c8ca31013dca6797aa2901771b6c97dc2100f2412b2b82110 else
                0xfe5352b9d9bf7eef0085b732ea7304157f34d6da6f0143adc101e75b00f1afda461a4f0126c8c92f1d4afb0123271a8d42fdd2f49aef803efc44d0e81c743b013dca6797aa2b01436ada66b426fdf4c61386cd1efe409dba3d2a1afce04de803ac1702d18e8d39c00ef) else
              (if s < 23 then
                0xfa11e3413a7490fd7cbfb5b54184faa539b1276780ff6ac291215978ef0085b732ea74f9ee88896a3a7101771b6c97dc60ffffbd1964cd5cfc81c141b0ba54ff0599b40ee450fe40e0a0d85d4d024c4c9b23d74500311323519440fe744e4c6e5231013dca6797aa2cffa4168a0cda20fe9f6d472b4f1d0139f4e40eb7112 else
                (if s < 24 then
                  0xff7bc6266d4392ff2cdd69c2b68b004c72dd3c35870041559545d782fe5e7001d01d7aef0085b732ea770143adc101e766ffbcc36bc87562fe82884f58855700f1afda461a530143adc101e746fe5c30b2f3c433013dca6797aa2efe5352b9d9bf22e else
                  0xf9d6836e196290ff3f58998b1684ff8d4c9bbee780e86fbc6f6e1178f9ee88896a3a74fc080f7c822870fc9dde9d3a0b60fe9f6d472b4f5cff65fe26b46c550066db572bea510133ded860514d024c8f81bf0a4501bf36d624a040fa44bd64c6d430fe744e4c6e522cfe13e9d9c8ca2900336dab95f520ffffbd1964cd1d040b83714877113))) else
            (if s < 27 then
              (if s < 26 then
                0x102f8291039b496fccc771ca53a92feb9f7b6b9b88b0374b9aac94186fe76bb22822d82ef167154e27e7b04157f34d6da76fe40e0a0d85d66f94abed9a7c262fe409dba3d2a5f00f1afda461a56ff7943f0f5b752ffffbd1964cd46fd5c20cbea3032fe5c30b2f3c42effbcc36bc875230 else
                0x1023f90e98ad39cff4767d9511f98fb8fa51c639c950458bbc90e658d002108e5a5f288f18a608b89757cfe9f6d472b4f68fc27345d6c8b64ff4de08d39de58fa148231d1b834a) else
              (if s < 28 then
                0xedc2bb4f9b40121 else
                (if s < 29 then
                  0xfe9f6d472b4f6cfe9f6d472b4f48fe5eb2e86b5024ffbf45a1400118edc2bb4f9b4015020bd522ff0b0d024c8f81bf0a09024c8f81bf0a048 else
                  0x1041b954085407f0143adc101e772fe40e0a0d85d6f0312b37fc81d4f008d702297674afc44d0e81c742afd1e330f624f26fcd028e5e0c31ef4df98bcbf0c1aeb106df874d716fedd526e89f20efb0123271a8d0ac)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfc27345d6c8b6cff70a8de76e548fcb68b7ef5a63d02e7bd11848724ee24c17a9c641903150e080c7e14fbd28960b0820cfeb9f7b6b9b80901cf05bec636049 else
                0x10106873878c27effbcc36bc87572f94abed9a7c26efe76bb22822d4efee0c2dc71264afcb68b7ef5a63efdd2f49aef802afb92d1957d3326ffc07eef327a1eebde11f206241b035316ba37cc16fbb529b9c0bd0efe16312f270b0ad) else
              (if s < 33 then
                0x103150e080c7e80fff031175e6a7901771b6c97dc74fc9dde9d3a0b70faf1543e78f754ff8d4c9bbee750fae876455ef24cfcb68b7ef5a64101bf36d624a0310031132351942cff0350ffff4129062a1c1018fc20ee24c17a9c641d002d9fb2034810e else
                (if s < 34 then
                  0x10127d304b9e77efe409dba3d2a6eff1bfde1badc4f004c72dd3c354afb0123271a8d2afd1df028c71c26ebbc0b9fe00e1ef8bbc8042e711b00e9279188fd16fedd526e89f20efb0123271a8d0ab else
                  0xffbf45a14001850062062b012480ffffbd1964cd74fe9f6d472b4f70fedd526e89f254fefe5b542fe450fd7cbfb5b5414d024c8f81bf0a31024c4c9b23d72d00ab426a2a5a28ee24c17a9c6420ff7e8b4280021cffbf45a1400110d))) else
            (if s < 37 then
              (if s < 36 then
                0xf99dbb36e4808af9de7595a47f86fd5589c8b22182ffffbd1964cd7b0143adc101e776ffbf02baa4ce5704bac1f40f8952ffffbd1964cd330143adc101e72ef0f91523e8e322a else
                0xff4de08d39de6cef0085b732ea48ff70a8de76e53cfe9f6d472b4f3902813541fe5e24ffffbd1964cd190143adc101e714fdb14698b40f0cfe40e0a0d85d08fe23fba9059304a) else
              (if s < 38 then
                0x102d1d173d4f37efe82884f58857300f1afda461a6effbf02baa4ce5b0273ef36a6f74eef0085b732ea4b004c72dd3c3542fee0c2dc71263f008d702297673b0126c8c92f1d2b013dca6797aa26fdd2f49aef801efc44d0e81c741afb0123271a8d16ffb3e572ae700effe31b082d360b0 else
                (if s < 39 then
                  0xffefee30c33791024c4c9b23d784feed65624fad80fce00b01687978fc81c141b0ba74ff65fe26b46c70faf1543e78f760fedd526e89f25cf9594b1a8b9350ef0085b732ea4cfd7cbfb5b54144fae876455ef2410133ded8605130fe40e0a0d85d2d013dca6797aa2900311323519421024c8f81bf0a1cffca6e26719b112 else
                  0xfb2b2a05108a7f00f1afda461a72ff7943f0f5b76f04bac1f40f895aebe2e87187b84f0273ef36a6f74aff1bfde1badc42fe76bb22822d3f0312b37fc81d3b00f1afda461a2affbc3d9e920f26f9eaaa2c07891efd1df028c71c1afb7ce5f7cd9f16ffbc80852d420ef)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x100336dab95f59100ab426a2a5a84fe8badf2c9da8100336dab95f578ff0599b40ee4750066db572bea70ff8d4c9bbee760fefe5b542fe45cf9594b1a8b9354e37d5d13eccc50f9594b1a8b934cfefe5b542fe444ff8d4c9bbee7410066db572bea30ff0599b40ee42d00336dab95f528fe8badf2c9da2100ab426a2a5a1d00336dab95f5113 else
                0xffbc80852d4292fb7ce5f7cd9f8afd1df028c71c86f9eaaa2c078982ffbc3d9e920f7b00f1afda461a770312b37fc81d66fe76bb22822d62ff1bfde1badc5f0273ef36a6f756ebe2e87187b85304bac1f40f8946ff7943f0f5b73300f1afda461a2efb2b2a05108a22f) else
              (if s < 43 then
                0xffca6e26719b91024c8f81bf0a8500311323519481013dca6797aa78fe40e0a0d85d750133ded8605170fae876455ef260fd7cbfb5b5415cef0085b732ea54f9594b1a8b9350fedd526e89f244faf1543e78f740ff65fe26b46c30fc81c141b0ba2cfce00b01687928feed65624fad21024c4c9b23d71cffefee30c337112 else
                (if s < 44 then
                  0xffe31b082d3696ffb3e572ae7092fb0123271a8d8afc44d0e81c7486fdd2f49aef8083013dca6797aa7b0126c8c92f1d77008d7022976766fee0c2dc712663004c72dd3c355eef0085b732ea570273ef36a6f752ffbf02baa4ce4700f1afda461a32fe82884f58852f02d1d173d4f3230 else
                  0xfe23fba905939cfe40e0a0d85d98fdb14698b40f950143adc101e78cffffbd1964cd8902813541fe5e7cfe9f6d472b4f68ff70a8de76e564ef0085b732ea58ff4de08d39de34a))) else
            (if s < 47 then
              (if s < 46 then
                0xf0f91523e8e37f0143adc101e772ffffbd1964cd6f04bac1f40f894effbf02baa4ce4b0143adc101e72affffbd1964cd26fd5589c8b2211ef9de7595a47f1af99dbb36e48016a else
                0xffbf45a1400190ff7e8b42800284ee24c17a9c648100ab426a2a5a79024c4c9b23d775024c8f81bf0a70fd7cbfb5b54154fefe5b542fe450fedd526e89f24cfe9f6d472b4f30ffffbd1964cd2d0062062b012420ffbf45a140011cd) else
              (if s < 48 then
                0xfb0123271a8d96fedd526e89f29300e9279188fd8af8bbc8042e7186ebbc0b9fe00e82fd1df028c71c7afb0123271a8d77004c72dd3c3556ff1bfde1badc52fe409dba3d2a330127d304b9e722b else
                (if s < 49 then
                  0x1002d9fb2034890ee24c17a9c6485062a1c1018fc80ff0350ffff41790031132351947501bf36d624a070fcb68b7ef5a660fae876455ef254ff8d4c9bbee750faf1543e78f74cfc9dde9d3a0b3101771b6c97dc2cfff031175e6a2903150e080c7e20e else
                  0xfe16312f270b96fbb529b9c0bd93035316ba37cc8aebde11f2062486ffc07eef327a82fb92d1957d337afdd2f49aef8076fcb68b7ef5a662fee0c2dc712656fe76bb22822d52f94abed9a7c232ffbcc36bc8752f0106873878c222d)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x101cf05bec6369cfeb9f7b6b9b898fbd28960b0829503150e080c7e8cee24c17a9c648902e7bd1184877cfcb68b7ef5a664ff70a8de76e558fc27345d6c8b349 else
                0xfb0123271a8d96fedd526e89f292eb106df874d78af4df98bcbf0c86fcd028e5e0c382fd1e330f624f7afc44d0e81c7477008d70229767570312b37fc81d52fe40e0a0d85d330143adc101e72f041b9540854022c) else
              (if s < 53 then
                0x1024c8f81bf0a9d024c8f81bf0a99020bd522ff0b94edc2bb4f9b408cffbf45a1400188fe5eb2e86b507cfe9f6d472b4f58fe9f6d472b4f348 else
                (if s < 54 then
                  0xedc2bb4f9b408e1 else
                  0xfa148231d1b86cff4de08d39de48fc27345d6c8b3cfe9f6d472b4f38f18a608b897525002108e5a5f2190458bbc90e6514fb8fa51c639c0cff4767d9511f09023f90e98ad304a))) else
            (if s < 57 then
              (if s < 56 then
                0xffbcc36bc8757efe5c30b2f3c472fd5c20cbea306effffbd1964cd5aff7943f0f5b74f00f1afda461a4afe409dba3d2a42f94abed9a7c23efe40e0a0d85d3b04157f34d6da2aef167154e27e26fe76bb22822d1f0374b9aac9411afeb9f7b6b9b816fccc771ca53a0f02f8291039b40b0 else
                0x1040b8371487790ffffbd1964cd8500336dab95f580fe13e9d9c8ca78fe744e4c6e5274fa44bd64c6d47101bf36d624a061024c8f81bf0a5d0133ded86051550066db572bea50ff65fe26b46c4cfe9f6d472b4f44fc9dde9d3a0b40fc080f7c822830f9ee88896a3a2ce86fbc6f6e1128ff8d4c9bbee720ff3f58998b161cf9d6836e1962113) else
              (if s < 58 then
                0xfe5352b9d9bf7f013dca6797aa72fe5c30b2f3c46f0143adc101e75b00f1afda461a4efe82884f58854affbcc36bc8753f0143adc101e73aef0085b732ea2afe5e7001d01d270041559545d71f004c72dd3c351aff2cdd69c2b616ff7bc6266d430ee else
                (if s < 59 then
                  0x10139f4e40eb790fe9f6d472b4f84ffa4168a0cda81013dca6797aa74fe744e4c6e527100311323519461024c4c9b23d75cfe40e0a0d85d54ff0599b40ee450fc81c141b0ba4cffffbd1964cd4501771b6c97dc40f9ee88896a3a30ef0085b732ea2cff6ac291215928faa539b1276720fd7cbfb5b5411cfa11e3413a74112 else
                  0x102d18e8d39c092fce04de803ac8afe409dba3d2a86fdf4c61386cd8301436ada66b47b013dca6797aa76fc44d0e81c7466fdd2f49aef8062fb0123271a8d5f0126c8c92f1d5700f1afda461a530143adc101e74704157f34d6da32ef0085b732ea2efe5352b9d9bf22f))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x100f2412b2b829101771b6c97dc81013dca6797aa78fe13e9d9c8ca70ff0350ffff416100ab426a2a5a5d013dca6797aa5500336dab95f550fce00b0168794cfff031175e6a40e86fbc6f6e1130ff6ac29121592cfb926525e2ec28fb3490d2b08220fe9c55292ec01cf98da967a7b7110 else
                0xffa260a96d37970015eb9daf94930143adc101e786ffbcc36bc87583013dca6797aa7b01436ada66b476fd1e330f624f66fb92d1957d3362fd1df028c71c5f013dca6797aa56ffbc3d9e920f52ffffbd1964cd46ef167154e27e32fe5e7001d01d2effbcc36bc87522f) else
              (if s < 63 then
                0xf7c1b6dfea139cf81f56367cdc98fb06d0616630950143adc101e78cffffbd1964cd8903c4a01c65127cfe5eb2e86b506902e7bd1184876502813541fe5e58f18a608b897534a else
                (if s < 64 then
                  0xfcb68b7ef5a67efe5352b9d9bf72ffbcc36bc8756ef0f91523e8e35afb2b2a05108a4f02d1d173d4f34b0127d304b9e7430106873878c23f041b954085403afe5352b9d9bf2affbcc36bc87526fcb68b7ef5a61ec else
                  0x103150e080c7e90fcb68b7ef5a68101771b6c97dc78ffa4168a0cda7500336dab95f571062a1c1018fc60ee24c17a9c645d00311323519454fe8badf2c9da50feed65624fad4d0062062b01244503150e080c7e40ff8d4c9bbee730faa539b127672cfb3490d2b08228fcb68b7ef5a6210))) else
            (if s < 67 then
              (if s < 66 then
                0x1024c8f81bf0a96feb9f7b6b9b892fcb68b7ef5a682ffbcc36bc8757afdf4c61386cd76fcd028e5e0c366ffc07eef327a62ebbc0b9fe00e5efdd2f49aef8056f9eaaa2c078952fd5589c8b22146fe76bb22822d330041559545d72efcb68b7ef5a622e else
                0x100214bcc412590fe9f6d472b4f74ffffbd1964cd70ee24c17a9c6460ff7e8b4280025d024c8f81bf0a5500ab426a2a5a51024c4c9b23d74cffbf45a1400144ff3f58998b1630fd7cbfb5b5412cfe9c55292ec028c) else
              (if s < 68 then
                0x1020bd522ff0b9702310be9c75a930143adc101e77afe409dba3d2a76f4df98bcbf0c66ebde11f2062462f8bbc8042e715efc44d0e81c7456fd1df028c71c52f9de7595a47f470374b9aac94133004c72dd3c352ec else
                (if s < 69 then
                  0xfe9c980fc9f39cfedd526e89f298ff3f58998b1694ffffbd1964cd7cffbf45a1400168ee24c17a9c6464ffffbd1964cd59002108e5a5f2348 else
                  0x1024c8f81bf0a96feb9f7b6b9b892fce04de803ac76eb106df874d767035316ba37cc6300e9279188fd5efb0123271a8d56fb7ce5f7cd9f52f99dbb36e48046feb9f7b6b9b832ff2cdd69c2b62eb)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfb0123271a8d9cfb0123271a8d98fe16312f270b950143adc101e77cedc2bb4f9b406903150e080c7e650143adc101e7590458bbc90e65348 else
                0xedc2bb4f9b406a1) else
              (if s < 73 then
                0xf0e5fa772c2c9100214bcc41258503150e080c7e8100f2412b2b82790139f4e40eb775040b8371487771002d9fb2034860ffbf45a140015cffca6e26719b5500336dab95f550ffefee30c3374cf9d6836e196230fa11e3413a742cf98da967a7b728e else
                (if s < 74 then
                  0x102d453a94c7f96eb3d5324932e92feb9f7b6b9b88b02310be9c75a86feb9f7b6b9b8830015eb9daf947b02d18e8d39c076fedd526e89f266fbb529b9c0bd62fedd526e89f25effb3e572ae7056ffbc80852d4252fccc771ca53a32ff7bc6266d432ee else
                  0xfdb9507769c09cfd974a2543aa98e66be76f1a8294fe16312f270b8cff3f58998b1688fb06d06166307d020bd522ff0b68fbd28960b08264fdb14698b40f58fb8fa51c639c34a))) else
            (if s < 78 then
              (if s < 76 then
                0xedc2bb4f9b409702d453a94c7f93024c8f81bf0a8b020bd522ff0b87024c8f81bf0a82ffa260a96d377afb0123271a8d66fe16312f270b62fb0123271a8d5effe31b082d365702f8291039b432b else
                (if s < 77 then
                  0xfd4db2a8d9979cedc2bb4f9b4098fd974a2543aa94fb0123271a8d8cfedd526e89f288f81f56367cdc7d024c8f81bf0a68feb9f7b6b9b864fe40e0a0d85d58ff4767d9511f34a else
                  0xedc2bb4f9b409a1)) else
              (if s < 79 then
                0xe85e20a14e6e9cfd4db2a8d99798fdb9507769c094fb0123271a8d8cfe9c980fc9f388f7c1b6dfea137d024c8f81bf0a6901cf05bec63664fe23fba9059359023f90e98ad334a else
                (if s < 80 then
                  0xedc2bb4f9b409e1 else
                  0xedc2bb4f9b40a01)))))))

theorem star1_valid : star1.valid = true := by decide +kernel

def star2 : Block where
  ops := [
    ⟨201032819218,[(false,3,2),(false,2,0),(true,2,1)],18,true,true,true,(1,1)⟩,
    ⟨571564979481,[(false,2,0),(true,2,1),(false,3,2)],19,true,true,true,(1,1)⟩,
    ⟨-543383599595,[(false,3,2),(false,2,1),(true,2,0)],22,false,true,true,(1,1)⟩,
    ⟨1009853920372,[(false,2,1),(true,2,0),(false,3,2)],23,false,true,true,(1,1)⟩,
    ⟨-19324886292,[(true,3,2),(false,2,0),(true,2,1)],38,true,true,true,(1,1)⟩,
    ⟨337664138501,[(false,2,0),(true,2,1),(true,3,2)],39,true,true,true,(1,1)⟩,
    ⟨-88993605917,[(true,3,2),(false,2,1),(true,2,0)],42,false,true,true,(1,1)⟩,
    ⟨653574224563,[(false,2,1),(true,2,0),(true,3,2)],43,false,true,true,(1,1)⟩,
    ⟨-448633464983,[(false,1,2),(false,2,0),(true,2,3)],66,true,true,false,(1,1)⟩,
    ⟨-657564232737,[(false,2,3),(true,2,0),(true,1,2)],87,true,false,false,(1,1)⟩,
    ⟨2741614085197,[(false,2,1),(true,2,0),(false,2,0)],25,false,true,true,(1,1)⟩,
    ⟨2059675039027,[(false,2,0),(true,2,1),(false,2,1)],25,true,true,true,(1,1)⟩,
    ⟨-423462372249,[(false,2,0),(true,2,3),(false,3,2)],65,true,true,true,(1,1)⟩,
    ⟨-3203722548122,[(false,2,1)],2,false,true,true,(1,1)⟩,
    ⟨-2500070563628,[(true,2,1)],3,false,true,true,(1,1)⟩,
    ⟨-15058841225,[(true,1,0)],5,true,true,false,(0,1)⟩,
    ⟨1438339868350,[(true,3,0)],7,true,true,true,(1,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xfa2c2682d8cc001 else
                0xfa2c2682d8cc021) else
              (if s < 3 then
                0x10429b8d562916d001bbd72ab8849008513ed75193d0388e77541f0390390d100610e25017542ce6b241901ffd0bf4a621504de444fc2010d02e3ed93e1c4090298cc4b46e204a else
                (if s < 4 then
                  0xfa2c2682d8cc121 else
                  0x10256fe5281456d00e6ca6917b849008513ed75193d00eb1ffbf4743904f4f7d8b95f25020e5cb0574518fc2bf742232e15028c6d766f4c0cfff8fcd8a2ee0902e3ed93e1c404a))) else
            (if s < 7 then
              (if s < 6 then
                0x1023b2f2649e372ff978b5c97696eff9d67acfc674eff978b5c97694aff817bd0461543021f434993913eff817bd046153aff9d67acfc672afefe717aab4827036974eaf8c11f02d05b090ca01afd959b6dd18d16ff66e61e13df0f029dc7794d7c0ae else
                0x101bde47095246d00e6ca6917b849008513ed75193d0052061a085338fa94eeb8d3d324fd822d0d98ed1901ffd0bf4a62150093ae717d520d028c6d766f4c0904de444fc20104a) else
              (if s < 8 then
                0xff66e61e13df73002ece7d621242ff95b49b75f13f002ece7d62123af59ff6e01a74270264a2206a4c1efdd8727dabf41b0264a2206a4c16fb73d05d41a80eff66e61e13df0aa else
                (if s < 9 then
                  0x101392748ffb878ff971204a1f674ff2e9d61395f70ff842f63f63654ffe6c7b6f9cf50ff7e531391384d0204ad97615b450552466f59433105b4dec25cdc2cfa53471d229828fadab67b55871cfcdf6412b6e210c else
                  0xfa2c2682d8cc061)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x101ffd0bf4a620cfc2bf742232e0901ffd0bf4a62043 else
                0x1029dc7794d7c7f011ad767c69073007119f44e856eff17306bbc065affc56c07480d4f020b49506cfd4b0080d4976a6543025b53e55e013f006c9bcc3a893b02ae0c5ad6692b01cb9439ce9f26fff8fcd8a2ee1f0456dffa9c6e1b0296c451f06a170264a2206a4c0efd959b6dd18d0b0) else
              (if s < 13 then
                0xff66e61e13df6cff66e61e13df38fb73d05d41a824f59ff6e01a7418fd822d0d98ed0d020e5cb0574509017542ce6b24047 else
                (if s < 14 then
                  0x100ea322943067300d3b247521e6effb04a4da8275b00c6fa8c9cc54effd01a2a231a4affdf18cb0a39430087645525933eff31c61dee3c3b031680fe3f002afda1fcea13e0270456dffa9c6e1efe54b9fcb0621b0456dffa9c6e16fdd8727dabf40f02d05b090ca00af else
                  0x1029dc7794d7c84ff9134c118dd78ff5f41ac98ce75002a4ea304fe70ff66e61e13df5d00e6a021976055022040c28c8b5100e6a02197604cfecdcc3c27be4501db0e58981f31011001622bef2cfd4edeb5d9c728f83dbe5967f01cfadab67b558710e))) else
            (if s < 17 then
              (if s < 16 then
                0x101834c0b2f277300d3b247521e6effb04a4da8275b00c6fa8c9cc54effd01a2a231a4b00b3e26ad72b4301f547d6dea63f00068fbdbb2e3afd42a78117cc2b022e2c8cd23826fff8fcd8a2ee1f0456dffa9c6e1afff8fcd8a2ee170264a2206a4c0f036974eaf8c10af else
                0xff6cc3619cf878ff6cc3619cf874ff6cc3619cf87100705b7ecbfc5500705b7ecbfc5100705b7ecbfc4d02699c805b3030fc95c30333fc2d02699c805b30289) else
              (if s < 18 then
                0x1029dc7794d7c8aff9d67acfc677aff978b5c976977017033e9698d67017033e9698d6300d71a077d6c5f023b2f2649e356fefe717aab4852ff66e61e13df46ff9d67acfc6732f9c3b1df70352f029dc7794d7c22c else
                (if s < 19 then
                  0xfe9bd927a7af6cfe9bd927a7af38fb73d05d41a824fb73d05d41a818fa94eeb8d3d30d04f4f7d8b95f090390d100610e047 else
                  0xff9d67acfc677efefe717aab4872ff9d67acfc674b00c6fa8c9cc542ffc56c07480d3f00c6fa8c9cc53afb73d05d41a827022e2c8cd2381efda1fcea13e01b01cb9439ce9f16f59ff6e01a740efefe717aab480ac))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x101392748ffb890ff9134c118dd84ff6cc3619cf88101581851beda7901ad9aae342575018b78041fa270ffeb479156e3610236af4beccf5d002b3791750854ffe247dc9cbb50ffe7862c7c584cffe5119c42a84500705b7ecbfc4104bbfd77455e310222a98b18122d0198bd6e15282902699c805b3020fd4edeb5d9c71cfa53471d2298113 else
                0xff978b5c97697eff9d67acfc6772ff978b5c97694affd01a2a231a42ff6d81d71f813effd01a2a231a3afd42a78117cc1f031680fe3f001b02ae0c5ad66916ff9d67acfc670aa) else
              (if s < 23 then
                0xff971204a1f690ff5f41ac98ce84ff6cc3619cf88101ad9aae342579004075a8ef1670ffeb479156e360fffb8025a2ec5d017ef678526b5500028529a55751013568c2f4bd4d00e6a02197604500705b7ecbfc4102fac56838d130fff8fcd8a2ee2d0222a98b181228fc95c30333fc21011001622bef1d05b4dec25cdc112 else
                (if s < 24 then
                  0x1023b2f2649e396ff66e61e13df93011ad767c6908b00ea322943068701834c0b2f2782fefe717aab487aff9d67acfc6777004e9e59dd05670289cd8026e863004e9e59dd055eff2f16b92ed256ff9d67acfc6752ff978b5c97693301d896d3464a2ef9c3b1df703522f else
                  0xff2e9d61395f91002a4ea304fe84ff6cc3619cf881018b78041fa279004075a8ef16750080eb51de2c70ffeb479156e360ff930b823a555d008373a0919654ffd20f4850b2510039e5eb33e84d008407ce93c74500705b7ecbfc410028b47aa7803102fac56838d12d04bbfd77455e2902699c805b302101db0e58981f1d0552466f5943113))) else
            (if s < 27 then
              (if s < 26 then
                0xff978b5c976997007119f44e858b00d3b247521e8700d3b247521e8300982c0f3ab367002fb76bd21c6300982c0f3ab35eff9d67acfc6756fa2c2682d8cc32ff978b5c97692eff9d67acfc6722b else
                0x10429b8d562919d0256fe5281459901bde470952494ff66e61e13df88fe9bd927a7af7d01d2ba82e14c68ff34f30993d058fb33d40f4de8348) else
              (if s < 28 then
                0xfa2c2682d8cc361 else
                (if s < 29 then
                  0x101d2ba82e14c6cff34f30993d048fcc9edfc264838fe9bd927a7af24ff66e61e13df190052061a08530d00eb1ffbf474090388e77541f0048 else
                  0x1017033e9698d7f004e9e59dd057300982c0f3ab36f045de321f9805b02b3407a47514f0401a0fa33744b0456dffa9c6e43027751c7a73b3eff21cd3984543affd01a2a231a2b00c6fa8c9cc52700068fbdbb2e1eff31c61dee3c1b006c9bcc3a8917002ece7d62120eff817bd046150b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfa2c2682d8cc49008513ed75190d008513ed751909008513ed7519044 else
                0x1017033e9698d7f0289cd8026e873002fb76bd21c6f045de321f9805b0250a82743b84efdc552d9a3a94b01d88b0b9821430296c451f06a3f027751c7a73b3aff6d81d71f812affc56c07480d2701f547d6dea61f0087645525931b025b53e55e0116ff95b49b75f10f021f434993910b0) else
              (if s < 33 then
                0xffeb479156e378ffeb479156e374ffeb479156e37101eb1850a1455501eb1850a14550fc173ed37a114d00705b7ecbfc3100705b7ecbfc2d00705b7ecbfc289 else
                (if s < 34 then
                  0x100d71a077d6c7f004e9e59dd057300982c0f3ab36ef9fdda0213f45afe2710d788f94f0368871847534aff2be99bcefc4301d88b0b98213f0456dffa9c6e3affd01a2a231a2b00c6fa8c9cc52700b3e26ad72b1effdf18cb0a391b0080d4976a6517002ece7d62120eff817bd046150b0 else
                  0xff66e61e13df850236af4beccf78fffb8025a2ec74ff930b823a5570f59ff6e01a745d01a74482f69854fce493514fb85101a16832919a4cfe1197d68f2445008407ce93c73100e6a02197602cffe5119c42a828fecdcc3c27be1d0204ad97615b10e))) else
            (if s < 37 then
              (if s < 36 then
                0xff17306bbc068affb04a4da82786ffb04a4da82783045de321f98067045de321f98062f9fdda0213f45eff66e61e13df56fb73d05d41a852fb73d05d41a846ff66e61e13df22a else
                0xff34f30993d06cfa2c2682d8cc3cff34f30993d03900e6ca6917b80d00e6ca6917b809001bbd72ab88046) else
              (if s < 38 then
                0x1023b2f2649e37eff2f16b92ed272ff9d67acfc676eff66e61e13df5afefe717aab484f01d896d3464a4b03688718475342fdc552d9a3a93f0401a0fa33743aff978b5c97692aff9d67acfc6726ffd01a2a231a1effd01a2a231a1b020b49506cfd16ff978b5c97690af else
                (if s < 39 then
                  0xff842f63f6369100e6a02197608500705b7ecbfc81002b3791750879017ef678526b75008373a091967101eb1850a1456101a74482f6985cfff8fcd8a2ee550644f051bfa950fff8fcd8a2ee4d01a16832919a44fc173ed37a11410039e5eb33e831013568c2f4bd2cffe7862c7c582900705b7ecbfc2100e6a02197601cff7e53139138113 else
                  0xfefe717aab487eff9d67acfc6772fb73d05d41a85af59ff6e01a744efefe717aab484afe2710d788f9430250a82743b83f02b3407a47513b00c6fa8c9cc51f00c6fa8c9cc51affc56c07480d16ff9d67acfc670ac)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffe6c7b6f9cf91022040c28c8b8500705b7ecbfc80ffe247dc9cbb7900028529a55774ffd20f4850b27101eb1850a14560fce493514fb85d0644f051bfa9550206547393b2510644f051bfa94cfce493514fb84501eb1850a14540ffd20f4850b23100028529a5572cffe247dc9cbb2900705b7ecbfc21022040c28c8b1cffe6c7b6f9cf113 else
                0xff9d67acfc6796ffc56c07480d8b00c6fa8c9cc58700c6fa8c9cc58302b3407a4751670250a82743b862fe2710d788f95efefe717aab4856f59ff6e01a7452fb73d05d41a846ff9d67acfc672efefe717aab4822c) else
              (if s < 43 then
                0xff7e531391389100e6a02197608500705b7ecbfc80ffe7862c7c5879013568c2f4bd750039e5eb33e870fc173ed37a116101a16832919a5cfff8fcd8a2ee550644f051bfa950fff8fcd8a2ee4d01a74482f6984501eb1850a14541008373a0919631017ef678526b2d002b379175082900705b7ecbfc2100e6a02197601cff842f63f636113 else
                (if s < 44 then
                  0xff978b5c976997020b49506cfd8affd01a2a231a86ffd01a2a231a82ff9d67acfc677aff978b5c9769770401a0fa337466fdc552d9a3a9630368871847535f01d896d3464a56fefe717aab4852ff66e61e13df46ff9d67acfc6732ff2f16b92ed22f023b2f2649e322f else
                  0x1001bbd72ab889d00e6ca6917b89900e6ca6917b894ff34f30993d068fa2c2682d8cc64ff34f30993d0346))) else
            (if s < 47 then
              (if s < 46 then
                0xff66e61e13df7efb73d05d41a85afb73d05d41a84eff66e61e13df4af9fdda0213f443045de321f9803f045de321f9803affb04a4da8271effb04a4da8271aff17306bbc0616a else
                0x10204ad97615b90fecdcc3c27be84ffe5119c42a87900e6a021976075008407ce93c770fe1197d68f245d01a16832919a54fce493514fb85101a74482f6984cf59ff6e01a7444ff930b823a5530fffb8025a2ec2d0236af4beccf28ff66e61e13df1ce) else
              (if s < 48 then
                0xff817bd0461597002ece7d6212930080d4976a658affdf18cb0a398700b3e26ad72b8300c6fa8c9cc57affd01a2a231a770456dffa9c6e6701d88b0b982162ff2be99bcefc5f03688718475356fe2710d788f952f9fdda0213f44700982c0f3ab333004e9e59dd052f00d71a077d6c230 else
                (if s < 49 then
                  0x100705b7ecbfc7900705b7ecbfc7500705b7ecbfc70fc173ed37a115501eb1850a1455101eb1850a1454cffeb479156e330ffeb479156e32cffeb479156e3289 else
                  0x1021f4349939196ff95b49b75f193025b53e55e018b0087645525938701f547d6dea682ffc56c07480d7aff6d81d71f8177027751c7a73b670296c451f06a6301d88b0b98215efdc552d9a3a9570250a82743b853045de321f98047002fb76bd21c330289cd8026e82f017033e9698d230)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1008513ed75199d008513ed751999008513ed751994fa2c2682d8cc584 else
                0xff817bd0461597002ece7d621293006c9bcc3a898aff31c61dee3c8700068fbdbb2e8300c6fa8c9cc57affd01a2a231a76ff21cd39845467027751c7a73b630456dffa9c6e5f0401a0fa33745702b3407a475153045de321f9804700982c0f3ab333004e9e59dd052f017033e9698d230) else
              (if s < 53 then
                0x10388e77541f09d00eb1ffbf474990052061a085394ff66e61e13df88fe9bd927a7af7cfcc9edfc264868ff34f30993d05901d2ba82e14c348 else
                (if s < 54 then
                  0xfa2c2682d8cc6a1 else
                  0xfb33d40f4de86cff34f30993d04901d2ba82e14c38fe9bd927a7af24ff66e61e13df1901bde47095240d0256fe528145090429b8d56291048))) else
            (if s < 57 then
              (if s < 56 then
                0xff9d67acfc677eff978b5c976972fa2c2682d8cc6eff9d67acfc674b00982c0f3ab343002fb76bd21c3f00982c0f3ab33b00d3b247521e1f00d3b247521e1b007119f44e8516ff978b5c97690ab else
                0x10552466f59439101db0e58981f8502699c805b308104bbfd77455e7902fac56838d1750028b47aa7807100705b7ecbfc61008407ce93c75d0039e5eb33e854ffd20f4850b251008373a091964cff930b823a5544ffeb479156e3410080eb51de2c31004075a8ef162d018b78041fa228ff6cc3619cf821002a4ea304fe1cff2e9d61395f113) else
              (if s < 58 then
                0xf9c3b1df70357f01d896d3464a72ff978b5c97696eff9d67acfc674eff2f16b92ed24b004e9e59dd05430289cd8026e83f004e9e59dd053aff9d67acfc672afefe717aab482701834c0b2f271f00ea322943061b011ad767c69016ff66e61e13df0f023b2f2649e30af else
                (if s < 59 then
                  0x105b4dec25cdc91011001622bef84fc95c30333fc810222a98b181278fff8fcd8a2ee7502fac56838d17100705b7ecbfc6100e6a02197605d013568c2f4bd5500028529a55751017ef678526b4cfffb8025a2ec44ffeb479156e341004075a8ef163101ad9aae342528ff6cc3619cf820ff5f41ac98ce1cff971204a1f6112 else
                  0xff9d67acfc679702ae0c5ad6698b031680fe3f0086fd42a78117cc82ffd01a2a231a66ff6d81d71f8162ffd01a2a231a5eff978b5c976956ff9d67acfc672eff978b5c976922a))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfa53471d229890fd4edeb5d9c78502699c805b30810198bd6e1528790222a98b18127504bbfd77455e7100705b7ecbfc60ffe5119c42a85cffe7862c7c5854ffe247dc9cbb51002b379175084d0236af4beccf44ffeb479156e341018b78041fa23101ad9aae34252d01581851beda28ff6cc3619cf820ff9134c118dd1d01392748ffb8113 else
                0xfefe717aab4896f59ff6e01a749301cb9439ce9f8afda1fcea13e087022e2c8cd23882fb73d05d41a87b00c6fa8c9cc566ffc56c07480d6300c6fa8c9cc55eff9d67acfc6756fefe717aab482eff9d67acfc6722c) else
              (if s < 63 then
                0x10390d100610e9d04f4f7d8b95f98fa94eeb8d3d394fb73d05d41a888fb73d05d41a87cfe9bd927a7af68fe9bd927a7af347 else
                (if s < 64 then
                  0x1029dc7794d7c7ef9c3b1df703572ff9d67acfc676eff66e61e13df5afefe717aab484f023b2f2649e34b00d71a077d6c43017033e9698d3f017033e9698d3aff978b5c97692aff9d67acfc6727029dc7794d7c16c else
                  0x102699c805b3078fc95c30333fc7502699c805b307100705b7ecbfc5500705b7ecbfc5100705b7ecbfc4cff6cc3619cf830ff6cc3619cf82cff6cc3619cf8289))) else
            (if s < 67 then
              (if s < 66 then
                0x1036974eaf8c1970264a2206a4c92fff8fcd8a2ee8b0456dffa9c6e86fff8fcd8a2ee83022e2c8cd2387afd42a78117cc7700068fbdbb2e6701f547d6dea66300b3e26ad72b5effd01a2a231a5700c6fa8c9cc552ffb04a4da8274700d3b247521e3301834c0b2f272ef else
                0xfadab67b558790f83dbe5967f084fd4edeb5d9c779011001622bef7501db0e58981f70fecdcc3c27be5d00e6a021976055022040c28c8b5100e6a02197604cff66e61e13df45002a4ea304fe30ff5f41ac98ce2cff9134c118dd29029dc7794d7c1ce) else
              (if s < 68 then
                0x102d05b090ca096fdd8727dabf4930456dffa9c6e8afe54b9fcb062870456dffa9c6e82fda1fcea13e07b031680fe3f0076ff31c61dee3c6700876455259362ffdf18cb0a395effd01a2a231a5700c6fa8c9cc552ffb04a4da8274700d3b247521e3300ea322943062ef else
                (if s < 69 then
                  0x1017542ce6b249d020e5cb0574598fd822d0d98ed94f59ff6e01a7488fb73d05d41a87cff66e61e13df68ff66e61e13df347 else
                  0xfd959b6dd18d970264a2206a4c930296c451f06a8b0456dffa9c6e86fff8fcd8a2ee8301cb9439ce9f7b02ae0c5ad66977006c9bcc3a8967025b53e55e01630080d4976a655f020b49506cfd56ffc56c07480d52ff17306bbc0647007119f44e8533011ad767c6902f029dc7794d7c230)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x101ffd0bf4a629cfc2bf742232e9901ffd0bf4a62943 else
                0xfa2c2682d8cc9a1) else
              (if s < 73 then
                0xfcdf6412b6e290fadab67b558784fa53471d22987905b4dec25cdc750552466f5943710204ad97615b5cff7e5313913854ffe6c7b6f9cf50ff842f63f6364cff2e9d61395f30ff971204a1f62d01392748ffb828c else
                (if s < 74 then
                  0xff66e61e13df96fb73d05d41a8930264a2206a4c8afdd8727dabf4870264a2206a4c82f59ff6e01a747b002ece7d621266ff95b49b75f163002ece7d62125eff66e61e13df2ea else
                  0x104de444fc2019d028c6d766f4c990093ae717d529501ffd0bf4a628cfd822d0d98ed88fa94eeb8d3d37d0052061a085369008513ed75196500e6ca6917b85901bde470952434a))) else
            (if s < 78 then
              (if s < 76 then
                0x1029dc7794d7c96ff66e61e13df92fd959b6dd18d8b02d05b090ca087036974eaf8c182fefe717aab487aff9d67acfc6776ff817bd0461567021f4349939162ff817bd046155eff978b5c976956ff9d67acfc6752ff978b5c976933023b2f2649e32ee else
                (if s < 77 then
                  0x102e3ed93e1c49cfff8fcd8a2ee99028c6d766f4c94fc2bf742232e8d020e5cb057458904f4f7d8b95f7d00eb1ffbf47469008513ed75196500e6ca6917b8590256fe52814534a else
                  0xfa2c2682d8cc8e1)) else
              (if s < 79 then
                0x10298cc4b46e29d02e3ed93e1c49904de444fc2019501ffd0bf4a628d017542ce6b24890390d100610e7d0388e77541f069008513ed751965001bbd72ab88590429b8d5629134a else
                (if s < 80 then
                  0xfa2c2682d8cc9e1 else
                  0xfa2c2682d8cca01)))))))

theorem star2_valid : star2.valid = true := by decide +kernel

def star3 : Block where
  ops := [
    ⟨158116980000,[(false,3,2),(false,1,0),(true,1,2)],58,false,true,true,(1,1)⟩,
    ⟨-158116980000,[(false,2,3),(true,2,1),(false,0,1)],59,false,false,true,(2,1)⟩,
    ⟨880664244421,[(false,2,3),(false,1,2),(true,1,0)],76,false,false,true,(1,1)⟩,
    ⟨-722547264421,[(false,1,0),(false,2,1),(true,2,3)],76,false,true,true,(2,1)⟩,
    ⟨-1709984370295,[(false,1,2),(true,1,0),(false,2,3)],77,false,false,true,(1,1)⟩,
    ⟨1551867390295,[(false,2,1),(true,2,3),(false,1,0)],77,false,true,true,(2,1)⟩,
    ⟨153423563121,[(true,0,1),(false,2,3),(true,2,1)],78,false,false,true,(2,1)⟩,
    ⟨-311540543121,[(true,3,2),(false,1,0),(true,1,2)],78,false,true,true,(1,1)⟩,
    ⟨-7884864019,[(false,2,3),(true,2,1),(true,0,1)],79,false,false,true,(2,1)⟩,
    ⟨166001844019,[(false,1,0),(true,1,2),(true,3,2)],79,false,true,true,(1,1)⟩,
    ⟨-158116980000,[(true,1,0),(false,2,1),(true,2,3)],96,false,true,true,(2,1)⟩,
    ⟨158116980000,[(false,2,1),(true,2,3),(true,1,0)],97,false,true,true,(2,1)⟩,
    ⟨3873061986712,[(false,1,2),(true,1,0),(false,0,1)],65,false,false,true,(1,1)⟩,
    ⟨1227194249746,[(false,1,0),(true,1,2),(false,2,1)],65,false,true,true,(1,1)⟩,
    ⟨498190452162,[(true,2,1)],3,false,true,true,(2,1)⟩,
    ⟨-1288947917849,[(true,2,0)],7,false,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x0 else
                0x0) else
              (if s < 3 then
                0xff599acd2e6e48ffd95984e0cd3d00cd0badf0c539005f49731a0025016643bda0a318ff9f6ae84aef1504044a6985560d02c4ad2703e609033123bd3f9a049 else
                (if s < 4 then
                  0x0 else
                  0x100a66532d1926cffdb2f7e5ae048fffe2a0685ed3d00cd0badf0c53901f689b93772250023b8c1c9711901f7a1791321150021e2c84f5e0d02c4ad2703e6049))) else
            (if s < 7 then
              (if s < 6 then
                0xff599acd2e6e6eff7e6b4ed38e4afe71dcfd318942fe4d0c7b8c693efe71dcfd31893afda7c96f37ce2b00c0f64aaac0270452d029d25d1f033d2494e15d1b0452d029d25d17011dba7a32120efda7c96f37ce0ac else
                0x101ebfef231786d00fbf8bc15a648fffe2a0685ed3d00f1dc2f95e53904f839dd8aae25010bb5afd4f51902f08b71a01315012bc27eaa400d0021e2c84f5e0904044a69855604a) else
              (if s < 8 then
                0x1014599bf5fe6730120c93dbac64f0023b8c1c97143004889436e913f0023b8c1c9713b0219b33647b82b00e7fcee0b8426fffe2a0685ed1f01df10ed1e631afffe2a0685ed1700e7fcee0b840f011dba7a32120ac else
                (if s < 9 then
                  0xfeba6640a01a74fe14010dce8871014599bf5fe6550024d081a52050ffa33bd078ae4d0024d081a52044ffdb2f7e5ae041043747577cf0310475cab1fd6a2d061ebdeab3ae28fea0b367c4c021022a87e9e2b61d00cb3b51a77610d else
                  0x0)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10001d5f97a136d0026a67b1f3348ffdb2f7e5ae03cfeec2a64891325011dba7a321218fda7c96f37ce1502f08b71a0130d01f7a179132108ff9f6ae84aef049 else
                0xfffe2a0685ed6efeba6640a01a5aff7b7d957dcc4efe71dcfd31894b011594f15f56430198416267773eff3ee8ab224e3b02b8b8cdf0d32b0385c47be1981afffe2a0685ed0f0452d029d25d0ab) else
              (if s < 13 then
                0xffdc473e368f6cffb776bc916f490024d081a5203901bd2e24cf052500e7fcee0b8419011dba7a321215010bb5afd4f50d0023b8c1c97109016643bda0a3049 else
                (if s < 14 then
                  0x10084826a823472fe9595befafa5affb65efcb5c04efe98837850bc4afeb94e80c46b42ff60cb7371ac3efd0772bc2c833b01ddeea037c72b022c5de35cc9270385c47be1981f07d6c4496aa61b0385c47be1981701df10ed1e630f033d2494e15d0ae else
                  0xff7b7d957dcc750023b8c1c971710024d081a5205d0084826a8234550049a1034a405100cd0badf0c54d0049a1034a404500d53136c38130ff57c4d3b45b2d00e7fcee0b8429011dba7a32122100e7fcee0b841d022a87e9e2b610d))) else
            (if s < 17 then
              (if s < 16 then
                0x100a83b2c4ba57301677c87af446efe70c53d55da5afffee84024514effb65efcb5c04b0021e2c84f5e4300c95fbafc9f3efe4b368212563b0360f3fa3c782b016952812957270385c47be1981afffe2a0685ed0f0452d029d25d0ad else
                0xfe96ad7ed6a978fe98837850bc70ffdb2f7e5ae0610022fa882b0d5501677c87af44510049a1034a404cffb65efcb5c04101525e6cbe86310513e77eb00f2d04eef5f2d7fd28fda7c96f37ce21011dba7a32121cfea0b367c4c010d) else
              (if s < 18 then
                0x10169528129577aff57c4d3b45b7700a66532d1926700cb35b476b26300f006361bd25f014481ff843756ff7c9555597b5301695281295732ff57c4d3b45b2e9 else
                (if s < 19 then
                  0x1009f348c8e546cffde1d37b0a249014481ff84373cff7c9555597b39008775c108ba2501bd2e24cf0518feec2a6489131504f839dd8aae0d01f689b9377209005f49731a0004a else
                  0x10169528129577eff340c11eaea72ffb776bc916f5b00d83ffa4c354effb65efcb5c042ff7b7d957dcc3efffee84024513b00fbd7b1e2b42b00e7fcee0b84270169528129571f022c5de35cc91b00e7fcee0b840f00c0f64aaac00ad))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xfe96ad7ed6a98100cbf3ee151674ff60cb7371ac71018e2302ce7760feea6b0ea0aa550024d081a520510049a1034a40450022fa882b0d410542b382a1fe3100e7fcee0b842904eef5f2d7fd2100e7fcee0b841d061ebdeab3ae10d else
                0xff57c4d3b45b7f016b287aa36a6f0026a67b1f335affa511c9f2c14afe71dcfd318942ffb65efcb5c03efe98837850bc3afda7c96f37ce2b00fbd7b1e2b4270360f3fa3c781f01ddeea037c71b02b8b8cdf0d3170219b33647b80efda7c96f37ce0ae) else
              (if s < 23 then
                0xfeba6640a01a90ff7b7d957dcc8500cbf3ee151678fe94d7855c9671004b76fcc45360ffb776bc916f5cffb65efcb5c055009f348c8e5450ffdb2f7e5ae04d0084826a8234450049a1034a40410385c47be198310513e77eb00f20ff57c4d3b45b1d0475cab1fd6a10f else
                (if s < 24 then
                  0x1014599bf5fe6930084826a82348700a83b2c4ba582ff340c11eaea7b0026a67b1f336701695281295762fed6302287e9570026a67b1f334700c11754ddb232ff57c4d3b45b22a else
                  0xfe14010dce88910023b8c1c97184fe98837850bc80ff60cb7371ac78fe94d7855c96750024d081a52060ff57c4d3b45b5d0049a1034a405101b4c97dedaa4d00cd0badf0c54501677c87af444104b35266fafe310385c47be1982d0542b382a1fe2901525e6cbe862100d53136c3811d043747577cf0111))) else
            (if s < 27 then
              (if s < 26 then
                0xff599acd2e6e96fffe2a0685ed8b01677c87af4483016b287aa36a76ffdb2f7e5ae066ff32f4520f3b62ff92a63aec4f5f028a1bbee41d52ffb776bc916f4700c11754ddb22f01695281295722b else
                0x100a66532d1929901ebfef23178950001d5f97a138cffdc473e368f89009f348c8e547cff57c4d3b45b690169528129576500c11754ddb25901822ea9bb64349) else
              (if s < 28 then
                0x0 else
                (if s < 29 then
                  0xff57c4d3b45b6cff57c4d3b45b48ff7c9555597b250024d081a5201900f1dc2f95e50d00cd0badf0c50900cd0badf0c5047 else
                  0x100a66532d1927f0026a67b1f3372ffdb2f7e5ae06f024b48654b785b011dba7a32124f01d5c917650b4b04a37ef613aa430385c47be1983f04b35266fafe3afe98837850bc2afffee840245126fe4b368212561efd0772bc2c831aff3ee8ab224e170023b8c1c9710efe71dcfd31890b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10169528129576d01695281295749014481ff843724ffdb2f7e5ae014fffe2a0685ed0cfffe2a0685ed08ffd95984e0cd047 else
                0x100cb35b476b27f01695281295772ff32f4520f3b6f0385c47be1985b01677c87af444f0385c47be1984b0385c47be1983affb65efcb5c02aff7b7d957dcc2700c95fbafc9f1eff60cb7371ac1b01984162677717004889436e910efe4d0c7b8c690ae) else
              (if s < 33 then
                0xffdb2f7e5ae081018e2302ce7779004b76fcc453750024d081a52070fda7c96f37ce61011dba7a32125d0385c47be1985500e3cbdd9c3451021c71fab8414d011dba7a321244fda7c96f37ce4101677c87af44310049a1034a402d0022fa882b0d28ffb65efcb5c020ffdb2f7e5ae0110 else
                (if s < 34 then
                  0x100f006361bd27eff92a63aec4f6f058b7be41f2e5b00e626f491714f0528016095de4b00e7fcee0b844304a37ef613aa3afe71dcfd31892affb65efcb5c0270021e2c84f5e1efeb94e80c46b1b011594f15f56170023b8c1c9710efe71dcfd31890ae else
                  0x10024d081a52084ffb776bc916f74ff57c4d3b45b71011dba7a32126100e7fcee0b845d0023b8c1c971550205b7683d9650ff7b7d957dcc4d00e7fcee0b8445011dba7a32124100cd0badf0c5310084826a82342d0049a1034a40290049a1034a401d0024d081a52010f))) else
            (if s < 37 then
              (if s < 36 then
                0xfeba6640a01a8afe9595befafa86fe70c53d55da82ffb776bc916f7b0026a67b1f3377024b48654b78670385c47be19863058b7be41f2e5efea1cb27a06f5702078d61b7a95300cb3b51a77646ffb776bc916f330026a67b1f332ed else
                0x100c11754ddb26d0169528129573cff57c4d3b45b38ffde1d37b0a224ffb776bc916f190026a67b1f331500fbf8bc15a60cffdb2f7e5ae008ff599acd2e6e049) else
              (if s < 38 then
                0x1014481ff84377efed6302287e972fea1cb27a06f5b01bcef06c0664efda7c96f37ce4b0528016095de430385c47be1983f01d5c917650b3affa511c9f2c12affb65efcb5c01efe98837850bc1afe71dcfd318916ff7e6b4ed38e0ad else
                (if s < 39 then
                  0x1014599bf5fe6910084826a8234850022fa882b0d80feea6b0ea0aa78ffb65efcb5c0750385c47be198610023b8c1c9715d02e68fef534450ff7b7d957dcc45021c71fab8414101b4c97dedaa30ffdb2f7e5ae02d0049a1034a402100cd0badf0c51cffa33bd078ae10f else
                  0xff7c9555597b7f028a1bbee41d6f02078d61b7a95b00e7fcee0b844f01bcef06c0664b00e626f491714301677c87af443f011dba7a32123b00d83ffa4c3526fffee84024511effb65efcb5c01aff7b7d957dcc170120c93dbac60ed)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10024d081a520910049a1034a408501677c87af44810024d081a52079009f348c8e54750049a1034a407100e3cbdd9c34610205b7683d965d02e68fef53445507d6c4496aa65102e68fef53444d0205b7683d964500e3cbdd9c34410049a1034a4031009f348c8e542d0024d081a5202901677c87af44210049a1034a401d0024d081a520113 else
                0x10120c93dbac692ff7b7d957dcc8affb65efcb5c086fffee84024518300d83ffa4c357b011dba7a32126701677c87af446300e626f491715f01bcef06c0665700e7fcee0b845302078d61b7a947028a1bbee41d32ff7c9555597b22d) else
              (if s < 43 then
                0xffa33bd078ae9100cd0badf0c5850049a1034a4080ffdb2f7e5ae07501b4c97dedaa71021c71fab84160ff7b7d957dcc5d02e68fef5344510023b8c1c971450385c47be19840ffb65efcb5c02cfeea6b0ea0aa290022fa882b0d210084826a82341d014599bf5fe610f else
                (if s < 44 then
                  0xff7e6b4ed38e96fe71dcfd31898afe98837850bc86ffb65efcb5c082ffa511c9f2c17701d5c917650b670385c47be198630528016095de5efda7c96f37ce5701bcef06c06652fea1cb27a06f46fed6302287e92f014481ff843722d else
                  0xff599acd2e6e9cffdb2f7e5ae09900fbf8bc15a6950026a67b1f338cffb776bc916f88ffde1d37b0a27cff57c4d3b45b690169528129576500c11754ddb2349))) else
            (if s < 47 then
              (if s < 46 then
                0x10026a67b1f3372ffb776bc916f6f00cb3b51a7765b02078d61b7a94efea1cb27a06f4b058b7be41f2e430385c47be1983f024b48654b783b0026a67b1f332affb776bc916f26fe70c53d55da1efe9595befafa1afeba6640a01a16d else
                0x10024d081a520910049a1034a40850049a1034a40790084826a82347500cd0badf0c571011dba7a32126100e7fcee0b845cff7b7d957dcc550205b7683d96510023b8c1c9714d00e7fcee0b8445011dba7a321240ff57c4d3b45b30ffb776bc916f2d0024d081a5201cf) else
              (if s < 48 then
                0xfe71dcfd3189970023b8c1c97193011594f15f568afeb94e80c46b870021e2c84f5e82ffb65efcb5c07afe71dcfd31897704a37ef613aa6700e7fcee0b845f0528016095de5700e626f4917153058b7be41f2e46ff92a63aec4f3300f006361bd222e else
                (if s < 49 then
                  0xffdb2f7e5ae090ffb65efcb5c0810022fa882b0d790049a1034a407501677c87af4470fda7c96f37ce61011dba7a32125d021c71fab8415500e3cbdd9c34510385c47be1984d011dba7a321244fda7c96f37ce410024d081a52031004b76fcc4532d018e2302ce7728ffdb2f7e5ae0210 else
                  0xfe4d0c7b8c6997004889436e91930198416267778aff60cb7371ac8700c95fbafc9f82ff7b7d957dcc7affb65efcb5c0770385c47be198670385c47be1985701677c87af44530385c47be19846ff32f4520f3b330169528129572f00cb35b476b222e)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffd95984e0cd9cfffe2a0685ed98fffe2a0685ed94ffdb2f7e5ae08d014481ff84377d01695281295759016952812957347 else
                0xfe71dcfd3189970023b8c1c97192ff3ee8ab224e8afd0772bc2c8386fe4b3682125682fffee84024517afe98837850bc7704b35266fafe670385c47be1986304a37ef613aa5f01d5c917650b57011dba7a321253024b48654b7846ffdb2f7e5ae0330026a67b1f332f00a66532d192230) else
              (if s < 53 then
                0x100cd0badf0c59d00cd0badf0c59900f1dc2f95e5950024d081a52088ff7c9555597b7cff57c4d3b45b58ff57c4d3b45b347 else
                (if s < 54 then
                  0x0 else
                  0x101822ea9bb646d00c11754ddb2490169528129573cff57c4d3b45b39009f348c8e5424ffdc473e368f190001d5f97a131501ebfef231780d00a66532d192089))) else
            (if s < 57 then
              (if s < 56 then
                0x10169528129577f00c11754ddb272ffb776bc916f5b028a1bbee41d4eff92a63aec4f42ff32f4520f3b3effdb2f7e5ae03b016b287aa36a2b01677c87af441efffe2a0685ed16ff599acd2e6e0ab else
                0x1043747577cf09100d53136c3818501525e6cbe86810542b382a1fe790385c47be1987504b35266fafe7101677c87af446100cd0badf0c55d01b4c97dedaa550049a1034a4050ff57c4d3b45b450024d081a52040fe94d7855c962cff60cb7371ac28fe98837850bc210023b8c1c9711cfe14010dce88111) else
              (if s < 58 then
                0xff57c4d3b45b7f00c11754ddb26f0026a67b1f335afed6302287e94b0169528129573f0026a67b1f333aff340c11eaea2700a83b2c4ba51f0084826a82341b014599bf5fe60ea else
                (if s < 59 then
                  0x10475cab1fd6a90ff57c4d3b45b850513e77eb00f810385c47be198710049a1034a40610084826a82345cffdb2f7e5ae055009f348c8e5450ffb65efcb5c04cffb776bc916f45004b76fcc45340fe94d7855c963100cbf3ee151628ff7b7d957dcc1cfeba6640a01a10f else
                  0xfda7c96f37ce970219b33647b89302b8b8cdf0d38b01ddeea037c7870360f3fa3c788300fbd7b1e2b47afda7c96f37ce76fe98837850bc66ffb65efcb5c062fe71dcfd31895effa511c9f2c1570026a67b1f3347016b287aa36a32ff57c4d3b45b22e))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1061ebdeab3ae9100e7fcee0b848504eef5f2d7fd8100e7fcee0b84790542b382a1fe710022fa882b0d610049a1034a405d0024d081a52050feea6b0ea0aa4d018e2302ce7740ff60cb7371ac3100cbf3ee15162cfe96ad7ed6a920d else
                0x100c0f64aaac09700e7fcee0b8493022c5de35cc9870169528129578300e7fcee0b847b00fbd7b1e2b476fffee840245166ff7b7d957dcc62ffb65efcb5c05f00d83ffa4c3552ffb776bc916f46ff340c11eaea2f01695281295722d) else
              (if s < 63 then
                0x1005f49731a009d01f689b937729904f839dd8aae94feec2a6489138d01bd2e24cf0589008775c108ba7cff7c9555597b69014481ff843764ffde1d37b0a259009f348c8e5434a else
                (if s < 64 then
                  0xff57c4d3b45b730169528129576eff7c9555597b4f014481ff84374b00f006361bd24300cb35b476b23f00a66532d1923aff57c4d3b45b2b016952812957269 else
                  0xfea0b367c4c091011dba7a321284fda7c96f37ce8104eef5f2d7fd790513e77eb00f7501525e6cbe8670ffb65efcb5c0610049a1034a405501677c87af44510022fa882b0d4cffdb2f7e5ae040fe98837850bc30fe96ad7ed6a928d))) else
            (if s < 67 then
              (if s < 66 then
                0x10452d029d25d96fffe2a0685ed930385c47be198870169528129577b0360f3fa3c7876fe4b368212566700c95fbafc9f630021e2c84f5e5effb65efcb5c056fffee840245152fe70c53d55da4701677c87af443300a83b2c4ba52ed else
                0x1022a87e9e2b69100e7fcee0b8485011dba7a32128100e7fcee0b8478ff57c4d3b45b7500d53136c381710049a1034a405d00cd0badf0c5550049a1034a40510084826a82344d0024d081a520450023b8c1c97130ff7b7d957dcc2cd) else
              (if s < 68 then
                0x1033d2494e15d9701df10ed1e63930385c47be1988b07d6c4496aa6870385c47be19883022c5de35cc97b01ddeea037c776fd0772bc2c8366ff60cb7371ac62feb94e80c46b5efe98837850bc56ffb65efcb5c052fe9595befafa470084826a82342ee else
                (if s < 69 then
                  0x1016643bda0a39d0023b8c1c97199010bb5afd4f595011dba7a32128d00e7fcee0b848901bd2e24cf057d0024d081a52068ffb776bc916f58ffdc473e368f349 else
                  0x10452d029d25d96fffe2a0685ed930385c47be1988702b8b8cdf0d376ff3ee8ab224e6701984162677763011594f15f565efe71dcfd318956ff7b7d957dcc52feba6640a01a46fffe2a0685ed32b)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff9f6ae84aef9d01f7a17913219902f08b71a01394fda7c96f37ce8d011dba7a321288feec2a6489137cffdb2f7e5ae0650026a67b1f33590001d5f97a13349 else
                0x0) else
              (if s < 73 then
                0x100cb3b51a77691022a87e9e2b684fea0b367c4c081061ebdeab3ae790475cab1fd6a75043747577cf070ffdb2f7e5ae0610024d081a5205cffa33bd078ae550024d081a52051014599bf5fe64cfe14010dce8830feba6640a01a2cd else
                (if s < 74 then
                  0x1011dba7a32129700e7fcee0b8492fffe2a0685ed8b01df10ed1e6386fffe2a0685ed8300e7fcee0b847b0219b33647b8770023b8c1c97167004889436e91630023b8c1c9715f0120c93dbac653014599bf5fe62ec else
                  0x104044a6985569d0021e2c84f5e99012bc27eaa409502f08b71a0138d010bb5afd4f58904f839dd8aae7d00f1dc2f95e568fffe2a0685ed6500fbf8bc15a65901ebfef2317834a))) else
            (if s < 78 then
              (if s < 76 then
                0xfda7c96f37ce97011dba7a3212930452d029d25d8b033d2494e15d870452d029d25d8300c0f64aaac07afda7c96f37ce76fe71dcfd318966fe4d0c7b8c6962fe71dcfd31895eff7e6b4ed38e56ff599acd2e6e32c else
                (if s < 77 then
                  0x102c4ad2703e69d0021e2c84f5e9501f7a17913218d0023b8c1c9718901f689b937727d00cd0badf0c568fffe2a0685ed64ffdb2f7e5ae05900a66532d192349 else
                  0x0)) else
              (if s < 79 then
                0x1033123bd3f9a9d02c4ad2703e69904044a69855694ff9f6ae84aef8d016643bda0a389005f49731a007d00cd0badf0c568ffd95984e0cd64ff599acd2e6e589 else
                (if s < 80 then
                  0x0 else
                  0x0)))))))

theorem star3_valid : star3.valid = true := by decide +kernel

def star4 : Block where
  ops := [
    ⟨875785183941,[(false,3,1),(false,1,0),(true,1,2)],18,true,true,false,(1,1)⟩,
    ⟨363870381693,[(false,1,3),(true,1,2),(false,0,1)],19,true,false,false,(1,1)⟩,
    ⟨118554019478,[(false,3,1),(false,1,2),(true,1,0)],22,false,false,true,(1,1)⟩,
    ⟨-2203882433467,[(false,1,2),(true,1,3),(false,0,1)],23,false,false,false,(1,1)⟩,
    ⟨19386461781,[(true,0,1),(false,1,3),(true,1,2)],38,true,false,false,(1,1)⟩,
    ⟨1313041774968,[(false,1,0),(true,1,2),(true,3,1)],39,true,true,false,(1,1)⟩,
    ⟨-92575114737,[(true,0,1),(false,1,2),(true,1,3)],42,false,false,false,(1,1)⟩,
    ⟨884484640105,[(false,1,2),(true,1,0),(true,3,1)],43,false,false,true,(1,1)⟩,
    ⟨-144589575460,[(false,2,1),(false,1,3),(true,1,0)],66,true,false,true,(1,1)⟩,
    ⟨271962433793,[(false,1,0),(true,1,3),(true,2,1)],87,true,true,true,(1,1)⟩,
    ⟨6795509544696,[(false,1,2),(true,1,0),(false,1,0)],25,false,false,true,(1,1)⟩,
    ⟨1963673739325,[(false,1,0),(true,1,2),(false,1,2)],25,true,true,false,(1,1)⟩,
    ⟨-4037301703799,[(false,2,1)],2,false,true,true,(2,1)⟩,
    ⟨-8791725984236,[(false,1,0)],2,true,true,true,(1,1)⟩,
    ⟨-2201128190897,[(true,1,0)],3,true,true,true,(1,1)⟩,
    ⟨-4971792910660,[(true,2,0)],5,true,true,true,(2,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xe8aa04b9433a001 else
                0xf00208976c2806f8a7fc21d712022) else
              (if s < 3 then
                0x10031934e6c7f6cfe5396bc3ac24901ffa6c806e13cffde55ca2adc38fe66a84d51cb2502d46f2a2c0318fd3ea266eb0614f6fd47b3c0140d0227292a210808f7ec1d7d0dfc04a else
                (if s < 4 then
                  0xf8a7fc21d71212f00208976c28022 else
                  0xffde55ca2adc6cffde55ca2adc390649ce4d7d8e24fef1ca6f54a014fbff0512789e0cec010da9e4c6090227292a2108047))) else
            (if s < 7 then
              (if s < 6 then
                0x100cdef648d697eff854e1fb43a6f00cbe8dd62c55b0199d841f02e4efe5396bc3ac24b00e7833c295b43014d51c2400e3f001b9a5ec6963af6f4d4196d782b005c1d0904002706da791d6f3d1eff09e41f188a1afeb485dab8e616f33c4647aede0ef6f4d4196d780af else
                0x1001da80393dd6d001da80393dd3903868e281e83250ade9206477114fbff0512789e0cfbff0512789e08f6fd47b3c014047) else
              (if s < 8 then
                0x1003f52396901730199d841f02e5b0199d841f02e4b003f523969013f0199d841f02e3b02faeb76d9b52af8a7fc21d7122702faeb76d9b51af33c4647aede0a9 else
                (if s < 9 then
                  0x10333b083e05c9100cbe8dd62c5850199d841f02e810115cb135ac079000a8ffc8efa750129b65e33627100cdef648d6960ffeef59dc86454ffeef59dc86450fe428c5a03264d003f52396901450131b76379784100b92e4b7ece3105fb7f56aa382cfeff9881854a28f9efbf90472d210208864cc93e1ced6b58115f0c112 else
                  0xf00208976c2812f8a7fc21d712062)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x102545f256d5e6d0054b85d667d4901ffa6c806e13cf9dea96796f724f29725882f2a18f6f4d4196d78150ade920647710cfef1ca6f54a008fd3ea266eb06049 else
                0xfddd3428ff2173005aec982f975afe3e30983d464f001b9a5ec6964b001da80393dd42ffbcab9455b83efff9f028f1723b042d124d8b3d2aec010da9e4c61f022d39012f961afbff0512789e16feb485dab8e60ac) else
              (if s < 13 then
                0x1003f523969016d003f523969013902951cf0c30224f8a7fc21d71218f29725882f2a1502d46f2a2c03046 else
                (if s < 14 then
                  0x100cdef648d697f001da80393dd7301866fc0dff56f01b36c198c205b0199d841f02e4f013c3b998fd84b00e7833c295b43016af9c5d3eb3f01031d9aeff13afeec3c1b84ad2b021dec70c6ba2702fb2865bcff1eeb8cade957ba1b022d39012f961702faeb76d9b50eff09e41f188a0b0 else
                  0x100cbe8dd62c59100cbe8dd62c5810043d5bf575678fe0361e4c29a7500d06c63511a71003f523969015cffe2d950193154fe2109e8567750ffe2d95019314d007ea472d2024501cdb7994e9230fe0361e4c29a2d00048385ee5528f1cb3caacc6520f8a7fc21d7121d0208864cc93e110))) else
            (if s < 17 then
              (if s < 16 then
                0xffde55ca2adc73014d51c2400e5b014d51c2400e4affde55ca2adc3f014d51c2400e3affa41f751b732afbff0512789e1f02fb2865bcff1aec010da9e4c61706da791d6f3d0aa else
                0x10199d841f02e9100cbe8dd62c58500d1f554036a7900060c76a0a575018c7c37809a7102cd962c944a60ffea7217da0f5501ea18dfe0f051003f2a75408c4d03315e2b805940fddb69848be830fec0a22868192d0836927757c128f6f4d4196d7820f1cb3caacc651cf9efbf90472d110) else
              (if s < 18 then
                0x100cdef648d699700cdef648d6986fecccdc361ae7701100d2da45466ffde55ca2adc63001da80393dd5f0131b763797856fe3e30983d46530171099ce27946f6a6da80ab572ef00208976c2822b else
                (if s < 19 then
                  0x100928fbdaaa46d0054b85d667d4901ffa6c806e13cfe3e30983d4638ecca874d2c9e2502951cf0c30218f9dea96796f71503868e281e830d0649ce4d7d8e08fe66a84d51cb04a else
                  0xfe3e30983d467300cbe8dd62c55b00cbe8dd62c54afe3e30983d463f00cbe8dd62c53af21ff50832e22b021dec70c6ba1af8a7fc21d7120f005c1d0904000a9))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10115cb135ac0910043d5bf57568500d1f554036a80fc4213d0acee78ffe2d95019317500b4cea41c9b70ffea7217da0f6100048385ee555cfe0361e4c29a54fff37923b6b95100048385ee554cfe2109e8567744ffea7217da0f40f23b0205ff2130fc03889866f32cfc080c1e5548290836927757c12100048385ee551cfeff9881854a113 else
                0xfecccdc361ae7f01866fc0dff56f0120a13ac9425b0199d841f02e4efea84f19a13f4b00e7833c295b43014d51c2400e3f007052bc2d133af6f4d4196d782af21ff50832e226ffa41f751b731efeec3c1b84ad1b042d124d8b3d1702faeb76d9b50ef6f4d4196d780af) else
              (if s < 23 then
                0x1000a8ffc8efa90fe0361e4c29a8500060c76a0a580ffe2d95019317900060c76a0a571003f2a75408c6100048385ee555cfe428c5a032650ffe2d950193145003f2a75408c410217ab1909a530ec010da9e4c62cfc03889866f328fec0a228681920fe0361e4c29a1d05fb7f56aa38110 else
                (if s < 24 then
                  0x1003f5239690192fddd3428ff218b001da80393dd86ffde55ca2adc82fe3e30983d467b0054b85d667d66fc52751b0f07570054b85d667d46ee00e6f6406d32f6a6da80ab5722a else
                  0x10129b65e33629100d06c63511a85018c7c37809a8100b4cea41c9b7900060c76a0a5750318f86f01347100b8617c677860fe0361e4c29a5cffea7217da0f54ffd967b5a27351003f2a75408c4cffe2d950193145011c297b538740f9690023fa08310217ab1909a52cf23b0205ff2128fddb69848be82101cdb7994e921d00b92e4b7ece113))) else
            (if s < 27 then
              (if s < 26 then
                0xff854e1fb43a9701866fc0dff58701866fc0dff57700cdef648d6966fdfede5ed4456300cdef648d695700cdef648d6946f8a7fc21d71232ee00e6f6406d2e9 else
                0x10031934e6c7f9cffde55ca2adc99001da80393dd9502545f256d5e8d003f523969018900928fbdaaa47cfdfede5ed44568fdfede5ed44558e4a7c176ebc4349) else
              (if s < 28 then
                0xe8aa04b9433a361 else
                (if s < 29 then
                  0xfdfede5ed4456cfdfede5ed44548f00208976c283cf8a7fc21d71238fe3e30983d4625003f5239690119001da80393dd0cffde55ca2adc08ffde55ca2adc049 else
                  0x101100d2da4547f0054b85d667d7300cdef648d696efeec3c1b84ad5b034fa3d440324efd015dd24f4c4af3f875abfbfb4302fb2865bcff3ef7f83d2b2b183b007052bc2d132b00cbe8dd62c527014d51c2400e1f01031d9aeff11afff9f028f172170199d841f02e0f001b9a5ec6960b0)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xf8a7fc21d71248f00208976c283901ffa6c806e12501ffa6c806e11501ffa6c806e1045 else
                0xffde55ca2adc7efdfede5ed4456f06fc235344615afd81539e1a944afbff0512789e42ec010da9e4c63f02fb2865bcff3b014d51c2400e2afe3e30983d4626ffde55ca2adc1f016af9c5d3eb1affbcab9455b817003f523969010f014d51c2400e0ae) else
              (if s < 33 then
                0x100cdef648d699102cd962c944a80ffea7217da0f79003f2a75408c7500b8617c677870f6f4d4196d786102951cf0c3025d06344065579d5502129094f57550fedc3c872eaf4cf29725882f2a44f6f4d4196d7841011c297b538731003f2a75408c2cffea7217da0f2903315e2b8059210131b7637978111 else
                (if s < 34 then
                  0x1001da80393dd7f009f6423ee475b08151005ab124afbff0512789e42fbff0512789e3ef3f875abfbfb3b00e7833c295b2b00e7833c295b1b001da80393dd1700e7833c295b0aa else
                  0x1003f523969018500048385ee557900048385ee5574fe0361e4c29a7102951cf0c30260f8a7fc21d7125d00048385ee555502d8f2b01a5850fe0361e4c29a4cf29725882f2a40ffe2d950193130ffe2d95019312cfe2109e8567729007ea472d2021d003f5239690110f))) else
            (if s < 37 then
              (if s < 36 then
                0x100cbe8dd62c5970199d841f02e93005aec982f978b01b36c198c2087014d51c2400e8300cbe8dd62c57b0120a13ac94276feec3c1b84ad6706fc2353446163009f6423ee475ef8fd5a6636b657034fa3d4403252ea8944d79a1a4700cdef648d69330054b85d667d2f0171099ce279230 else
                0xfdfede5ed4456cf00208976c2848f8a7fc21d7123cfdfede5ed445390054b85d667d250054b85d667d14fe5396bc3ac2047) else
              (if s < 38 then
                0x10131b76379787efc52751b0f077300cdef648d696ef8fd5a6636b65af18fdd03e9a04ef6f4d4196d784b08151005ab1242fd81539e1a943efd015dd24f4c3afea84f19a13f2b00cbe8dd62c527014d51c2400e1f013c3b998fd81b001b9a5ec696170199d841f02e0efe5396bc3ac20b0 else
                (if s < 39 then
                  0xffeef59dc86490ffe2d950193184ffea7217da0f80fe0361e4c29a78ffea7217da0f7106344065579d6100048385ee555cec010da9e4c65502161ec7e96c50fbff0512789e4cfe0361e4c29a44fedc3c872eaf41003f2a75408c3100048385ee5529003f2a75408c20ffe2d95019311cfe428c5a0326111 else
                  0xfe3e30983d467f034fa3d440325af8a7fc21d7124ef18fdd03e9a04b034fa3d440323b0199d841f02e2b0199d841f02e1afe3e30983d46170199d841f02e0a9)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffeef59dc86490fe2109e856778501ea18dfe0f080fff37923b6b978fe428c5a032674ffd967b5a2737102129094f5756102d8f2b01a585d02161ec7e96c54ee1b6aace6385102161ec7e96c4d02d8f2b01a584502129094f57540ffd967b5a27330fe428c5a03262cfff37923b6b92901ea18dfe0f020fe2109e856771cffeef59dc864113 else
                0x10199d841f02e96fe3e30983d468b0199d841f02e870199d841f02e77034fa3d4403266f18fdd03e9a056f8a7fc21d71253034fa3d4403246fe3e30983d46229) else
              (if s < 43 then
                0xfe428c5a032690ffe2d950193185003f2a75408c8100048385ee5579003f2a75408c70fedc3c872eaf60fe0361e4c29a5cfbff0512789e5502161ec7e96c50ec010da9e4c64d00048385ee554506344065579d40ffea7217da0f30fe0361e4c29a28ffea7217da0f20ffe2d95019311cffeef59dc864111 else
                (if s < 44 then
                  0xfe5396bc3ac2970199d841f02e93001b9a5ec6968b013c3b998fd887014d51c2400e8300cbe8dd62c57afea84f19a13f76fd015dd24f4c66fd81539e1a946308151005ab125ef6f4d4196d7856f18fdd03e9a052f8fd5a6636b64700cdef648d6932fc52751b0f072f0131b7637978230 else
                  0xfe5396bc3ac29d0054b85d667d8d0054b85d667d7cfdfede5ed44568f8a7fc21d71264f00208976c2858fdfede5ed445347))) else
            (if s < 47 then
              (if s < 46 then
                0x10171099ce2797f0054b85d667d7300cdef648d696eea8944d79a1a5b034fa3d440324ef8fd5a6636b64b009f6423ee474306fc235344613efeec3c1b84ad3b0120a13ac9422b00cbe8dd62c527014d51c2400e1f01b36c198c201b005aec982f97170199d841f02e0f00cbe8dd62c50b0 else
                0x1003f5239690191007ea472d20284fe2109e8567778ffe2d950193174ffe2d950193170f29725882f2a60fe0361e4c29a5502d8f2b01a585100048385ee554cf8a7fc21d7124502951cf0c30240fe0361e4c29a3100048385ee552d00048385ee5529003f523969011cf) else
              (if s < 48 then
                0x100e7833c295b97001da80393dd8b00e7833c295b8700e7833c295b76f3f875abfbfb66fbff0512789e62fbff0512789e5f08151005ab1257009f6423ee4747001da80393dd22a else
                (if s < 49 then
                  0x10131b76379789103315e2b805980ffea7217da0f79003f2a75408c75011c297b538770f6f4d4196d7860f29725882f2a5cfedc3c872eaf5502129094f5755106344065579d4d02951cf0c30244f6f4d4196d784100b8617c677831003f2a75408c2cffea7217da0f2902cd962c944a2100cdef648d69111 else
                  0x1014d51c2400e97003f5239690192ffbcab9455b88b016af9c5d3eb86ffde55ca2adc82fe3e30983d467b014d51c2400e7702fb2865bcff66ec010da9e4c662fbff0512789e5efd81539e1a945706fc2353446146fdfede5ed44532ffde55ca2adc22e)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x101ffa6c806e19d01ffa6c806e18d01ffa6c806e17cf00208976c2868f8a7fc21d712585 else
                0x1001b9a5ec696970199d841f02e92fff9f028f1728b01031d9aeff187014d51c2400e8300cbe8dd62c57b007052bc2d1376f7f83d2b2b186702fb2865bcff62f3f875abfbfb5efd015dd24f4c57034fa3d4403252feec3c1b84ad4700cdef648d69330054b85d667d2f01100d2da454230) else
              (if s < 53 then
                0xffde55ca2adc9cffde55ca2adc99001da80393dd95003f5239690188fe3e30983d467cf8a7fc21d71268f00208976c2864fdfede5ed44558fdfede5ed445349 else
                (if s < 54 then
                  0xe8aa04b9433a6a1 else
                  0xe4a7c176ebc46cfdfede5ed44548fdfede5ed4453900928fbdaaa425003f523969011902545f256d5e15001da80393dd0cffde55ca2adc090031934e6c7f049))) else
            (if s < 57 then
              (if s < 56 then
                0xee00e6f6406d72f8a7fc21d7126f00cdef648d695b00cdef648d694afdfede5ed4453f00cdef648d693b01866fc0dff52b01866fc0dff51aff854e1fb43a0a9 else
                0x100b92e4b7ece9101cdb7994e9284fddb69848be880f23b0205ff21790217ab1909a574f9690023fa0871011c297b538760ffe2d95019315d003f2a75408c54ffd967b5a27350ffea7217da0f4cfe0361e4c29a4500b8617c6778410318f86f01343100060c76a0a52d00b4cea41c9b29018c7c37809a2100d06c63511a1d0129b65e3362113) else
              (if s < 58 then
                0xf6a6da80ab577eee00e6f6406d6f0054b85d667d5afc52751b0f074b0054b85d667d3afe3e30983d4626ffde55ca2adc1f001da80393dd1afddd3428ff2117003f523969010ea else
                (if s < 59 then
                  0x105fb7f56aa3890fe0361e4c29a84fec0a228681980fc03889866f378ec010da9e4c6750217ab1909a571003f2a75408c60ffe2d95019315cfe428c5a03265100048385ee5545003f2a75408c4100060c76a0a530ffe2d95019312900060c76a0a520fe0361e4c29a1d000a8ffc8efa110 else
                  0xf6f4d4196d789702faeb76d9b593042d124d8b3d8afeec3c1b84ad86ffa41f751b7382f21ff50832e27af6f4d4196d7877007052bc2d1367014d51c2400e6300e7833c295b5efea84f19a13f570199d841f02e530120a13ac9424701866fc0dff532fecccdc361ae22f))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xfeff9881854a9100048385ee55850836927757c180fc080c1e554878fc03889866f374f23b0205ff2170ffea7217da0f60fe2109e856775d00048385ee5554fff37923b6b950fe0361e4c29a4d00048385ee5544ffea7217da0f4100b4cea41c9b30ffe2d95019312cfc4213d0acee2900d1f554036a210043d5bf57561d0115cb135ac0113 else
                0x1005c1d09040096f8a7fc21d71293021dec70c6ba86f21ff50832e27700cbe8dd62c566fe3e30983d466300cbe8dd62c55700cbe8dd62c546fe3e30983d462e9) else
              (if s < 63 then
                0xfe66a84d51cb9d0649ce4d7d8e9903868e281e8394f9dea96796f78d02951cf0c30288ecca874d2c9e7cfe3e30983d466901ffa6c806e1650054b85d667d5900928fbdaaa434a else
                (if s < 64 then
                  0xf00208976c287ef6a6da80ab57730171099ce2795afe3e30983d464f0131b76379784b001da80393dd42ffde55ca2adc3f01100d2da4543afecccdc361ae2b00cdef648d691b00cdef648d690ab else
                  0xf9efbf90472d90f1cb3caacc6584f6f4d4196d78810836927757c178fec0a228681974fddb69848be87103315e2b805961003f2a75408c5501ea18dfe0f050ffea7217da0f4d02cd962c944a41018c7c37809a3100060c76a0a52d00d1f554036a2900cbe8dd62c51d0199d841f02e110))) else
            (if s < 67 then
              (if s < 66 then
                0x106da791d6f3d96ec010da9e4c68b02fb2865bcff86fbff0512789e82ffa41f751b7377014d51c2400e66ffde55ca2adc63014d51c2400e57014d51c2400e46ffde55ca2adc2ea else
                0x10208864cc93e90f8a7fc21d71284f1cb3caacc658100048385ee5578fe0361e4c29a7501cdb7994e9271007ea472d2025cffe2d950193154fe2109e8567750ffe2d95019314d003f523969014500d06c63511a30fe0361e4c29a2d0043d5bf57562900cbe8dd62c52100cbe8dd62c5110) else
              (if s < 68 then
                0xff09e41f188a9702faeb76d9b593022d39012f968aeb8cade957ba8702fb2865bcff83021dec70c6ba7afeec3c1b84ad7701031d9aeff167016af9c5d3eb6300e7833c295b5f013c3b998fd8570199d841f02e5301b36c198c204701866fc0dff533001da80393dd2f00cdef648d69230 else
                (if s < 69 then
                  0x102d46f2a2c039cf29725882f2a8cf8a7fc21d7128902951cf0c3027d003f5239690169003f52396901346 else
                  0xfeb485dab8e696fbff0512789e8b022d39012f9686ec010da9e4c683042d124d8b3d76fff9f028f17266ffbcab9455b863001da80393dd5f001b9a5ec69656fe3e30983d4653005aec982f9746fddd3428ff212ec)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xfd3ea266eb069cfef1ca6f54a0990ade9206477194f6f4d4196d788cf29725882f2a88f9dea96796f77d01ffa6c806e1650054b85d667d5902545f256d5e349 else
                0xf8a7fc21d7129af00208976c288e2) else
              (if s < 73 then
                0xed6b58115f0c910208864cc93e84f9efbf90472d80feff9881854a7905fb7f56aa387500b92e4b7ece710131b763797861003f523969015cfe428c5a032654ffeef59dc86450ffeef59dc8644d00cdef648d69410129b65e336231000a8ffc8efa2d0115cb135ac0290199d841f02e2100cbe8dd62c51d0333b083e05c112 else
                (if s < 74 then
                  0xf33c4647aede9702faeb76d9b586f8a7fc21d7127b02faeb76d9b5770199d841f02e67003f52396901630199d841f02e570199d841f02e47003f523969012e9 else
                  0xf6fd47b3c0149cfbff0512789e98fbff0512789e950ade920647718d03868e281e837d001da80393dd69001da80393dd347))) else
            (if s < 78 then
              (if s < 76 then
                0xf6f4d4196d7896f33c4647aede92feb485dab8e68aff09e41f188a8706da791d6f3d83005c1d0904007af6f4d4196d7877001b9a5ec69667014d51c2400e6300e7833c295b5efe5396bc3ac2570199d841f02e5300cbe8dd62c546ff854e1fb43a3300cdef648d6922f else
                (if s < 77 then
                  0x10227292a21089cec010da9e4c698fbff0512789e94fef1ca6f54a08d0649ce4d7d8e7cffde55ca2adc68ffde55ca2adc347 else
                  0xf00208976c289ef8a7fc21d7128e2)) else
              (if s < 79 then
                0xf7ec1d7d0dfc9d0227292a210898f6fd47b3c01494fd3ea266eb068d02d46f2a2c0388fe66a84d51cb7cffde55ca2adc6901ffa6c806e164fe5396bc3ac2590031934e6c7f34a else
                (if s < 80 then
                  0xf8a7fc21d7129ef00208976c289a2 else
                  0xe8aa04b9433aa01)))))))

theorem star4_valid : star4.valid = true := by decide +kernel

end Nematic.Tile.Catalog
