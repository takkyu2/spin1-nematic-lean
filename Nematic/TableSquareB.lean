module

public import Nematic.ShortRow

/-!
# Four-site actions for square
-/

@[expose] public section
noncomputable section
namespace Nematic.Tile.Catalog

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def square7 : Block where
  ops := [
    ⟨-1405404703,[(false,2,3),(false,0,1),(true,0,2)],28,false,false,false,(0,0)⟩,
    ⟨-9491743411,[(false,0,1),(true,0,2),(true,2,3)],49,false,false,false,(0,0)⟩,
    ⟨-49714983879,[(false,1,0),(false,2,0),(true,2,3)],72,true,true,true,(0,1)⟩,
    ⟨-86753173670,[(true,1,0),(false,2,3),(true,2,0)],80,true,false,true,(0,1)⟩,
    ⟨-17189273263,[(true,0,1),(false,2,3)],106,true,false,false,(0,0)⟩,
    ⟨14560994043,[(false,0,1),(false,0,2)],126,true,false,false,(0,0)⟩,
    ⟨119517153540,[(false,2,1)],4,true,true,false,(0,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x1003e6f5c57fe001 else
                0x1000363e722fb13000363e722fb070037a78e1208023) else
              (if s < 3 then
                0xffffac3b39e16cffffac3b39e13cffef3102c25524ffebcd1b9f5a14ffe6dc1efed80cffe3cbfca1fc09000740a6535e047 else
                (if s < 4 then
                  0x1003b0b75350313000363e722fb022 else
                  0xffebcd1b9f5a25000363e722fb190026d890d45d14fff7fee102a20cfff7fee102a208ffe3cbfca1fc046))) else
            (if s < 7 then
              (if s < 6 then
                0xffffac3b39e16effebcd1b9f5a42ffeb7956d93b3effebcd1b9f5a3b000363e722fb27000363e722fb1f0037a78e120816ffffac3b39e10e8 else
                0xfff2370109866cfff237010986490018bbcd17c424ffeb7956d93b14fff7fee102a20cfff7fee102a208ffe6dc1efed8047) else
              (if s < 8 then
                0xfff23701098672fff2370109864efff5472366622b0037a78e120826ffffac3b39e11b000363e722fb16ffffac3b39e10a7 else
                (if s < 9 then
                  0xffde041ca8e078ffebcd1b9f5a74ffeb7956d93b70fff23701098654ffffac3b39e140fff54723666231003b0b75350328ffffac3b39e120ffff587673c2109 else
                  0x1003b0b75350307000363e722fb022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xffffac3b39e16cffffac3b39e13d000363e722fb18ffeb7956d93b0d0026d890d45d08ffebcd1b9f5a046 else
                0xffebcd1b9f5a5affebcd1b9f5a4afff7fee102a242fff7fee102a23effe3cbfca1fc3b000363e722fb2b000363e722fb0f0037a78e12080a8) else
              (if s < 13 then
                0xfffdca3f7d4d6cfffdca3f7d4d48fffdca3f7d4d250037a78e120819000363e722fb15000363e722fb086 else
                (if s < 14 then
                  0xfffdca3f7d4d72ffffac3b39e16effebcd1b9f5a5afffdca3f7d4d4effebcd1b9f5a4affe3cbfca1fc42ffe37837dbdd3effcf991841563afffdca3f7d4d2b003e6f5c57fe1affffac3b39e10eb else
                  0xfffdca3f7d4d78fffdca3f7d4d54fffdca3f7d4d31000363e722fb2d000363e722fb210037a78e12081c6))) else
            (if s < 17 then
              (if s < 16 then
                0xfff46cc18c396effeb7956d93b5affdfe61865744afff7fee102a242fff7fee102a23effe37837dbdd3b0037a78e12082afff7d0a8af3427000363e722fb0a9 else
                0xffebcd1b9f5a78ffe039dd2b9374ffeb7956d93b70ffffac3b39e160fff418fcc61a50ffff587673c241002f7836c13c2d000363e722fb1cffffac3b39e1109) else
              (if s < 18 then
                0xfff46cc18c397affffac3b39e166fff418fcc61a56ffffac3b39e146fff7d0a8af3433003b0b7535032e6 else
                (if s < 19 then
                  0xfff1e33c43676cfffdca3f7d4d48fff418fcc61a3cfffb947efa9a24fffdca3f7d4d190018bbcd17c40cffebcd1b9f5a08ffef3102c255048 else
                  0xfff46cc18c397efffdca3f7d4d72fffdca3f7d4d5afff0014086d34efffdca3f7d4d42fffdca3f7d4d2afff7d0a8af341f0037a78e12080f000363e722fb0a9))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xffde041ca8e090fffdca3f7d4d84ffebcd1b9f5a80fff3935ffd3c78fff7fee102a274ffe3cbfca1fc70fff46cc18c3960fffdca3f7d4d54fff59ae82c8131003b0b75350310a else
                0xfff418fcc61a6effebcd1b9f5a42ffdfe61865743effebcd1b9f5a3afffdca3f7d4d270037a78e12081efffdca3f7d4d1b000363e722fb16fff5472366620e9) else
              (if s < 23 then
                0xffebcd1b9f5a90ffe039dd2b9380fff7fee102a278fff7fee102a274ffe3cbfca1fc70fffdca3f7d4d5cfff23701098650fffdca3f7d4d45002f7836c13c21000363e722fb1ca else
                (if s < 24 then
                  0xfff23701098692fffdca3f7d4d86fffdca3f7d4d7afff46cc18c3962fff7d0a8af3433003b0b753503226 else
                  0xffeb7956d93b90ffeb7956d93b80ffe3cbfca1fc78ffe3cbfca1fc74ffb7cb11cd8a70fff46cc18c394cfff418fcc61a410037a78e120830fff59ae82c8128fffdca3f7d4d1cfff54723666210b))) else
            (if s < 27 then
              (if s < 26 then
                0xffffac3b39e196ffffac3b39e186fff46cc18c3982fff418fcc61a76fffdca3f7d4d5effe6a3c295bf52fffdca3f7d4d470037a78e120832fff7d0a8af342efff7d0a8af3422a else
                0xffffac3b39e19cfff23701098694ffffac3b39e18cfffdca3f7d4d88fff1e33c43677cfff46cc18c3964fff46cc18c3959002748df7070348) else
              (if s < 28 then
                0x1003e6f5c57fe361 else
                (if s < 29 then
                  0x1000363e722fb49000363e722fb3d0037a78e1208383 else
                  0xffffac3b39e17f000363e722fb5affffac3b39e14f000363e722fb430037a78e12083affebcd1b9f5a2affe37837dbdd1effcf991841561affe3cbfca1fc16ffebcd1b9f5a0aa)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xfff46cc18c396d002f7836c13c49000363e722fb38fff418fcc61a24ffffac3b39e114ffffac3b39e1046 else
                0xfff46cc18c3972fff7d0a8af344f003b0b7535034affdfe61865742afff7fee102a21effe37837dbdd1afff7fee102a216ffeb7956d93b0a8) else
              (if s < 33 then
                0xffffac3b39e180fff46cc18c3979000363e722fb5cffe39dc44e8e54ffeb7956d93b51002374a9b1624cfff418fcc61a30ffff587673c220ffffac3b39e1109 else
                (if s < 34 then
                  0xfffdca3f7d4d6f003b0b7535035afffdca3f7d4d4b000363e722fb3affebcd1b9f5a2afffdca3f7d4d26fff7fee102a21effe3cbfca1fc1afff7fee102a216ffebcd1b9f5a0aa else
                  0xfffdca3f7d4d75000363e722fb610037a78e12085cfffdca3f7d4d51000363e722fb4cfffdca3f7d4d2c6))) else
            (if s < 37 then
              (if s < 36 then
                0xffebcd1b9f5a8affebcd1b9f5a86ffeb7956d93b82fffdca3f7d4d7b000363e722fb67003b0b7535035efffdca3f7d4d56ffffac3b39e152fffdca3f7d4d32ffffac3b39e122a else
                0xfff46cc18c396d002f7836c13c3d000363e722fb38fffdca3f7d4d24fffdca3f7d4d18fff2370109860c6) else
              (if s < 38 then
                0xfff418fcc61a7efffdca3f7d4d5afff5472366624efffdca3f7d4d43003b0b7535033effdfe61865741effebcd1b9f5a1affebcd1b9f5a168 else
                (if s < 39 then
                  0xfff23701098690fffdca3f7d4d84fffdca3f7d4d78ffe39dc44e8e60fff7fee102a254ffe3cbfca1fc50fff7fee102a24d000363e722fb45002374a9b16240fff46cc18c3930a else
                  0xffe6a3c295bf6effffac3b39e15b0037a78e12084efff5472366624afff7d0a8af343effffac3b39e13afff0014086d326fffdca3f7d4d1afff2370109860e9)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xfff418fcc61a80fff23701098674ffeb7956d93b60fffdca3f7d4d5cffe3cbfca1fc54fff1ceed202250ffe3cbfca1fc4cfffdca3f7d4d44ffeb7956d93b40fff2370109862cfff418fcc61a20b else
                0xfff23701098692fffdca3f7d4d86fff0014086d37affffac3b39e166fff7d0a8af3462fff547236662570037a78e120852ffffac3b39e146ffe6a3c295bf329) else
              (if s < 43 then
                0xfff46cc18c3971002374a9b16261000363e722fb5cfff7fee102a254ffe3cbfca1fc50fff7fee102a24cffe39dc44e8e40fffdca3f7d4d28fffdca3f7d4d1cfff23701098610a else
                (if s < 44 then
                  0xffebcd1b9f5a8affebcd1b9f5a86ffdfe618657483003b0b75350362fffdca3f7d4d5efff54723666252fffdca3f7d4d46fff418fcc61a228 else
                  0xfff23701098694fffdca3f7d4d88fffdca3f7d4d7d000363e722fb69002f7836c13c64fff46cc18c39346))) else
            (if s < 47 then
              (if s < 46 then
                0xffffac3b39e17efffdca3f7d4d6effffac3b39e14efffdca3f7d4d4b003b0b75350343000363e722fb3afffdca3f7d4d26ffeb7956d93b1effebcd1b9f5a1affebcd1b9f5a16a else
                0xfffdca3f7d4d75000363e722fb54fffdca3f7d4d510037a78e120845000363e722fb40fffdca3f7d4d2c6) else
              (if s < 48 then
                0xffebcd1b9f5a96fff7fee102a28affe3cbfca1fc86fff7fee102a282fffdca3f7d4d7affebcd1b9f5a77000363e722fb66fffdca3f7d4d57003b0b75350346fffdca3f7d4d32a else
                (if s < 49 then
                  0xffffac3b39e190ffff587673c280fff418fcc61a71002374a9b16254ffeb7956d93b50ffe39dc44e8e4d000363e722fb44fff46cc18c3928ffffac3b39e1209 else
                  0xffeb7956d93b96fff7fee102a28affe37837dbdd86fff7fee102a282ffdfe618657477003b0b75350356fff7d0a8af3452fff46cc18c392e8)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xffffac3b39e19cffffac3b39e18cfff418fcc61a7d000363e722fb69002f7836c13c58fff46cc18c39346 else
                0xffebcd1b9f5a96ffe3cbfca1fc8affcf9918415686ffe37837dbdd82ffebcd1b9f5a770037a78e120867000363e722fb5effffac3b39e153000363e722fb46ffffac3b39e122a) else
              (if s < 53 then
                0x10037a78e120869000363e722fb65000363e722fb583 else
                (if s < 54 then
                  0x1003e6f5c57fe6a1 else
                  0x1002748df70706cfff46cc18c3948fff46cc18c393cfff1e33c436724fffdca3f7d4d18ffffac3b39e114fff2370109860cffffac3b39e1048))) else
            (if s < 57 then
              (if s < 56 then
                0xfff7d0a8af347efff7d0a8af34730037a78e12086efffdca3f7d4d5affe6a3c295bf4efffdca3f7d4d42fff418fcc61a2afff46cc18c391effffac3b39e11affffac3b39e10aa else
                0xfff54723666290fffdca3f7d4d84fff59ae82c81790037a78e120870fff418fcc61a60fff46cc18c3954ffb7cb11cd8a30ffe3cbfca1fc2cffe3cbfca1fc28ffeb7956d93b20ffeb7956d93b10b) else
              (if s < 58 then
                0x1003b0b7535037efff7d0a8af346efff46cc18c393efffdca3f7d4d26fffdca3f7d4d1afff2370109860e6 else
                (if s < 59 then
                  0x1000363e722fb85002f7836c13c80fffdca3f7d4d5cfff23701098650fffdca3f7d4d44ffe3cbfca1fc30fff7fee102a22cfff7fee102a228ffe039dd2b9320ffebcd1b9f5a10a else
                  0xfff54723666293000363e722fb8afffdca3f7d4d870037a78e120882fffdca3f7d4d7affebcd1b9f5a66ffdfe618657462ffebcd1b9f5a5efff418fcc61a329))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x1003b0b75350390fff59ae82c8170fffdca3f7d4d4cfff46cc18c3940ffe3cbfca1fc30fff7fee102a22cfff3935ffd3c28ffebcd1b9f5a20fffdca3f7d4d1cffde041ca8e010a else
                0x1000363e722fb970037a78e120892fff7d0a8af3482fffdca3f7d4d76fffdca3f7d4d5efff0014086d352fffdca3f7d4d46fffdca3f7d4d2efff46cc18c39229) else
              (if s < 63 then
                0xffef3102c2559cffebcd1b9f5a990018bbcd17c494fffdca3f7d4d88fffb947efa9a7cfff418fcc61a64fffdca3f7d4d58fff1e33c4367348 else
                (if s < 64 then
                  0x1003b0b75350372fff7d0a8af346effffac3b39e15afff418fcc61a4affffac3b39e13afff46cc18c39266 else
                  0xffffac3b39e191000363e722fb85002f7836c13c74ffff587673c260fff418fcc61a50ffffac3b39e140ffeb7956d93b30ffe039dd2b932cffebcd1b9f5a289))) else
            (if s < 67 then
              (if s < 66 then
                0x1000363e722fb96fff7d0a8af347b0037a78e120876ffe37837dbdd66fff7fee102a262fff7fee102a25effdfe618657456ffeb7956d93b46fff46cc18c39329 else
                0x10037a78e120885000363e722fb81000363e722fb74fffdca3f7d4d70fffdca3f7d4d4cfffdca3f7d4d286) else
              (if s < 68 then
                0xffffac3b39e193003e6f5c57fe86fffdca3f7d4d76ffcf9918415666ffe37837dbdd62ffe3cbfca1fc5effebcd1b9f5a56fffdca3f7d4d52ffebcd1b9f5a46ffffac3b39e132fffdca3f7d4d2eb else
                (if s < 69 then
                  0x1000363e722fb99000363e722fb8d0037a78e120888fffdca3f7d4d7cfffdca3f7d4d58fffdca3f7d4d346 else
                  0x10037a78e120897000363e722fb93000363e722fb76ffe3cbfca1fc66fff7fee102a262fff7fee102a25effebcd1b9f5a56ffebcd1b9f5a468)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffebcd1b9f5a9d0026d890d45d98ffeb7956d93b95000363e722fb88ffffac3b39e164ffffac3b39e1346 else
                0x1000363e722fb9f003b0b7535039a2) else
              (if s < 73 then
                0xffff587673c290ffffac3b39e181003b0b75350378fff54723666270ffffac3b39e160fff2370109864cffeb7956d93b30ffebcd1b9f5a2cffde041ca8e0289 else
                (if s < 74 then
                  0xffffac3b39e197000363e722fb8affffac3b39e1870037a78e12087afff54723666276fff23701098652fff2370109862e7 else
                  0xffe6dc1efed89cfff7fee102a298fff7fee102a294ffeb7956d93b8d0018bbcd17c47cfff23701098658fff237010986347))) else
            (if s < 78 then
              (if s < 76 then
                0xffffac3b39e1930037a78e12088b000363e722fb83000363e722fb7affebcd1b9f5a66ffeb7956d93b62ffebcd1b9f5a5effffac3b39e1328 else
                (if s < 77 then
                  0xffe3cbfca1fc9cfff7fee102a298fff7fee102a2950026d890d45d8d000363e722fb88ffebcd1b9f5a7c6 else
                  0x1000363e722fb9f003b0b7535038e2)) else
              (if s < 79 then
                0x1000740a6535e9cffe3cbfca1fc98ffe6dc1efed894ffebcd1b9f5a8cffef3102c2557cffffac3b39e164ffffac3b39e1347 else
                (if s < 80 then
                  0x10037a78e12089f000363e722fb9b000363e722fb8e3 else
                  0x1003e6f5c57fea01)))))))

theorem square7_valid : square7.valid = true := by decide +kernel

def square8 : Block where
  ops := [
    ⟨28238073107,[(false,2,3),(false,1,0),(true,1,2)],28,true,true,false,(0,1)⟩,
    ⟨-120774665053,[(false,2,3),(false,1,2),(true,1,0)],36,false,false,true,(0,1)⟩,
    ⟨-140619900101,[(true,2,3),(false,1,0),(true,1,2)],48,true,true,false,(0,1)⟩,
    ⟨-43714844742,[(true,2,3),(false,1,2),(true,1,0)],56,false,false,true,(0,1)⟩,
    ⟨-100873388275,[(false,0,1),(false,2,1),(true,2,3)],72,false,true,false,(1,1)⟩,
    ⟨-348412134144,[(false,2,0)],4,true,true,true,(1,1)⟩,
    ⟨-306459231191,[(true,2,0)],5,true,true,true,(1,1)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0xff5dc2097a00001 else
                0xff5dc2097a00121) else
              (if s < 3 then
                0xffc23723836a6cffde55dea6c748ffe3e144dca338feb3f63d662c250006931ecd1318ff714b36785214ffea7463a9b60cffe3e144dca308ff390dc03198049 else
                (if s < 4 then
                  0xff5dc2097a00061 else
                  0xffd9b3a9445d6cfff5d26467ba48ffe3e144dca338fff5d26467ba24ff5dc2097a0018ffe3e144dca3046))) else
            (if s < 7 then
              (if s < 6 then
                0xffe8837a3f0d6effe8837a3f0d4afecf0d3ff2522affef16990c2026ffe3e144dca31eff5bbf9a22081affe3e144dca3170006931ecd130eff714b3678520a9 else
                0xffbf892eacab6cffd514cb02f548ffea7463a9b638ffd514cb02f524ff5dc2097a000cffea7463a9b6046) else
              (if s < 8 then
                0xffe5d585684e72ffdf42669b3b4f0006931ecd133effdf42669b3b2aff5dc2097a001f0006931ecd130a6 else
                (if s < 9 then
                  0xffe5d585684e78ffe8837a3f0d70ffdf42669b3b54ffe8837a3f0d4d0006931ecd1344fe9230eb6a3030ffe3e144dca32cffd2f7dde8c328ff714b367852210006931ecd131cff7e7174127810b else
                  0xff5dc2097a00021)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0xff714b36785224fecf0d3ff25214ff714b367852043 else
                0xffc23723836a730006931ecd135affe4e8fd73da4effea7463a9b642ffc7c289b9463effe3e144dca33affde55dea6c72aff5dc2097a0026ffe3e144dca30a9) else
              (if s < 13 then
                0xffe5d585684e6cffdf42669b3b490006931ecd1338ffdf42669b3b24ff5dc2097a00090006931ecd13046 else
                (if s < 14 then
                  0xffbf892eacab72ffd514cb02f54effea7463a9b63eff4660017b472afecf0d3ff2521aff5bbf9a22080a6 else
                  0xffe5d585684e78ffe8837a3f0d750006931ecd135cffc323ab77de54ffd2f7dde8c350ffe3e144dca34d000d263d9a2644ffdf42669b3b30ff464583b90d2d0006931ecd1310a))) else
            (if s < 17 then
              (if s < 16 then
                0xffd9b3a9445d72fff5d26467ba4effe3e144dca33efff5d26467ba2aff5dc2097a000effe3e144dca30a6 else
                0xff714b36785230fecf0d3ff25220ff714b367852103) else
              (if s < 18 then
                0xffe8837a3f0d76ffe3e144dca366ffe3e144dca362ffea7463a9b65effef16990c20530006931ecd1346ff5dc2097a0032ffe8837a3f0d2e8 else
                (if s < 19 then
                  0xffce58ffa75b6cffdf42669b3b48ffef16990c2038ff2fd003aec824ffdf42669b3b18ff714b36785214ffd514cb02f50cfff5d26467ba08feb3f63d662c049 else
                  0xffce58ffa75b72ffdf42669b3b5affbe84cd36764effd514cb02f542ffe4e8fd73da3efff5d26467ba3affdf42669b3b2aff5dc2097a0016ffef16990c200a9))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0xffe5d585684e90ffe5d585684e84ff501951d77078ffd9b3a9445d74ffd9b3a9445d70ffbd9845420254ffd2f7dde8c344ffbd9845420230ff5dc2097a0028ffd2f7dde8c310a else
                0xffe8837a3f0d7effe8837a3f0d4aff714b3678522affdf42669b3b26fff5d26467ba1eff4660017b471affde55dea6c716ffdf42669b3b0efecf0d3ff2520a9) else
              (if s < 23 then
                0xffe8837a3f0d84ffd9b3a9445d78ffdf42669b3b5cffeba4c8cf7454ffbd9845420250fff5d26467ba4cffc323ab77de44fff5d26467ba30ff464583b90d1cffe3e144dca310a else
                (if s < 24 then
                  0xffe5d585684e92ffc23723836a8affbf892eacab86ffd9b3a9445d82ffce58ffa75b7affd106f47e1a56ffe8837a3f0d32ff5dc2097a002effe8837a3f0d229 else
                  0xffe8837a3f0d90ffd9b3a9445d78ffe8837a3f0d5cfff5d26467ba54ffe3e144dca344ff5cefff47c630fff5d26467ba2cffbd9845420228ff714b36785220ffdf42669b3b1cfe9230eb6a3010b))) else
            (if s < 27 then
              (if s < 26 then
                0xffe8837a3f0d96fff5d26467ba66ffde55dea6c762ffd514cb02f55effdf42669b3b52ffdf42669b3b46ffe8837a3f0d2eff5dc2097a00228 else
                0xffc23723836a9cffd9b3a9445d98ffbf892eacab94ffe5d585684e88ffce58ffa75b7cffe8837a3f0d68ffe8837a3f0d58ff2ec8fdf81a348) else
              (if s < 28 then
                0xff5dc2097a00361 else
                (if s < 29 then
                  0xffe8837a3f0d6cff464583b90d48ffef16990c20250006931ecd1318ffea7463a9b60cffe3e144dca308ffe3e144dca3047 else
                  0xffe3e144dca37efff5d26467ba6efecf0d3ff2525aff4afedfbcaf4aff714b3678523afff5d26467ba26ffe3e144dca3167)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0xff5dc2097a003c1 else
                0xffe3e144dca37effde55dea6c76eff5dc2097a004effc23723836a4affe4e8fd73da26ffe3e144dca31effea7463a9b61affc7c289b946170006931ecd130e9) else
              (if s < 33 then
                0xfecf0d3ff25260ff714b36785250ff714b367852403 else
                (if s < 34 then
                  0xffea7463a9b67effd514cb02f56effbf892eacab4aff5dc2097a0042ffd514cb02f526ffea7463a9b6166 else
                  0x10006931ecd1384ffdf42669b3b74ffe8837a3f0d70ff5dc2097a0054ffe5d585684e50ffe8837a3f0d4cffe3e144dca330ffc323ab77de2cffd2f7dde8c329000d263d9a261d0006931ecd1310b))) else
            (if s < 37 then
              (if s < 36 then
                0x10006931ecd138affdf42669b3b7afecf0d3ff25266ff5720bbe0a056ff714b36785246ffdf42669b3b330006931ecd13227 else
                0xffe8837a3f0d6cff464583b90d38ffdf42669b3b24ffdf42669b3b18ffd514cb02f50cfff5d26467ba08ffde55dea6c7047) else
              (if s < 38 then
                0xffd106f47e1a72ff5720bbe0a05affce58ffa75b4efecf0d3ff2524affbf892eacab42ffc23723836a3eff4afedfbcaf3affe8837a3f0d2affe8837a3f0d0a9 else
                (if s < 39 then
                  0xffdf42669b3b90ffc323ab77de84ffbd9845420278ffeba4c8cf7474fff5d26467ba70ff5dc2097a005cffd9b3a9445d50ffe8837a3f0d44fff5d26467ba2cffe3e144dca31cffe8837a3f0d10b else
                  0xffef16990c207effdf42669b3b6effce58ffa75b4aff5dc2097a003effbe84cd367626fff5d26467ba1effd514cb02f51affe4e8fd73da16ffdf42669b3b0e9)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0xffd2f7dde8c384ffbd9845420274ff714b36785260ffe5d585684e5cffd9b3a9445d54fe1f2691c9c250ffd9b3a9445d4cffe5d585684e44ff714b36785240ffbd984542022cffd2f7dde8c31cb else
                0xffdf42669b3b92ffe4e8fd73da8affd514cb02f586fff5d26467ba82ffbe84cd36767aff5dc2097a0062ffce58ffa75b56ffdf42669b3b32ffef16990c20229) else
              (if s < 43 then
                0xffe8837a3f0d90ffe3e144dca384fff5d26467ba74ffe8837a3f0d5cffd9b3a9445d50ff5dc2097a0044fff5d26467ba30ffeba4c8cf742cffbd9845420228ffc323ab77de1cffdf42669b3b10b else
                (if s < 44 then
                  0xffe8837a3f0d96ffe8837a3f0d76ff4afedfbcaf66ffc23723836a62ffbf892eacab5efecf0d3ff25256ffce58ffa75b52ff5720bbe0a046ffd106f47e1a2e9 else
                  0xffde55dea6c79cfff5d26467ba98ffd514cb02f594ffdf42669b3b88ffdf42669b3b7cff464583b90d68ffe8837a3f0d347))) else
            (if s < 47 then
              (if s < 46 then
                0x10006931ecd137effdf42669b3b6eff714b3678525aff5720bbe0a04afecf0d3ff2523affdf42669b3b270006931ecd13167 else
                0x10006931ecd1391000d263d9a2684ffd2f7dde8c378ffc323ab77de74ffe3e144dca370ffe8837a3f0d54ffe5d585684e50ff5dc2097a004cffe8837a3f0d30ffdf42669b3b2d0006931ecd131cb) else
              (if s < 48 then
                0xffea7463a9b68affd514cb02f57aff5dc2097a005effbf892eacab56ffd514cb02f532ffea7463a9b6226 else
                (if s < 49 then
                  0xff714b36785260ff714b36785250fecf0d3ff252403 else
                  0x10006931ecd1392ffc7c289b9468affea7463a9b686ffe3e144dca382ffe4e8fd73da7affc23723836a56ff5dc2097a0052ffde55dea6c732ffe3e144dca3229)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xff5dc2097a00641 else
                0xffe3e144dca38afff5d26467ba7aff714b36785266ff4afedfbcaf56fecf0d3ff25246fff5d26467ba32ffe3e144dca3227) else
              (if s < 53 then
                0xffe3e144dca39cffe3e144dca398ffea7463a9b6950006931ecd1388ffef16990c207cff464583b90d58ffe8837a3f0d347 else
                (if s < 54 then
                  0xff5dc2097a006a1 else
                  0xff2ec8fdf81a6cffe8837a3f0d48ffe8837a3f0d38ffce58ffa75b24ffe5d585684e18ffbf892eacab0cffd9b3a9445d08ffc23723836a048))) else
            (if s < 57 then
              (if s < 56 then
                0xff5dc2097a007effe8837a3f0d72ffdf42669b3b5affdf42669b3b4effd514cb02f542ffde55dea6c73efff5d26467ba3affe8837a3f0d0a8 else
                0xfe9230eb6a3090ffdf42669b3b84ff714b36785280ffbd9845420278fff5d26467ba74ff5cefff47c670ffe3e144dca35cfff5d26467ba4cffe8837a3f0d44ffd9b3a9445d28ffe8837a3f0d10b) else
              (if s < 58 then
                0xffe8837a3f0d7eff5dc2097a0072ffe8837a3f0d6effd106f47e1a4affce58ffa75b26ffd9b3a9445d1effbf892eacab1affc23723836a16ffe5d585684e0e9 else
                (if s < 59 then
                  0xffe3e144dca390ff464583b90d84fff5d26467ba70ffc323ab77de5cfff5d26467ba54ffbd9845420250ffeba4c8cf744cffdf42669b3b44ffd9b3a9445d28ffe8837a3f0d1ca else
                  0xfecf0d3ff25296ffdf42669b3b92ffde55dea6c78aff4660017b4786fff5d26467ba82ffdf42669b3b7aff714b36785276ffe8837a3f0d56ffe8837a3f0d229))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffd2f7dde8c390ff5dc2097a0078ffbd9845420270ffd2f7dde8c35cffbd984542024cffd9b3a9445d30ffd9b3a9445d2cff501951d77028ffe5d585684e1cffe5d585684e10a else
                0xffef16990c2096ff5dc2097a008affdf42669b3b76fff5d26467ba66ffe4e8fd73da62ffd514cb02f55effbe84cd367652ffdf42669b3b46ffce58ffa75b2e9) else
              (if s < 63 then
                0xfeb3f63d662c9cfff5d26467ba98ffd514cb02f594ff714b3678528cffdf42669b3b88ff2fd003aec87cffef16990c2068ffdf42669b3b58ffce58ffa75b349 else
                (if s < 64 then
                  0xffe8837a3f0d72ff5dc2097a006f0006931ecd135affef16990c204effea7463a9b642ffe3e144dca33effe3e144dca33affe8837a3f0d2a8 else
                  0xff714b36785290fecf0d3ff25280ff714b367852703))) else
            (if s < 67 then
              (if s < 66 then
                0xffe3e144dca396ff5dc2097a0092fff5d26467ba76ffe3e144dca362fff5d26467ba52ffd9b3a9445d2e6 else
                0x10006931ecd1390ff464583b90d74ffdf42669b3b71000d263d9a265cffe3e144dca354ffd2f7dde8c350ffc323ab77de4d0006931ecd1344ffe8837a3f0d2cffe5d585684e28a) else
              (if s < 68 then
                0xff5bbf9a220896fecf0d3ff25286ff4660017b4776ffea7463a9b662ffd514cb02f552ffbf892eacab2e6 else
                (if s < 69 then
                  0x10006931ecd139cff5dc2097a0098ffdf42669b3b7d0006931ecd1368ffdf42669b3b58ffe5d585684e346 else
                  0xffe3e144dca396ff5dc2097a007affde55dea6c776ffe3e144dca366ffc7c289b94662ffea7463a9b65effe4e8fd73da530006931ecd1346ffc23723836a2e9)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xff714b3678529cfecf0d3ff2528cff714b3678527c3 else
                0xff5dc2097a009e1) else
              (if s < 73 then
                0xff7e71741278910006931ecd1384ff714b36785280ffd2f7dde8c378ffe3e144dca374fe9230eb6a30710006931ecd135cffe8837a3f0d54ffdf42669b3b4cffe8837a3f0d30ffe5d585684e28b else
                (if s < 74 then
                  0x10006931ecd1396ff5dc2097a0082ffdf42669b3b770006931ecd1362ffdf42669b3b52ffe5d585684e2e6 else
                  0xffea7463a9b69cff5dc2097a0094ffd514cb02f57cffea7463a9b668ffd514cb02f558ffbf892eacab346))) else
            (if s < 78 then
              (if s < 76 then
                0xff714b367852970006931ecd1392ffe3e144dca38aff5bbf9a220886ffe3e144dca382ffef16990c207afecf0d3ff25276ffe8837a3f0d56ffe8837a3f0d329 else
                (if s < 77 then
                  0xffe3e144dca39cff5dc2097a0088fff5d26467ba7cffe3e144dca368fff5d26467ba58ffd9b3a9445d346 else
                  0xff5dc2097a009a1)) else
              (if s < 79 then
                0xff390dc031989cffe3e144dca398ffea7463a9b694ff714b3678528d0006931ecd1388feb3f63d662c7cffe3e144dca368ffde55dea6c758ffc23723836a349 else
                (if s < 80 then
                  0xff5dc2097a008e1 else
                  0xff5dc2097a00a01)))))))

theorem square8_valid : square8.valid = true := by decide +kernel

def square9 : Block where
  ops := [
    ⟨-7109843794,[(false,2,0),(true,2,1),(false,3,2)],19,true,true,true,(1,1)⟩,
    ⟨-144246687738,[(false,3,2),(false,2,1),(true,2,0)],22,false,true,true,(1,1)⟩,
    ⟨6036105481,[(false,2,0),(true,2,1),(true,3,2)],39,true,true,true,(1,1)⟩,
    ⟨45721656395,[(true,3,2),(false,2,1),(true,2,0)],42,false,true,true,(1,1)⟩,
    ⟨107336773092,[(false,2,0),(false,2,1),(true,2,0)],24,false,true,true,(1,1)⟩,
    ⟨-119204977087,[(false,2,0),(true,2,1),(false,2,1)],25,true,true,true,(1,1)⟩,
    ⟨253621618832,[(false,3,2),(false,2,0),(true,2,3)],64,true,true,true,(1,1)⟩,
    ⟨-92246019154,[(false,2,0),(true,2,3),(false,3,2)],65,true,true,true,(1,1)⟩,
    ⟨75008832259,[(false,0,2),(false,0,3)],125,false,true,false,(1,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10022edbfe606001 else
                0x1001176dff30337001176dff303122) else
              (if s < 3 then
                0x10036c99c3cf86d0026fa83e54748fffe583864ae3d00141837a47524fffd3c99942518ffde6a3a380614ffd9ff0c30d90cffde6a3a380608ffbcd474700c049 else
                (if s < 4 then
                  0x10022edbfe606061 else
                  0xffffc0000db76d000167c7a90949000fcf1857b13cffc410d6475024fff5b5b4594418ffde6a3a380614ffe2970ccaef0cffde6a3a3806048))) else
            (if s < 7 then
              (if s < 6 then
                0x10037099c2f4173002592bc3c3e4effde6a3a380642ffde6a3a38063effde6a3a38063b0037099c2f412b0018fdc52de4270018fdc52de41b0018fdc52de40e9 else
                0xffffc0000db76d000167c7a90948fffe583864ae3cffdd0e9b753424ffe43ed4664118fff767ff65ea14ffe81bd97be40cffe2970ccaef08ffd9ff0c30d9049) else
              (if s < 8 then
                0x1001176dff303430018fdc52de42afff40decbdf21efffb94d1f8d31affe2970ccaef170018fdc52de40a6 else
                (if s < 9 then
                  0x10020190f839278ffe90f73545174ffe90f73545171003037f5588955000aa5391c4b51000aa5391c4b4d003d43a7445f30ffed3c45e73a2d00063a0b151e290018fdc52de4210018fdc52de41d0031fb8a5bc810c else
                  0x1001176dff30337001176dff303022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1003b0d06c8906d004c83e6bb9349001176dff3033900540acbf674250018fdc52de418fff767ff65ea0cffde6a3a380608ffde6a3a3806048 else
                0xfffbbc9574686effefe11a2b095affca57b754bd4afffe583864ae3effde6a3a38063affd02c5182f826ffe43ed466411affe2970ccaef0e8) else
              (if s < 13 then
                0x1001176dff3033d0018fdc52de4250018fdc52de414ffe43ed466410cfff5b5b4594408fffd3c999425046 else
                (if s < 14 then
                  0x1003b0d06c89072ffffc0000db76effde6a3a38065b004c83e6bb934effdfd201e10f4affde6a3a380642ffee39528fb73effbcd474700c3b00540acbf6742afffea4613d2e26ffe43ed466411efffa7933284a1affe43ed4664116fffb94d1f8d30f0018fdc52de40af else
                  0xfffbfc9566b175001176dff30360ffea85b573ae50fffd3c99942530ffcec489d9ef2cffe43ed46641290018fdc52de4210018fdc52de4108))) else
            (if s < 17 then
              (if s < 16 then
                0xffffc0000db76effde6a3a38065affdfd201e10f4b000fcf1857b142fffcb070c95c3effdcc2729cb43affe5a69c0f4a26ffe43ed466411afff40decbdf20e9 else
                0x100241c7a1ce178ffe90f73545174ffe90f73545171005581583c8c550008fd7180f9510008fd7180f94d001176dff303450045b23fe4db31000aa5391c4b2d0023a2fe4a2f290018fdc52de41d0018fdc52de410c) else
              (if s < 18 then
                0xfffbfc9566b17b000fcf1857b166fffe583864ae62fffe583864ae5effea85b573ae56ffea85b573ae326 else
                (if s < 19 then
                  0x10037099c2f416d003b0d06c89048ffea85b573ae3900a81597ece8250018fdc52de41900540acbf67414ffdd0e9b75340cffc410d647500900141837a475049 else
                  0xfffbfc9566b17f003b0d06c8905b002592bc3c3e4b004c83e6bb933b0018fdc52de42affe5a69c0f4a1efffea4613d2e1affd02c5182f8170018fdc52de40a9))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10020190f83929100241c7a1ce181001fd90f914971000aa5391c4b60ffea85b573ae5d000aa5391c4b50ffebed7d1cb74d0008fd7180f9410009499a597930ffe5a69c0f4a2cffa058a305f0290023a2fe4a2f20ffe43ed466411d00063a0b151e10e else
                0x10037099c2f4173003b0d06c8904effdfd201e10f42ffca57b754bd3effdfd201e10f3b00761a0d91202b0018fdc52de42700540acbf6741b0018fdc52de40f0037099c2f410aa) else
              (if s < 23 then
                0xffe90f73545190fffbfc9566b184ffe90f73545180ffe8cf736208710045b23fe4db61000167c7a9095500319fbd0192510002cf8f52124d005581583c8c41000aa5391c4b30ffe5a69c0f4a29000aa5391c4b20ffcec489d9ef1cffed3c45e73a10e else
                (if s < 24 then
                  0x10037099c2f4197003b0d06c890870037099c2f4177000167c7a90966ffebed7d1cb763000167c7a9095effea85b573ae52ffd50b6ae75c2e8 else
                  0xffe90f73545190ffe90f73545181001fd90f914978ffe8cf73620874ffd19ee6c41071000aa5391c4b610045b23fe4db5500154a72389651000c0d00c5544cffea85b573ae450008fd7180f941008b647fc9b631000aa5391c4b2d0009499a5979290045b23fe4db20fffd3c9994251d003d43a7445f111))) else
            (if s < 27 then
              (if s < 26 then
                0xfffbbc9574688affffc0000db786ffffc0000db783003b0d06c89067002592bc3c3e57004c83e6bb9346ffea85b573ae227 else
                0x10036c99c3cf89cffffc0000db798ffffc0000db795003b0d06c8908d0037099c2f417cffea85b573ae68ffea85b573ae58ffd50b6ae75c348) else
              (if s < 28 then
                0x1001176dff30313001176dff303022 else
                (if s < 29 then
                  0xffea85b573ae6cfffbfc9566b148ffea85b573ae25001176dff303144 else
                  0x1000fcf1857b17f000167c7a90973003b0d06c8906efffd3c9994255afffcfc99a1dc4f003b0d06c8904afffd3c99942542ffdfd201e10f2b004c83e6bb9326ffdcc2729cb41effbcd474700c1affde6a3a380616ffde6a3a38060ad)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x1001176dff30318fffe583864ae0d000fcf1857b108fffe583864ae044 else
                0xfffe583864ae7effebed7d1cb772ffe43ed466415affdffb69daa94effe43ed4664142ffca57b754bd2afffcb070c95c1effee39528fb71afffe583864ae16ffde6a3a38060aa) else
              (if s < 33 then
                0x1001176dff30385000aa5391c4b790045b23fe4db75000aa5391c4b710018fdc52de45cffe90f73545155003d1a3f4ac550ffe90f7354514d0018fdc52de4450008fd7180f931005581583c8c2d0008fd7180f928c else
                (if s < 34 then
                  0xfffe583864ae7f000167c7a90972fffd3c9994255affe3fed473f84f0018fdc52de44affc87da8cc8242ffe43ed466413efffd3c9994253affdfd201e10f2b000fcf1857b11effde6a3a38061b001176dff3030effde6a3a38060ad else
                  0xffea85b573ae790018fdc52de460ffe03b69ccf254fffd3c99942550ffe43ed466414d0018fdc52de440ffea85b573ae31001176dff303208))) else
            (if s < 37 then
              (if s < 36 then
                0xffefe11a2b098affde6a3a380686ffde6a3a380683003b0d06c8907afffd3c99942566ffe43ed4664162fffd3c9994255f00540acbf674570018fdc52de4530031fb8a5bc847004c83e6bb9332b else
                0xffea85b573ae6cfffbfc9566b139003b0d06c89025004c83e6bb9315000167c7a9090d000167c7a909090026fa83e547047) else
              (if s < 38 then
                0xffea85b573ae7f002592bc3c3e6f00540acbf6745b0018fdc52de44f006e13385e824b0018fdc52de443003b0d06c8903b002592bc3c3e26ffdfd201e10f1effdfd201e10f1affca57b754bd16b else
                (if s < 39 then
                  0x1003037f5588991005581583c8c81000167c7a909750045b23fe4db70ffe90f73545160ffe03b69ccf25cffcd0e47c84950ffe43ed4664144ffe90f73545141000c0d00c554310002cf8f52122cffebed7d1cb7290008fd7180f921000aa5391c4b10e else
                  0xffea85b573ae730018fdc52de45b0018fdc52de44affe3fed473f842ffdffb69daa93efffcfc99a1dc3b003b0d06c8902b004c83e6bb931b002592bc3c3e0a9)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1000aa5391c4b90ffea85b573ae850008fd7180f981000aa5391c4b7900319fbd01927500154a72389671003d1a3f4ac560fffd3c9994255cffcd0e47c84955003a2b524adc50ffcd0e47c8494cfffd3c99942545003d1a3f4ac54100154a7238963100319fbd01922d000aa5391c4b290008fd7180f920ffea85b573ae1d000aa5391c4b113 else
                0x1002592bc3c3e97004c83e6bb9387003b0d06c89076fffcfc99a1dc66ffdffb69daa962ffe3fed473f85f0018fdc52de4570018fdc52de446ffea85b573ae2e9) else
              (if s < 43 then
                0x1000aa5391c4b910008fd7180f980ffebed7d1cb7790002cf8f521275000c0d00c55470ffe90f73545160ffe43ed466415cffcd0e47c84950ffe03b69ccf244ffe90f735451410045b23fe4db31000167c7a9092d005581583c8c21003037f5588910e else
                (if s < 44 then
                  0xffca57b754bd8affdfd201e10f86ffdfd201e10f83002592bc3c3e7b003b0d06c890670018fdc52de45f006e13385e82570018fdc52de45300540acbf67447002592bc3c3e32ffea85b573ae22b else
                  0x10026fa83e5479d000167c7a90999000167c7a90995004c83e6bb938d003b0d06c8907cfffbfc9566b168ffea85b573ae347))) else
            (if s < 47 then
              (if s < 46 then
                0x1004c83e6bb936f0031fb8a5bc85b0018fdc52de44f00540acbf6744afffd3c99942542ffe43ed466413efffd3c9994253b003b0d06c89026ffde6a3a38061effde6a3a38061affefe11a2b0916b else
                0x1001176dff30380ffea85b573ae710018fdc52de460ffe43ed4664154fffd3c99942550ffe03b69ccf24d0018fdc52de440ffea85b573ae288) else
              (if s < 48 then
                0xffde6a3a380697001176dff30392ffde6a3a380687000fcf1857b182ffdfd201e10f76fffd3c99942566ffe43ed4664162ffc87da8cc825f0018fdc52de456ffe3fed473f852fffd3c99942547000167c7a9092efffe583864ae22d else
                (if s < 49 then
                  0x10008fd7180f979005581583c8c750008fd7180f9710018fdc52de45cffe90f73545155003d1a3f4ac550ffe90f7354514d0018fdc52de445000aa5391c4b310045b23fe4db2d000aa5391c4b29001176dff3031cc else
                  0xffde6a3a380696fffe583864ae8affee39528fb786fffcb070c95c82ffca57b754bd76ffe43ed466415effdffb69daa952ffe43ed4664146ffebed7d1cb72efffe583864ae22a)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0xfffe583864ae9d000fcf1857b198fffe583864ae95001176dff303884 else
                0xffde6a3a380696ffde6a3a38068affbcd474700c86ffdcc2729cb483004c83e6bb937affdfd201e10f76fffd3c9994255f003b0d06c89056fffcfc99a1dc52fffd3c99942547003b0d06c89033000167c7a9092f000fcf1857b122d) else
              (if s < 53 then
                0x1001176dff3038cffea85b573ae7cfffbfc9566b158ffea85b573ae344 else
                (if s < 54 then
                  0x1001176dff3039f001176dff3038e2 else
                  0xffd50b6ae75c6cffea85b573ae48ffea85b573ae390037099c2f4125003b0d06c89014ffffc0000db70cffffc0000db7090036c99c3cf8048))) else
            (if s < 57 then
              (if s < 56 then
                0xffea85b573ae7f004c83e6bb935b002592bc3c3e4b003b0d06c8903affffc0000db71effffc0000db71afffbbc957468167 else
                0x1003d43a7445f90fffd3c999425850045b23fe4db810009499a597979000aa5391c4b75008b647fc9b6710008fd7180f960ffea85b573ae5d000c0d00c5545500154a723896510045b23fe4db4d000aa5391c4b40ffd19ee6c41030ffe8cf7362082d001fd90f914928ffe90f73545120ffe90f735451111) else
              (if s < 58 then
                0xffd50b6ae75c72ffea85b573ae4f000167c7a90942ffebed7d1cb73f000167c7a9093b0037099c2f412b003b0d06c8901b0037099c2f410a8 else
                (if s < 59 then
                  0xffed3c45e73a90ffcec489d9ef85000aa5391c4b80ffe5a69c0f4a79000aa5391c4b71005581583c8c610002cf8f52125500319fbd019251000167c7a9094d0045b23fe4db40ffe8cf73620830ffe90f73545120fffbfc9566b11cffe90f73545110e else
                  0x10037099c2f41970018fdc52de49300540acbf674870018fdc52de47b00761a0d912076ffdfd201e10f66ffca57b754bd62ffdfd201e10f5f003b0d06c890530037099c2f412ea))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x100063a0b151e90ffe43ed46641850023a2fe4a2f80ffa058a305f078ffe5a69c0f4a750009499a5979710008fd7180f960ffebed7d1cb755000aa5391c4b50ffea85b573ae45000aa5391c4b41001fd90f91493100241c7a1ce1210020190f839210e else
                0x10018fdc52de496ffd02c5182f88afffea4613d2e86ffe5a69c0f4a830018fdc52de477004c83e6bb9367002592bc3c3e57003b0d06c89046fffbfc9566b1229) else
              (if s < 63 then
                0x100141837a4759cffc410d6475098ffdd0e9b75349500540acbf6748d0018fdc52de48900a81597ece87cffea85b573ae69003b0d06c890590037099c2f41349 else
                (if s < 64 then
                  0xffea85b573ae6effea85b573ae4afffe583864ae42fffe583864ae3f000fcf1857b13afffbfc9566b1266 else
                  0x10018fdc52de4910018fdc52de4850023a2fe4a2f79000aa5391c4b750045b23fe4db71001176dff3035d0008fd7180f9550008fd7180f951005581583c8c4cffe90f73545130ffe90f7354512d00241c7a1ce128c))) else
            (if s < 67 then
              (if s < 66 then
                0xfff40decbdf292ffe43ed4664186ffe5a69c0f4a7affdcc2729cb466fffcb070c95c63000fcf1857b15effdfd201e10f56ffde6a3a380646ffffc0000db7329 else
                0x10018fdc52de4910018fdc52de480ffe43ed4664178ffcec489d9ef74fffd3c99942570ffea85b573ae51001176dff30340fffbfc9566b12c8) else
              (if s < 68 then
                0x10018fdc52de496fffb94d1f8d392ffe43ed466418afffa7933284a86ffe43ed4664182fffea4613d2e7b00540acbf67476ffbcd474700c66ffee39528fb762ffde6a3a38065effdfd201e10f57004c83e6bb9352ffde6a3a380646ffffc0000db733003b0d06c8902ef else
                (if s < 69 then
                  0xfffd3c9994259cfff5b5b4594498ffe43ed46641950018fdc52de48d0018fdc52de47d001176dff303646 else
                  0xffe2970ccaef92ffe43ed4664186ffd02c5182f87affde6a3a380666fffe583864ae62ffca57b754bd56ffefe11a2b0946fffbbc957468328)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0xffde6a3a38069cffde6a3a380698fff767ff65ea950018fdc52de48900540acbf6747d001176dff30369004c83e6bb9359003b0d06c890348 else
                0x1001176dff3039f001176dff3036a2) else
              (if s < 73 then
                0x10031fb8a5bc8910018fdc52de4850018fdc52de48100063a0b151e78ffed3c45e73a75003d43a7445f71000aa5391c4b55000aa5391c4b51003037f558894cffe90f73545130ffe90f7354512d0020190f839228c else
                (if s < 74 then
                  0x10018fdc52de496ffe2970ccaef8afffb94d1f8d386fff40decbdf2830018fdc52de477001176dff3035e6 else
                  0xffd9ff0c30d99cffe2970ccaef98ffe81bd97be494fff767ff65ea8cffe43ed4664188ffdd0e9b75347cfffe583864ae65000167c7a90958ffffc0000db7349))) else
            (if s < 78 then
              (if s < 76 then
                0x10018fdc52de4930018fdc52de4870018fdc52de47b0037099c2f4176ffde6a3a380666ffde6a3a380662ffde6a3a38065f002592bc3c3e530037099c2f412e9 else
                (if s < 77 then
                  0xffde6a3a38069cffe2970ccaef94ffde6a3a38068cfff5b5b4594488ffc410d647507d000fcf1857b165000167c7a90958ffffc0000db7348 else
                  0x10022edbfe6069a1)) else
              (if s < 79 then
                0xffbcd474700c9cffde6a3a380698ffd9ff0c30d994ffde6a3a38068cfffd3c9994258900141837a4757cfffe583864ae650026fa83e547590036c99c3cf8349 else
                (if s < 80 then
                  0x1001176dff3038f001176dff3036a2 else
                  0x10022edbfe606a01)))))))

theorem square9_valid : square9.valid = true := by decide +kernel

def square10 : Block where
  ops := [
    ⟨3862111102,[(true,3,2),(true,1,0)],112,true,true,true,(1,2)⟩,
    ⟨5884467004,[(false,3,2),(true,1,0)],113,true,true,true,(1,2)⟩,
    ⟨30883152805,[(false,3,2),(false,1,0)],123,true,true,true,(1,2)⟩,
    ⟨-4891902963,[(true,1,0)],3,false,true,true,(1,0)⟩,
    ⟨43968808987,[(true,3,1)],7,true,true,true,(1,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x1000e618f074a001 else
                0x1000e618f074a061) else
              (if s < 3 then
                0x1000ed7e1addc0d00007652a6920900007652a692043 else
                (if s < 4 then
                  0x1000e618f074a021 else
                  0x100007652a6920d000ed7e1addc0900007652a692043))) else
            (if s < 7 then
              (if s < 6 then
                0x1000e618f074a0e1 else
                0x10014797d90366d0014797d90363d0014efd036c80d00007652a69209000ed7e1addc045) else
              (if s < 8 then
                0x10014797d90366f0014797d90363f0014797d90360f000e618f074a0a4 else
                (if s < 9 then
                  0x10014797d9036710014797d9036410022db0c9780103 else
                  0x1000e618f074a361)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1000e618f074a3c1 else
                0x100111f0ab5c2430002bd7bae783f0002bd7bae783afffdb8d6f81a1efffdb8d6f81a1afffdb8d6f81a166) else
              (if s < 13 then
                0x1000e618f074a381 else
                (if s < 14 then
                  0x10002bd7bae784300111f0ab5c23f0002bd7bae783afffdb8d6f81a1efffdb8d6f81a1afffdb8d6f81a166 else
                  0x1000e618f074a441))) else
            (if s < 17 then
              (if s < 16 then
                0x10014797d90367f0014797d90364f0002bd7bae78430002bd7bae783f00111f0ab5c23b0012325488501efffdb8d6f81a1afffdb8d6f81a168 else
                0x10014797d9036810014797d903651000e618f074a410014797d9036204) else
              (if s < 18 then
                0x10014797d9036830014797d903653000e618f074a470014797d9036224 else
                (if s < 19 then
                  0x1000e618f074a6c1 else
                  0x1000e618f074a721))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10012eb70fcbe79000489e1f57475000489e1f574710001cc6646fc550001cc6646fc510001cc6646fc4cffff853d3f1630ffff853d3f162cffff853d3f16289 else
                0x1000e618f074a6e1) else
              (if s < 23 then
                0x1000489e1f574790012eb70fcbe75000489e1f574710001cc6646fc550001cc6646fc510001cc6646fc4cffff853d3f1630ffff853d3f162cffff853d3f16289 else
                (if s < 24 then
                  0x1000e618f074a7a1 else
                  0x10014797d903691000489e1f57479000489e1f574750012eb70fcbe710014797d9036610001cc6646fc550001cc6646fc510001cc6646fc4d0013febacf4c30ffff853d3f162cffff853d3f1628b))) else
            (if s < 27 then
              (if s < 26 then
                0x10014797d903693000e618f074a770014797d9036630014797d9036324 else
                0x10014797d903695000e618f074a7d0014797d9036650014797d9036344) else
              (if s < 28 then
                0x1000e618f074a121 else
                (if s < 29 then
                  0x1000e618f074a181 else
                  0xfffdb8d6f81a42fffdb8d6f81a3efffdb8d6f81a3b00111f0ab5c21f0002bd7bae781b0002bd7bae78166)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10014797d90366d0014797d90363d000e618f074a150014797d90360c4 else
                0x10014797d90366efffdb8d6f81a430012325488503efffdb8d6f81a3b0002bd7bae781f00111f0ab5c21b0002bd7bae78170014797d90360e8) else
              (if s < 33 then
                0x10014797d9036710014797d903641000e618f074a210014797d9036104 else
                (if s < 34 then
                  0xfffdb8d6f81a42fffdb8d6f81a3efffdb8d6f81a3b0002bd7bae781f0002bd7bae781b00111f0ab5c2166 else
                  0x1000e618f074a1c1))) else
            (if s < 37 then
              (if s < 36 then
                0x1000e618f074a221 else
                0x1000e618f074a481) else
              (if s < 38 then
                0x1000e618f074a4e1 else
                (if s < 39 then
                  0x10001cc6646fc790001cc6646fc750001cc6646fc710010a447f4d855000242b8ed8e51000242b8ed8e4d0001cc6646fc310001cc6646fc2d0001cc6646fc289 else
                  0x10014797d90367f0014797d90364f000e618f074a4b0014797d90361e4)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x10014797d9036810001cc6646fc790001cc6646fc750001cc6646fc71000242b8ed8e5500251dc5850e51000242b8ed8e4d0001cc6646fc310001cc6646fc2d0001cc6646fc290014797d903620b else
                0x10014797d903683000e618f074a570014797d9036530014797d9036224) else
              (if s < 43 then
                0x10001cc6646fc790001cc6646fc750001cc6646fc71000242b8ed8e55000242b8ed8e510010a447f4d84d0001cc6646fc310001cc6646fc2d0001cc6646fc289 else
                (if s < 44 then
                  0x1000e618f074a521 else
                  0x1000e618f074a581))) else
            (if s < 47 then
              (if s < 46 then
                0x1000e618f074a7e1 else
                0x1000e618f074a841) else
              (if s < 48 then
                0x100111f0ab5c28b0002bd7bae78870002bd7bae7882fffdb8d6f81a66fffdb8d6f81a62fffdb8d6f81a5e6 else
                (if s < 49 then
                  0x10014797d903691000e618f074a810014797d9036610014797d9036304 else
                  0x10014797d9036930002bd7bae788b00111f0ab5c2870002bd7bae7882fffdb8d6f81a6700123254885062fffdb8d6f81a5f0014797d9036328)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x10014797d903695000e618f074a8d0014797d9036650014797d9036344 else
                0x10002bd7bae788b0002bd7bae788700111f0ab5c282fffdb8d6f81a66fffdb8d6f81a62fffdb8d6f81a5e6) else
              (if s < 53 then
                0x1000e618f074a881 else
                (if s < 54 then
                  0x1000e618f074a8e1 else
                  0x10014797d90366d0014797d90363d000e618f074a250014797d90360c4))) else
            (if s < 57 then
              (if s < 56 then
                0x10014797d90366f0014797d90363f000e618f074a2b0014797d90360e4 else
                0xffff853d3f1678ffff853d3f16750013febacf4c710001cc6646fc550001cc6646fc510001cc6646fc4d0014797d9036410012eb70fcbe31000489e1f5742d000489e1f574290014797d903610b) else
              (if s < 58 then
                0x1000e618f074a261 else
                (if s < 59 then
                  0xffff853d3f1678ffff853d3f1674ffff853d3f16710001cc6646fc550001cc6646fc510001cc6646fc4d000489e1f574310012eb70fcbe2d000489e1f574289 else
                  0x1000e618f074a321))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffff853d3f1678ffff853d3f1674ffff853d3f16710001cc6646fc550001cc6646fc510001cc6646fc4d000489e1f57431000489e1f5742d0012eb70fcbe289 else
                0x1000e618f074a2e1) else
              (if s < 63 then
                0x1000e618f074a341 else
                (if s < 64 then
                  0x10014797d90367f000e618f074a5b0014797d90364f0014797d90361e4 else
                  0x10014797d903681000e618f074a610014797d9036510014797d9036204))) else
            (if s < 67 then
              (if s < 66 then
                0xfffdb8d6f81a8afffdb8d6f81a870012325488508300111f0ab5c2670002bd7bae78630002bd7bae785f0014797d9036530014797d9036228 else
                0x1000e618f074a5c1) else
              (if s < 68 then
                0xfffdb8d6f81a8afffdb8d6f81a86fffdb8d6f81a830002bd7bae786700111f0ab5c2630002bd7bae785e6 else
                (if s < 69 then
                  0x1000e618f074a681 else
                  0xfffdb8d6f81a8afffdb8d6f81a86fffdb8d6f81a830002bd7bae78670002bd7bae786300111f0ab5c25e6)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x1000e618f074a641 else
                0x1000e618f074a6a1) else
              (if s < 73 then
                0x10022db0c9780910014797d9036610014797d9036303 else
                (if s < 74 then
                  0x1000e618f074a970014797d9036930014797d9036630014797d9036324 else
                  0x1000ed7e1addc9d00007652a692990014efd036c8950014797d9036650014797d9036345))) else
            (if s < 78 then
              (if s < 76 then
                0x1000e618f074a921 else
                (if s < 77 then
                  0x100007652a6929d000ed7e1addc9900007652a692943 else
                  0x1000e618f074a9e1)) else
              (if s < 79 then
                0x100007652a6929d00007652a69299000ed7e1addc943 else
                (if s < 80 then
                  0x1000e618f074a9a1 else
                  0x1000e618f074aa01)))))))

theorem square10_valid : square10.valid = true := by decide +kernel

def square11 : Block where
  ops := [
    ⟨4420428158,[(true,3,2),(true,1,0)],115,true,true,true,(2,2)⟩,
    ⟨-742137061,[(false,3,2),(true,1,0)],116,true,true,true,(2,2)⟩,
    ⟨46632605709,[(false,3,2),(false,1,0)],124,true,true,true,(2,2)⟩,
    ⟨9947848915,[(false,2,1)],6,true,true,true,(1,2)⟩,
    ⟨30775716472,[(false,3,0)],10,true,true,true,(2,2)⟩,
    ⟨30080024758,[(true,3,0)],11,true,true,true,(2,2)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x10028adaac6b0001 else
                0x1000e54c054f0370015b70a301a070004a1e041a6023) else
              (if s < 3 then
                0x1001c5691d65c6d000e01d1816c3900155e91f6500cffffa787c6360900124b398948045 else
                (if s < 4 then
                  0x10004a1e041a613000e54c054f0070015b70a301a023 else
                  0x1000e54c054f03d0004a1e041a614ffffa787c6360d00155e91f65008ffffa787c636045))) else
            (if s < 7 then
              (if s < 6 then
                0x1001c5691d65c73000e01d1816c3f0004a1e041a6170015b70a301a0f000e01d1816c0a5 else
                0x10004a1e041a625000dfc481b260cffffa787c6360900155e91f650044) else
              (if s < 8 then
                0x1000e54c054f0430004a1e041a6270015b70a301a0a3 else
                (if s < 9 then
                  0x1001c5691d65c79000e01d1816c450004a1e041a6290023b8dbb186104 else
                  0x10015b70a301a37000e54c054f0130004a1e041a6063)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x1000e54c054f0490015b70a301a3d0004a1e041a6083 else
                0x1001c5691d65c7f000e01d1816c4b00155e91f65042ffffa787c6363effffa787c6363b000e01d1816c170004a1e041a60a7) else
              (if s < 13 then
                0x10015b70a301a390012f6a09696182 else
                (if s < 14 then
                  0x1000e54c054f04effffa787c6364300155e91f6503effffa787c6363b0004a1e041a61a5 else
                  0x1001c5691d65c85000e01d1816c510015b70a301a450012a3b1c3121c4))) else
            (if s < 17 then
              (if s < 16 then
                0xffffa787c63642ffffa787c6363f00155e91f6503b0004a1e041a62b000e54c054f01e5 else
                0x1000e54c054f0550015b70a301a410004a1e041a62c3) else
              (if s < 18 then
                0x1001c5691d65c8b000e01d1816c570015b70a301a470004a1e041a62f000e01d1816c225 else
                (if s < 19 then
                  0x10015b70a301a6d000e54c054f0250004a1e041a60c3 else
                  0x10015b70a301a73000e54c054f05b0004a1e041a60e3))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x1001c5691d65c9100176d86b94c790001b67c8932750001b67c893271000e01d1816c5d00020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d00020ef4c2fc3100020ef4c2fc2d001010c64468290004a1e041a610c else
                0x10015b70a301a6f000e54c054f02b0004a1e041a61e3) else
              (if s < 23 then
                0x10001b67c89327900176d86b94c750001b67c893271000e54c054f06100020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d00020ef4c2fc3100020ef4c2fc2d00020ef4c2fc290004a1e041a620b else
                (if s < 24 then
                  0x1001c5691d65c970015b70a301a7b000e01d1816c63000e01d1816c2f0004a1e041a6225 else
                  0x10001b67c8932790001b67c89327500176d86b94c7100020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d0015059559923100020ef4c2fc2d00020ef4c2fc289))) else
            (if s < 27 then
              (if s < 26 then
                0x10015b70a301a77000e54c054f0670004a1e041a6323 else
                0x1001c5691d65c9d0015b70a301a7d000e01d1816c690012a3b1c312344) else
              (if s < 28 then
                0x10004a1e041a6370015b70a301a13000e54c054f0023 else
                (if s < 29 then
                  0x1000e01d1816c6d0020f8721802390015b70a301a19000e01d1816c044 else
                  0x1000e54c054f06f0004a1e041a63b00155e91f6501effffa787c6361affffa787c636165)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10004a1e041a6490015b70a301a15000e54c054f0083 else
                0x1000e01d1816c730004a1e041a64b001c5691d65c3effffa787c6361f00155e91f6501affffa787c63617000e01d1816c0a7) else
              (if s < 33 then
                0x1000e54c054f0750004a1e041a64d0015b70a301a203 else
                (if s < 34 then
                  0x10004a1e041a65affffa787c6361effffa787c6361b00155e91f65017000e54c054f00e5 else
                  0x1000e01d1816c790004a1e041a65d001c5691d65c450015b70a301a1d000e01d1816c105))) else
            (if s < 37 then
              (if s < 36 then
                0x1000e54c054f07b0004a1e041a65f0015b70a301a223 else
                0x10015b70a301a490004a1e041a63d000e54c054f0143) else
              (if s < 38 then
                0x1000e01d1816c7f0015b70a301a4f001c5691d65c4b0004a1e041a63f000e01d1816c165 else
                (if s < 39 then
                  0x1000e54c054f08100020ef4c2fc7900020ef4c2fc7500020ef4c2fc7100176d86b94c550001b67c8932510001b67c89324d0004a1e041a64100020ef4c2fc3100020ef4c2fc2d00020ef4c2fc28b else
                  0x10004a1e041a64f0015b70a301a4b000e54c054f01a3)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1000e01d1816c8500020ef4c2fc7900020ef4c2fc7500020ef4c2fc710001b67c893255003865f8d14e510001b67c89324d00020ef4c2fc3100020ef4c2fc2d00020ef4c2fc29000e01d1816c1cb else
                0x1000e54c054f0870015b70a301a570004a1e041a6523) else
              (if s < 43 then
                0x100020ef4c2fc7900020ef4c2fc7500020ef4c2fc710004a1e041a6610001b67c8932550001b67c89325100176d86b94c4d00020ef4c2fc3100020ef4c2fc2d00020ef4c2fc29000e54c054f020b else
                (if s < 44 then
                  0x1000e01d1816c8b0004a1e041a663001c5691d65c570015b70a301a53000e01d1816c225 else
                  0x1000e54c054f08d0004a1e041a6650015b70a301a583))) else
            (if s < 47 then
              (if s < 46 then
                0x10015b70a301a7f0004a1e041a643000e54c054f0263 else
                0x1000e01d1816c910015b70a301a85001c5691d65c5d0004a1e041a645000e01d1816c285) else
              (if s < 48 then
                0x1000e54c054f09300155e91f6508affffa787c63686ffffa787c636830004a1e041a6465 else
                (if s < 49 then
                  0x10015b70a301a810004a1e041a655000e54c054f02c3 else
                  0x1000e01d1816c96ffffa787c6368b00155e91f65086ffffa787c63683001c5691d65c630004a1e041a657000e01d1816c2e7)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1000e54c054f0990015b70a301a8d0004a1e041a6583 else
                0xffffa787c6368affffa787c6368700155e91f650830004a1e041a667000e54c054f0325) else
              (if s < 53 then
                0x1000e01d1816c9d0015b70a301a890020f872180269000e01d1816c344 else
                (if s < 54 then
                  0x1000e54c054f09f0015b70a301a8f0004a1e041a66a3 else
                  0x10012a3b1c3126d000e01d1816c390015b70a301a25001c5691d65c044))) else
            (if s < 57 then
              (if s < 56 then
                0x10004a1e041a66f000e54c054f03b0015b70a301a2a3 else
                0x100020ef4c2fc7900020ef4c2fc750015059559927100020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d00176d86b94c310001b67c89322d0001b67c8932289) else
              (if s < 58 then
                0x10004a1e041a67f000e01d1816c73000e01d1816c3f0015b70a301a27001c5691d65c0a5 else
                (if s < 59 then
                  0x10004a1e041a68100020ef4c2fc7900020ef4c2fc7500020ef4c2fc7100020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d000e54c054f0410001b67c89323100176d86b94c2d0001b67c893228b else
                  0x10004a1e041a683000e54c054f0770015b70a301a323))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0x10004a1e041a691001010c644687900020ef4c2fc7500020ef4c2fc7100020ef4c2fc5500020ef4c2fc5100020ef4c2fc4d000e01d1816c450001b67c8932310001b67c89322d00176d86b94c29001c5691d65c10c else
                0x10004a1e041a693000e54c054f0470015b70a301a2e3) else
              (if s < 63 then
                0x10004a1e041a695000e54c054f07d0015b70a301a343 else
                (if s < 64 then
                  0x1000e01d1816c7f0004a1e041a6730015b70a301a5b000e01d1816c4b001c5691d65c165 else
                  0x10004a1e041a6750015b70a301a61000e54c054f04c3))) else
            (if s < 67 then
              (if s < 66 then
                0x1000e54c054f0830004a1e041a67700155e91f65066ffffa787c63662ffffa787c6365e5 else
                0x10012a3b1c312850015b70a301a5d000e01d1816c51001c5691d65c1c4) else
              (if s < 68 then
                0x10004a1e041a686ffffa787c6366700155e91f65062ffffa787c6365f000e54c054f0525 else
                (if s < 69 then
                  0x10012f6a09696890015b70a301a682 else
                  0x10004a1e041a697000e01d1816c8affffa787c63666ffffa787c6366300155e91f6505f000e01d1816c57001c5691d65c227)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x10004a1e041a6990015b70a301a65000e54c054f0583 else
                0x10004a1e041a69b000e54c054f08f0015b70a301a6a3) else
              (if s < 73 then
                0x10023b8dbb186910004a1e041a679000e01d1816c5d001c5691d65c284 else
                (if s < 74 then
                  0x10015b70a301a970004a1e041a67b000e54c054f05e3 else
                  0x100155e91f6509cffffa787c63699000dfc481b26950004a1e041a67c4))) else
            (if s < 78 then
              (if s < 76 then
                0x1000e01d1816c970015b70a301a930004a1e041a68b000e01d1816c63001c5691d65c2e5 else
                (if s < 77 then
                  0xffffa787c6369d00155e91f65098ffffa787c636950004a1e041a68d000e54c054f0645 else
                  0x10015b70a301a9f000e54c054f09b0004a1e041a68e3)) else
              (if s < 79 then
                0x100124b3989489cffffa787c6369900155e91f65095000e01d1816c69001c5691d65c345 else
                (if s < 80 then
                  0x10004a1e041a69f0015b70a301a9b000e54c054f06a3 else
                  0x10028adaac6b0a01)))))))

theorem square11_valid : square11.valid = true := by decide +kernel

def square12 : Block where
  ops := [
    ⟨-57827697497,[(false,1,2),(false,0,1),(true,0,3)],36,false,false,false,(0,0)⟩,
    ⟨54162866898,[(false,0,3),(false,0,1),(true,0,3)],24,false,false,false,(0,0)⟩,
    ⟨116554494840,[(false,0,1),(true,0,3),(false,0,3)],25,false,false,false,(0,0)⟩,
    ⟨2310266061,[(false,2,1),(false,1,0),(true,1,2)],64,false,true,true,(1,0)⟩,
    ⟨368297922,[(false,1,0),(true,1,2),(false,2,1)],65,false,true,true,(1,0)⟩,
    ⟨-33962010136,[(false,0,1),(false,0,2)],125,true,true,false,(0,0)⟩,
    ⟨21182266767,[(true,3,1)],5,true,true,false,(0,1)⟩,
    ⟨38483231456,[(false,2,0)],6,false,true,true,(2,0)⟩,
    ⟨44041623231,[(true,2,0)],7,false,true,true,(2,0)⟩]
  data s := stored (if s < 40 then
      (if s < 20 then
        (if s < 10 then
          (if s < 5 then
            (if s < 2 then
              (if s < 1 then
                0x100021af8b990001 else
                0x1000a0343dfa812fff817b4d9e8062) else
              (if s < 3 then
                0x1001a48bf92f16cfff289335ca749001b233073783d000c9c5bc2d2390011ae4a8e5c2500009fa7a48f190014822bad7e15002076e8b4c10d000c9c5bc2d209002dbae3332204a else
                (if s < 4 then
                  0xfff817b4d9e8130011eb8f05c006fff817b4d9e8023 else
                  0x1000c9c5bc2d26d000c9c5bc2d239000089b3dccd25000a8cf7bc7518fff817b4d9e815000089b3dccd0d000c9c5bc2d2047))) else
            (if s < 7 then
              (if s < 6 then
                0x1000dac63d01f6efff289335ca74b000c9c5bc2d2430027bf8c364a3f000c9c5bc2d23b00266dbab33e2affeab6dbfe5126fff817b4d9e81f0014981f75401b001b39243b3a0f0014822bad7e0ab else
                0x100319cabb1686d0009dd1f7b1e3d0027bf8c364a38fff8b75c7e7725000089b3dccd19000015f3c7c215001cdc163a780d000089b3dccd09002076e8b4c1049) else
              (if s < 8 then
                0x1001b23307378730009dd1f7b1e6f0025004fee963efff82da8a1aa2b00127542e28d1f00009fa7a48f1afff8a168b6b5170009dd1f7b1e0f001b39243b3a0a9 else
                (if s < 9 then
                  0x10027bf8c364a79000c9c5bc2d275002425df0e0f70fff289335ca74d001b23307378450025004fee9641001f251731b531000089b3dccd2cffeb408fdb1e290014981f754021000015f3c7c21d0054d1939f1010c else
                  0xfff817b4d9e807000a0343dfa8022)))) else
          (if s < 15 then
            (if s < 12 then
              (if s < 11 then
                0x10014981f754024fff82da8a1aa1900266dbab33e15000015f3c7c20cfff817b4d9e8090014822bad7e046 else
                0x10027bf8c364a7efff289335ca773000dac63d01f4f000c9c5bc2d24affeaa0e8368f2b00127542e28d270027bf8c364a1f000d260f9f9f1b001938b785a416fff8a168b6b50ea) else
              (if s < 13 then
                0x1000015f3c7c224fff82da8a1aa15000089b3dccd0d000a8cf7bc750900009fa7a48f045 else
                (if s < 14 then
                  0x1000c9c5bc2d27f000c9c5bc2d24b0014981f75402b00009fa7a48f27000089b3dccd1f0017dc73b02c1b000d260f9f9f1700009fa7a48f0f0014981f75400a9 else
                  0x1001b2330737880fff289335ca775000c9c5bc2d255001a48bf92f151000c9c5bc2d24d00009fa7a48f30fffd162b191c2d000089b3dccd29001350d9152221000015f3c7c210a))) else
            (if s < 17 then
              (if s < 16 then
                0x100319cabb1687f0009dd1f7b1e4f0027bf8c364a4afff8a168b6b5270009dd1f7b1e1f000089b3dccd1b0027bf8c364a1700127542e28d0efff817b4d9e80a9 else
                0x1001b23307378850009dd1f7b1e810025004fee96510014822bad7e30fff817b4d9e82d000015f3c7c22900304ada2e5c21001350d915221d0014981f7540109) else
              (if s < 18 then
                0x10027bf8c364a8b000c9c5bc2d28700319cabb16882fff289335ca777001b2330737857001789834b3d53000a0343dfa832ffeaa0e8368f2f00402380620e229 else
                (if s < 19 then
                  0xfff289335ca76cfff289335ca7390014ae133d0225000015f3c7c2190014981f754014fff8b75c7e770d000089b3dccd090011ae4a8e5c048 else
                  0xfff289335ca772fff289335ca73f000015f3c7c22afff8a168b6b51f00009fa7a48f1b00127542e28d16ffeab6dbfe510a7))))) else
        (if s < 30 then
          (if s < 25 then
            (if s < 22 then
              (if s < 21 then
                0x10027bf8c364a90ffe51266b94e79001b2330737861000c9c5bc2d25cfff289335ca754fff289335ca7450013001c116831000d260f9f9f2d002c37ae44fe29000015f3c7c221000089b3dccd1cffeb408fdb1e10c else
                0xfff289335ca77efff289335ca74b0014822bad7e2b000015f3c7c2270014981f75401affeaa0e8368f16fff82da8a1aa0f00266dbab33e0a8) else
              (if s < 23 then
                0x1000c9c5bc2d290fff289335ca785000c9c5bc2d25cfff289335ca751000d260f9f9f28fff817b4d9e820fffd162b191c1d000089b3dccd108 else
                (if s < 24 then
                  0x1001b2330737892fff289335ca78afff289335ca77b000c9c5bc2d2670027bf8c364a63000c9c5bc2d25effe51266b94e570005c418aa07330011eb8f05c02effeaa0e8368f22a else
                  0x1002425df0e0f910009dd1f7b1e61001a48bf92f15d001e5f4b289c310013001c1168290014822bad7e2100009fa7a48f1d001f251731b5108))) else
            (if s < 27 then
              (if s < 26 then
                0x1000dac63d01f970009dd1f7b1e93001789834b3d630009dd1f7b1e330005c418aa072f000a0343dfa8226 else
                0x1001a48bf92f19d000c9c5bc2d29900319cabb16894fff289335ca77d000dac63d01f690025004fee9664fff289335ca759002750dfd4ec348) else
              (if s < 28 then
                0x100021af8b990361 else
                (if s < 29 then
                  0x1000dac63d01f6cfffc8c773c4f4900133ae54d603cfff289335ca7250027bf8c364a0d000c9c5bc2d209000c9c5bc2d2047 else
                  0x1000c9c5bc2d273001f251731b55b00009fa7a48f4f0014822bad7e4afff8b75c7e7743000c9c5bc2d23f0014822bad7e3b000c9c5bc2d20a8)))) else
          (if s < 35 then
            (if s < 32 then
              (if s < 31 then
                0x10025004fee966cfff817b4d9e849001bc8ae80de3d00133ae54d60390009dd1f7b1e0d001b23307378046 else
                0x10027bf8c364a73001789834b3d6f000089b3dccd5b000a8cf7bc754effeaa0e8368f4b000d260f9f9f4300595c37e7b23f000c9c5bc2d23afff289335ca7270025004fee960f0027bf8c364a0ab) else
              (if s < 33 then
                0x1001b23307378790009dd1f7b1e7100266dbab33e60fff82da8a1aa5cfff817b4d9e8550014981f754051001b39243b3a45001e5f4b289c410025004fee96109 else
                (if s < 34 then
                  0x1000c9c5bc2d272fff8b75c7e775b000089b3dccd4f000015f3c7c24b0012fef6bf5a43000d260f9f9f3efff8b75c7e773b000c9c5bc2d20a8 else
                  0x1000c9c5bc2d279000c9c5bc2d275001a48bf92f170fff82da8a1aa6100127542e28d5500009fa7a48f50ffeb2a9c135c4d001b39243b3a40fff289335ca729001b2330737810a))) else
            (if s < 37 then
              (if s < 36 then
                0x1001f251731b567000089b3dccd62fff8b75c7e775f0014981f754057000015f3c7c2530014ae133d02466 else
                0xfff289335ca76cfff817b4d9e83cfffc8c773c4f38fff289335ca7044) else
              (if s < 38 then
                0x1001b233073787effe51266b94e730014981f75405b0005da0c71c94f00266dbab33e4b000015f3c7c242ffeaa0e8368f3f0014822bad7e3afff289335ca72b0027bf8c364a1f000c9c5bc2d21b000c9c5bc2d216fff289335ca70ad else
                (if s < 39 then
                  0x1000c9c5bc2d284fff289335ca778fff817b4d9e86100127542e28d5d000d260f9f9f50ffeb2a9c135c45000c9c5bc2d21cfff289335ca7108 else
                  0x1001789834b3d7f000015f3c7c25b0009dd1f7b1e4f0005da0c71c94b000089b3dccd43000a8cf7bc753f00009fa7a48f3b0009dd1f7b1e1f000dac63d01f169)))))) else
      (if s < 60 then
        (if s < 50 then
          (if s < 45 then
            (if s < 42 then
              (if s < 41 then
                0x1001a48bf92f1850025004fee9680fff289335ca7750014981f75406100009fa7a48f5d000d260f9f9f5500564b12512c51000d260f9f9f4d00009fa7a48f450014981f754040fff289335ca72d0025004fee9621001a48bf92f11cd else
                0x1000dac63d01f8b0009dd1f7b1e8300009fa7a48f67000a8cf7bc7563000089b3dccd5f0005da0c71c9570009dd1f7b1e53000015f3c7c247001789834b3d229) else
              (if s < 43 then
                0xfff289335ca791000c9c5bc2d284ffeb2a9c135c5d000d260f9f9f5100127542e28d44fff817b4d9e840fff289335ca729000c9c5bc2d21c8 else
                (if s < 44 then
                  0xfff289335ca797000c9c5bc2d28b000c9c5bc2d2870027bf8c364a82fff289335ca7770014822bad7e66ffeaa0e8368f63000015f3c7c25f00266dbab33e570005da0c71c9530014981f754046ffe51266b94e2f001b2330737822d else
                  0xfff289335ca79cfffc8c773c4f68fff817b4d9e864fff289335ca7344))) else
            (if s < 47 then
              (if s < 46 then
                0x10014ae133d025b000015f3c7c24f0014981f75404afff8b75c7e7743000089b3dccd3f001f251731b53a6 else
                0x1001b2330737890fff289335ca779001b39243b3a60ffeb2a9c135c5500009fa7a48f5100127542e28d4cfff82da8a1aa41001a48bf92f131000c9c5bc2d22d000c9c5bc2d228a) else
              (if s < 48 then
                0x1000c9c5bc2d296fff8b75c7e7767000d260f9f9f630012fef6bf5a5f000015f3c7c257000089b3dccd52fff8b75c7e7747000c9c5bc2d22e8 else
                (if s < 49 then
                  0x10025004fee9691001e5f4b289c61001b39243b3a5d0014981f754050fff817b4d9e84cfff82da8a1aa4500266dbab33e410009dd1f7b1e31001b23307378289 else
                  0x10027bf8c364a970025004fee9692fff289335ca77b000c9c5bc2d26700595c37e7b263000d260f9f9f5effeaa0e8368f57000a8cf7bc7553000089b3dccd47001789834b3d330027bf8c364a2eb)))) else
          (if s < 55 then
            (if s < 52 then
              (if s < 51 then
                0x1001b233073789d0009dd1f7b1e9500133ae54d6069001bc8ae80de64fff817b4d9e8590025004fee96346 else
                0x1000c9c5bc2d2970014822bad7e67000c9c5bc2d262fff8b75c7e775f0014822bad7e5700009fa7a48f53001f251731b547000c9c5bc2d22e8) else
              (if s < 53 then
                0x1000c9c5bc2d29d000c9c5bc2d2990027bf8c364a94fff289335ca77d00133ae54d6064fffc8c773c4f59000dac63d01f347 else
                (if s < 54 then
                  0x100021af8b9906a1 else
                  0x1002750dfd4ec6cfff289335ca7490025004fee963d000dac63d01f38fff289335ca72500319cabb1680d000c9c5bc2d209001a48bf92f1048))) else
            (if s < 57 then
              (if s < 56 then
                0x1000a0343dfa87f0005c418aa07730009dd1f7b1e6f001789834b3d3f0009dd1f7b1e0f000dac63d01f0a6 else
                0x1001f251731b59100009fa7a48f850014822bad7e810013001c116879001e5f4b289c71001a48bf92f1450009dd1f7b1e41002425df0e0f108) else
              (if s < 58 then
                0xffeaa0e8368f7f0011eb8f05c0730005c418aa076effe51266b94e4b000c9c5bc2d2430027bf8c364a3f000c9c5bc2d23afff289335ca726fff289335ca717001b233073780ea else
                (if s < 59 then
                  0x1000089b3dccd90fffd162b191c84fff817b4d9e881000d260f9f9f78fff289335ca751000c9c5bc2d244fff289335ca71d000c9c5bc2d2108 else
                  0x100266dbab33e96fff82da8a1aa92ffeaa0e8368f8b0014981f754087000015f3c7c27b0014822bad7e76fff289335ca756fff289335ca7228))))) else
        (if s < 70 then
          (if s < 65 then
            (if s < 62 then
              (if s < 61 then
                0xffeb408fdb1e91000089b3dccd85000015f3c7c281002c37ae44fe79000d260f9f9f750013001c116870fff289335ca75cfff289335ca74d000c9c5bc2d245001b2330737840ffe51266b94e290027bf8c364a10c else
                0xffeab6dbfe519700127542e28d8b00009fa7a48f86fff8a168b6b583000015f3c7c276fff289335ca762fff289335ca72e7) else
              (if s < 63 then
                0x10011ae4a8e5c9d000089b3dccd98fff8b75c7e77950014981f75408d000015f3c7c2890014ae133d027cfff289335ca768fff289335ca7348 else
                (if s < 64 then
                  0x100402380620e7effeaa0e8368f73000a0343dfa86f001789834b3d4f001b233073784afff289335ca72b00319cabb1681f000c9c5bc2d21b0027bf8c364a169 else
                  0x10014981f754091001350d915228500304ada2e5c81000015f3c7c278fff817b4d9e8750014822bad7e710025004fee96510009dd1f7b1e21001b233073781c9))) else
            (if s < 67 then
              (if s < 66 then
                0xfff817b4d9e89700127542e28d930027bf8c364a8b000089b3dccd870009dd1f7b1e82fff8a168b6b57b0027bf8c364a570009dd1f7b1e5300319cabb168229 else
                0x1000015f3c7c291001350d9152281000089b3dccd78fffd162b191c7500009fa7a48f71000c9c5bc2d255001a48bf92f151000c9c5bc2d24cfff289335ca72d001b2330737820a) else
              (if s < 68 then
                0x10014981f75409700009fa7a48f93000d260f9f9f8b0017dc73b02c87000089b3dccd8300009fa7a48f7b0014981f754077000c9c5bc2d257000c9c5bc2d2229 else
                (if s < 69 then
                  0x100009fa7a48f9d000a8cf7bc7599000089b3dccd94fff82da8a1aa8d000015f3c7c27c5 else
                  0xfff8a168b6b593001938b785a48b000d260f9f9f870027bf8c364a8300127542e28d7affeaa0e8368f77000c9c5bc2d257000dac63d01f52fff289335ca72f0027bf8c364a22a)))) else
          (if s < 75 then
            (if s < 72 then
              (if s < 71 then
                0x10014822bad7e9cfff817b4d9e899000015f3c7c29500266dbab33e8cfff82da8a1aa890014981f75407c6 else
                0x1000a0343dfa89efff817b4d9e89a2) else
              (if s < 73 then
                0x10054d1939f1091000015f3c7c2850014981f754080ffeb408fdb1e79000089b3dccd75001f251731b5710025004fee9661001b233073785cfff289335ca755002425df0e0f31000c9c5bc2d22d0027bf8c364a28c else
                (if s < 74 then
                  0x1001b39243b3a970009dd1f7b1e92fff8a168b6b58b00009fa7a48f8700127542e28d82fff82da8a1aa770025004fee96630009dd1f7b1e33001b233073782e9 else
                  0x1002076e8b4c19d000089b3dccd99001cdc163a7895000015f3c7c28d000089b3dccd88fff8b75c7e777d0027bf8c364a690009dd1f7b1e6500319cabb168349))) else
            (if s < 78 then
              (if s < 76 then
                0x10014822bad7e97001b39243b3a930014981f754086fff817b4d9e882ffeab6dbfe517b00266dbab33e77000c9c5bc2d2670027bf8c364a63000c9c5bc2d25efff289335ca757000dac63d01f32b else
                (if s < 77 then
                  0x1000c9c5bc2d29d000089b3dccd94fff817b4d9e88d000a8cf7bc7589000089b3dccd7d000c9c5bc2d269000c9c5bc2d2347 else
                  0xfff817b4d9e89f0011eb8f05c09afff817b4d9e88e3)) else
              (if s < 79 then
                0x1002dbae333229d000c9c5bc2d299002076e8b4c1950014822bad7e8d00009fa7a48f890011ae4a8e5c7d000c9c5bc2d269001b2330737864fff289335ca759001a48bf92f134a else
                (if s < 80 then
                  0xfff817b4d9e89b000a0343dfa88e2 else
                  0x100021af8b990a01)))))))

theorem square12_valid : square12.valid = true := by decide +kernel

end Nematic.Tile.Catalog
