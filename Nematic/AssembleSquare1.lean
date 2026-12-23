module

public import Nematic.AtlasSquare
public import Nematic.FastRows

/-!
# Reconstruction of the square rows 108 through 215
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble108 : Code.test atlas 8 (frame.build tiles) book 108 1 = true :=
  by decide +kernel
theorem assemble109 : Code.test atlas 8 (frame.build tiles) book 109 1 = true :=
  by decide +kernel
theorem assemble110 : Code.test atlas 8 (frame.build tiles) book 110 1 = true :=
  by decide +kernel
theorem assemble111 : Code.test atlas 8 (frame.build tiles) book 111 1 = true :=
  by decide +kernel
theorem assemble112 : Code.test atlas 8 (frame.build tiles) book 112 1 = true :=
  by decide +kernel
theorem assemble113 : Code.test atlas 8 (frame.build tiles) book 113 1 = true :=
  by decide +kernel
theorem assemble114 : Code.test atlas 8 (frame.build tiles) book 114 1 = true :=
  by decide +kernel
theorem assemble115 : Code.test atlas 8 (frame.build tiles) book 115 1 = true :=
  by decide +kernel
theorem assemble116 : Code.test atlas 8 (frame.build tiles) book 116 1 = true :=
  by decide +kernel
theorem assemble117 : Code.test atlas 8 (frame.build tiles) book 117 1 = true :=
  by decide +kernel
theorem assemble118 : Code.test atlas 8 (frame.build tiles) book 118 1 = true :=
  by decide +kernel
theorem assemble119 : Code.test atlas 8 (frame.build tiles) book 119 1 = true :=
  by decide +kernel
theorem assemble120 : Code.test atlas 8 (frame.build tiles) book 120 1 = true :=
  by decide +kernel
theorem assemble121 : Code.test atlas 8 (frame.build tiles) book 121 1 = true :=
  by decide +kernel
theorem assemble122 : Code.test atlas 8 (frame.build tiles) book 122 1 = true :=
  by decide +kernel
theorem assemble123 : Code.test atlas 8 (frame.build tiles) book 123 1 = true :=
  by decide +kernel
theorem assemble124 : Code.test atlas 8 (frame.build tiles) book 124 1 = true :=
  by decide +kernel
theorem assemble125 : Code.test atlas 8 (frame.build tiles) book 125 1 = true :=
  by decide +kernel
theorem assemble126 : Code.test atlas 8 (frame.build tiles) book 126 1 = true :=
  by decide +kernel
theorem assemble127 : Code.test atlas 8 (frame.build tiles) book 127 1 = true :=
  by decide +kernel
theorem assemble128 : Code.test atlas 8 (frame.build tiles) book 128 1 = true :=
  by decide +kernel
theorem assemble129 : Code.test atlas 8 (frame.build tiles) book 129 1 = true :=
  by decide +kernel
theorem assemble130 : Code.test atlas 8 (frame.build tiles) book 130 1 = true :=
  by decide +kernel
theorem assemble131 : Code.test atlas 8 (frame.build tiles) book 131 1 = true :=
  by decide +kernel
theorem assemble132 : Code.test atlas 8 (frame.build tiles) book 132 1 = true :=
  by decide +kernel
theorem assemble133 : Code.test atlas 8 (frame.build tiles) book 133 1 = true :=
  by decide +kernel
theorem assemble134 : Code.test atlas 8 (frame.build tiles) book 134 1 = true :=
  by decide +kernel
theorem assemble135 : Code.test atlas 8 (frame.build tiles) book 135 1 = true :=
  by decide +kernel
theorem assemble136 : Code.test atlas 8 (frame.build tiles) book 136 1 = true :=
  by decide +kernel
theorem assemble137 : Code.test atlas 8 (frame.build tiles) book 137 1 = true :=
  by decide +kernel
theorem assemble138 : Code.test atlas 8 (frame.build tiles) book 138 1 = true :=
  by decide +kernel
theorem assemble139 : Code.test atlas 8 (frame.build tiles) book 139 1 = true :=
  by decide +kernel
theorem assemble140 : Code.test atlas 8 (frame.build tiles) book 140 1 = true :=
  by decide +kernel
theorem assemble141 : Code.test atlas 8 (frame.build tiles) book 141 1 = true :=
  by decide +kernel
theorem assemble142 : Code.test atlas 8 (frame.build tiles) book 142 1 = true :=
  by decide +kernel
theorem assemble143 : Code.test atlas 8 (frame.build tiles) book 143 1 = true :=
  by decide +kernel
theorem assemble144 : Code.test atlas 8 (frame.build tiles) book 144 1 = true :=
  by decide +kernel
theorem assemble145 : Code.test atlas 8 (frame.build tiles) book 145 1 = true :=
  by decide +kernel
theorem assemble146 : Code.test atlas 8 (frame.build tiles) book 146 1 = true :=
  by decide +kernel
theorem assemble147 : Code.test atlas 8 (frame.build tiles) book 147 1 = true :=
  by decide +kernel
theorem assemble148 : Code.test atlas 8 (frame.build tiles) book 148 1 = true :=
  by decide +kernel
theorem assemble149 : Code.test atlas 8 (frame.build tiles) book 149 1 = true :=
  by decide +kernel
theorem assemble150 : Code.test atlas 8 (frame.build tiles) book 150 1 = true :=
  by decide +kernel
theorem assemble151 : Code.test atlas 8 (frame.build tiles) book 151 1 = true :=
  by decide +kernel
theorem assemble152 : Code.test atlas 8 (frame.build tiles) book 152 1 = true :=
  by decide +kernel
theorem assemble153 : Code.test atlas 8 (frame.build tiles) book 153 1 = true :=
  by decide +kernel
theorem assemble154 : Code.test atlas 8 (frame.build tiles) book 154 1 = true :=
  by decide +kernel
theorem assemble155 : Code.test atlas 8 (frame.build tiles) book 155 1 = true :=
  by decide +kernel
theorem assemble156 : Code.test atlas 8 (frame.build tiles) book 156 1 = true :=
  by decide +kernel
theorem assemble157 : Code.test atlas 8 (frame.build tiles) book 157 1 = true :=
  by decide +kernel
theorem assemble158 : Code.test atlas 8 (frame.build tiles) book 158 1 = true :=
  by decide +kernel
theorem assemble159 : Code.test atlas 8 (frame.build tiles) book 159 1 = true :=
  by decide +kernel
theorem assemble160 : Code.test atlas 8 (frame.build tiles) book 160 1 = true :=
  by decide +kernel
theorem assemble161 : Code.test atlas 8 (frame.build tiles) book 161 1 = true :=
  by decide +kernel
theorem assemble162 : Code.test atlas 8 (frame.build tiles) book 162 1 = true :=
  by decide +kernel
theorem assemble163 : Code.test atlas 8 (frame.build tiles) book 163 1 = true :=
  by decide +kernel
theorem assemble164 : Code.test atlas 8 (frame.build tiles) book 164 1 = true :=
  by decide +kernel
theorem assemble165 : Code.test atlas 8 (frame.build tiles) book 165 1 = true :=
  by decide +kernel
theorem assemble166 : Code.test atlas 8 (frame.build tiles) book 166 1 = true :=
  by decide +kernel
theorem assemble167 : Code.test atlas 8 (frame.build tiles) book 167 1 = true :=
  by decide +kernel
theorem assemble168 : Code.test atlas 8 (frame.build tiles) book 168 1 = true :=
  by decide +kernel
theorem assemble169 : Code.test atlas 8 (frame.build tiles) book 169 1 = true :=
  by decide +kernel
theorem assemble170 : Code.test atlas 8 (frame.build tiles) book 170 1 = true :=
  by decide +kernel
theorem assemble171 : Code.test atlas 8 (frame.build tiles) book 171 1 = true :=
  by decide +kernel
theorem assemble172 : Code.test atlas 8 (frame.build tiles) book 172 1 = true :=
  by decide +kernel
theorem assemble173 : Code.test atlas 8 (frame.build tiles) book 173 1 = true :=
  by decide +kernel
theorem assemble174 : Code.test atlas 8 (frame.build tiles) book 174 1 = true :=
  by decide +kernel
theorem assemble175 : Code.test atlas 8 (frame.build tiles) book 175 1 = true :=
  by decide +kernel
theorem assemble176 : Code.test atlas 8 (frame.build tiles) book 176 1 = true :=
  by decide +kernel
theorem assemble177 : Code.test atlas 8 (frame.build tiles) book 177 1 = true :=
  by decide +kernel
theorem assemble178 : Code.test atlas 8 (frame.build tiles) book 178 1 = true :=
  by decide +kernel
theorem assemble179 : Code.test atlas 8 (frame.build tiles) book 179 1 = true :=
  by decide +kernel
theorem assemble180 : Code.test atlas 8 (frame.build tiles) book 180 1 = true :=
  by decide +kernel
theorem assemble181 : Code.test atlas 8 (frame.build tiles) book 181 1 = true :=
  by decide +kernel
theorem assemble182 : Code.test atlas 8 (frame.build tiles) book 182 1 = true :=
  by decide +kernel
theorem assemble183 : Code.test atlas 8 (frame.build tiles) book 183 1 = true :=
  by decide +kernel
theorem assemble184 : Code.test atlas 8 (frame.build tiles) book 184 1 = true :=
  by decide +kernel
theorem assemble185 : Code.test atlas 8 (frame.build tiles) book 185 1 = true :=
  by decide +kernel
theorem assemble186 : Code.test atlas 8 (frame.build tiles) book 186 1 = true :=
  by decide +kernel
theorem assemble187 : Code.test atlas 8 (frame.build tiles) book 187 1 = true :=
  by decide +kernel
theorem assemble188 : Code.test atlas 8 (frame.build tiles) book 188 1 = true :=
  by decide +kernel
theorem assemble189 : Code.test atlas 8 (frame.build tiles) book 189 1 = true :=
  by decide +kernel
theorem assemble190 : Code.test atlas 8 (frame.build tiles) book 190 1 = true :=
  by decide +kernel
theorem assemble191 : Code.test atlas 8 (frame.build tiles) book 191 1 = true :=
  by decide +kernel
theorem assemble192 : Code.test atlas 8 (frame.build tiles) book 192 1 = true :=
  by decide +kernel
theorem assemble193 : Code.test atlas 8 (frame.build tiles) book 193 1 = true :=
  by decide +kernel
theorem assemble194 : Code.test atlas 8 (frame.build tiles) book 194 1 = true :=
  by decide +kernel
theorem assemble195 : Code.test atlas 8 (frame.build tiles) book 195 1 = true :=
  by decide +kernel
theorem assemble196 : Code.test atlas 8 (frame.build tiles) book 196 1 = true :=
  by decide +kernel
theorem assemble197 : Code.test atlas 8 (frame.build tiles) book 197 1 = true :=
  by decide +kernel
theorem assemble198 : Code.test atlas 8 (frame.build tiles) book 198 1 = true :=
  by decide +kernel
theorem assemble199 : Code.test atlas 8 (frame.build tiles) book 199 1 = true :=
  by decide +kernel
theorem assemble200 : Code.test atlas 8 (frame.build tiles) book 200 1 = true :=
  by decide +kernel
theorem assemble201 : Code.test atlas 8 (frame.build tiles) book 201 1 = true :=
  by decide +kernel
theorem assemble202 : Code.test atlas 8 (frame.build tiles) book 202 1 = true :=
  by decide +kernel
theorem assemble203 : Code.test atlas 8 (frame.build tiles) book 203 1 = true :=
  by decide +kernel
theorem assemble204 : Code.test atlas 8 (frame.build tiles) book 204 1 = true :=
  by decide +kernel
theorem assemble205 : Code.test atlas 8 (frame.build tiles) book 205 1 = true :=
  by decide +kernel
theorem assemble206 : Code.test atlas 8 (frame.build tiles) book 206 1 = true :=
  by decide +kernel
theorem assemble207 : Code.test atlas 8 (frame.build tiles) book 207 1 = true :=
  by decide +kernel
theorem assemble208 : Code.test atlas 8 (frame.build tiles) book 208 1 = true :=
  by decide +kernel
theorem assemble209 : Code.test atlas 8 (frame.build tiles) book 209 1 = true :=
  by decide +kernel
theorem assemble210 : Code.test atlas 8 (frame.build tiles) book 210 1 = true :=
  by decide +kernel
theorem assemble211 : Code.test atlas 8 (frame.build tiles) book 211 1 = true :=
  by decide +kernel
theorem assemble212 : Code.test atlas 8 (frame.build tiles) book 212 1 = true :=
  by decide +kernel
theorem assemble213 : Code.test atlas 8 (frame.build tiles) book 213 1 = true :=
  by decide +kernel
theorem assemble214 : Code.test atlas 8 (frame.build tiles) book 214 1 = true :=
  by decide +kernel
theorem assemble215 : Code.test atlas 8 (frame.build tiles) book 215 1 = true :=
  by decide +kernel

theorem block1 : Code.Part atlas 8 (frame.build tiles) book 108 216 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble108) (Code.parts
    (Code.certify assemble109)
    (Code.certify assemble110))) (Code.parts
    (Code.certify assemble111) (Code.parts
    (Code.certify assemble112)
    (Code.certify assemble113)))) (Code.parts (Code.parts
    (Code.certify assemble114) (Code.parts
    (Code.certify assemble115)
    (Code.certify assemble116))) (Code.parts (Code.parts
    (Code.certify assemble117)
    (Code.certify assemble118)) (Code.parts
    (Code.certify assemble119)
    (Code.certify assemble120))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble121) (Code.parts
    (Code.certify assemble122)
    (Code.certify assemble123))) (Code.parts (Code.parts
    (Code.certify assemble124)
    (Code.certify assemble125)) (Code.parts
    (Code.certify assemble126)
    (Code.certify assemble127)))) (Code.parts (Code.parts
    (Code.certify assemble128) (Code.parts
    (Code.certify assemble129)
    (Code.certify assemble130))) (Code.parts (Code.parts
    (Code.certify assemble131)
    (Code.certify assemble132)) (Code.parts
    (Code.certify assemble133)
    (Code.certify assemble134)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble135) (Code.parts
    (Code.certify assemble136)
    (Code.certify assemble137))) (Code.parts
    (Code.certify assemble138) (Code.parts
    (Code.certify assemble139)
    (Code.certify assemble140)))) (Code.parts (Code.parts
    (Code.certify assemble141) (Code.parts
    (Code.certify assemble142)
    (Code.certify assemble143))) (Code.parts (Code.parts
    (Code.certify assemble144)
    (Code.certify assemble145)) (Code.parts
    (Code.certify assemble146)
    (Code.certify assemble147))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble148) (Code.parts
    (Code.certify assemble149)
    (Code.certify assemble150))) (Code.parts (Code.parts
    (Code.certify assemble151)
    (Code.certify assemble152)) (Code.parts
    (Code.certify assemble153)
    (Code.certify assemble154)))) (Code.parts (Code.parts
    (Code.certify assemble155) (Code.parts
    (Code.certify assemble156)
    (Code.certify assemble157))) (Code.parts (Code.parts
    (Code.certify assemble158)
    (Code.certify assemble159)) (Code.parts
    (Code.certify assemble160)
    (Code.certify assemble161))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble162) (Code.parts
    (Code.certify assemble163)
    (Code.certify assemble164))) (Code.parts
    (Code.certify assemble165) (Code.parts
    (Code.certify assemble166)
    (Code.certify assemble167)))) (Code.parts (Code.parts
    (Code.certify assemble168) (Code.parts
    (Code.certify assemble169)
    (Code.certify assemble170))) (Code.parts (Code.parts
    (Code.certify assemble171)
    (Code.certify assemble172)) (Code.parts
    (Code.certify assemble173)
    (Code.certify assemble174))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble175) (Code.parts
    (Code.certify assemble176)
    (Code.certify assemble177))) (Code.parts (Code.parts
    (Code.certify assemble178)
    (Code.certify assemble179)) (Code.parts
    (Code.certify assemble180)
    (Code.certify assemble181)))) (Code.parts (Code.parts
    (Code.certify assemble182) (Code.parts
    (Code.certify assemble183)
    (Code.certify assemble184))) (Code.parts (Code.parts
    (Code.certify assemble185)
    (Code.certify assemble186)) (Code.parts
    (Code.certify assemble187)
    (Code.certify assemble188)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble189) (Code.parts
    (Code.certify assemble190)
    (Code.certify assemble191))) (Code.parts
    (Code.certify assemble192) (Code.parts
    (Code.certify assemble193)
    (Code.certify assemble194)))) (Code.parts (Code.parts
    (Code.certify assemble195) (Code.parts
    (Code.certify assemble196)
    (Code.certify assemble197))) (Code.parts (Code.parts
    (Code.certify assemble198)
    (Code.certify assemble199)) (Code.parts
    (Code.certify assemble200)
    (Code.certify assemble201))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble202) (Code.parts
    (Code.certify assemble203)
    (Code.certify assemble204))) (Code.parts (Code.parts
    (Code.certify assemble205)
    (Code.certify assemble206)) (Code.parts
    (Code.certify assemble207)
    (Code.certify assemble208)))) (Code.parts (Code.parts
    (Code.certify assemble209) (Code.parts
    (Code.certify assemble210)
    (Code.certify assemble211))) (Code.parts (Code.parts
    (Code.certify assemble212)
    (Code.certify assemble213)) (Code.parts
    (Code.certify assemble214)
    (Code.certify assemble215))))))))

end Tile.Patches.Square
end Nematic
