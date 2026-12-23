module

public import Nematic.AtlasFork
public import Nematic.FastRows

/-!
# Reconstruction of the fork rows 151 through 301
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Fork
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble151 : Code.test atlas 8 (frame.build tiles) book 151 2 = true :=
  by decide +kernel
theorem assemble153 : Code.test atlas 8 (frame.build tiles) book 153 2 = true :=
  by decide +kernel
theorem assemble155 : Code.test atlas 8 (frame.build tiles) book 155 2 = true :=
  by decide +kernel
theorem assemble157 : Code.test atlas 8 (frame.build tiles) book 157 2 = true :=
  by decide +kernel
theorem assemble159 : Code.test atlas 8 (frame.build tiles) book 159 2 = true :=
  by decide +kernel
theorem assemble161 : Code.test atlas 8 (frame.build tiles) book 161 2 = true :=
  by decide +kernel
theorem assemble163 : Code.test atlas 8 (frame.build tiles) book 163 2 = true :=
  by decide +kernel
theorem assemble165 : Code.test atlas 8 (frame.build tiles) book 165 2 = true :=
  by decide +kernel
theorem assemble167 : Code.test atlas 8 (frame.build tiles) book 167 2 = true :=
  by decide +kernel
theorem assemble169 : Code.test atlas 8 (frame.build tiles) book 169 2 = true :=
  by decide +kernel
theorem assemble171 : Code.test atlas 8 (frame.build tiles) book 171 2 = true :=
  by decide +kernel
theorem assemble173 : Code.test atlas 8 (frame.build tiles) book 173 2 = true :=
  by decide +kernel
theorem assemble175 : Code.test atlas 8 (frame.build tiles) book 175 2 = true :=
  by decide +kernel
theorem assemble177 : Code.test atlas 8 (frame.build tiles) book 177 2 = true :=
  by decide +kernel
theorem assemble179 : Code.test atlas 8 (frame.build tiles) book 179 2 = true :=
  by decide +kernel
theorem assemble181 : Code.test atlas 8 (frame.build tiles) book 181 2 = true :=
  by decide +kernel
theorem assemble183 : Code.test atlas 8 (frame.build tiles) book 183 2 = true :=
  by decide +kernel
theorem assemble185 : Code.test atlas 8 (frame.build tiles) book 185 2 = true :=
  by decide +kernel
theorem assemble187 : Code.test atlas 8 (frame.build tiles) book 187 2 = true :=
  by decide +kernel
theorem assemble189 : Code.test atlas 8 (frame.build tiles) book 189 2 = true :=
  by decide +kernel
theorem assemble191 : Code.test atlas 8 (frame.build tiles) book 191 2 = true :=
  by decide +kernel
theorem assemble193 : Code.test atlas 8 (frame.build tiles) book 193 2 = true :=
  by decide +kernel
theorem assemble195 : Code.test atlas 8 (frame.build tiles) book 195 2 = true :=
  by decide +kernel
theorem assemble197 : Code.test atlas 8 (frame.build tiles) book 197 2 = true :=
  by decide +kernel
theorem assemble199 : Code.test atlas 8 (frame.build tiles) book 199 2 = true :=
  by decide +kernel
theorem assemble201 : Code.test atlas 8 (frame.build tiles) book 201 2 = true :=
  by decide +kernel
theorem assemble203 : Code.test atlas 8 (frame.build tiles) book 203 2 = true :=
  by decide +kernel
theorem assemble205 : Code.test atlas 8 (frame.build tiles) book 205 2 = true :=
  by decide +kernel
theorem assemble207 : Code.test atlas 8 (frame.build tiles) book 207 2 = true :=
  by decide +kernel
theorem assemble209 : Code.test atlas 8 (frame.build tiles) book 209 2 = true :=
  by decide +kernel
theorem assemble211 : Code.test atlas 8 (frame.build tiles) book 211 2 = true :=
  by decide +kernel
theorem assemble213 : Code.test atlas 8 (frame.build tiles) book 213 2 = true :=
  by decide +kernel
theorem assemble215 : Code.test atlas 8 (frame.build tiles) book 215 2 = true :=
  by decide +kernel
theorem assemble217 : Code.test atlas 8 (frame.build tiles) book 217 2 = true :=
  by decide +kernel
theorem assemble219 : Code.test atlas 8 (frame.build tiles) book 219 2 = true :=
  by decide +kernel
theorem assemble221 : Code.test atlas 8 (frame.build tiles) book 221 2 = true :=
  by decide +kernel
theorem assemble223 : Code.test atlas 8 (frame.build tiles) book 223 2 = true :=
  by decide +kernel
theorem assemble225 : Code.test atlas 8 (frame.build tiles) book 225 2 = true :=
  by decide +kernel
theorem assemble227 : Code.test atlas 8 (frame.build tiles) book 227 2 = true :=
  by decide +kernel
theorem assemble229 : Code.test atlas 8 (frame.build tiles) book 229 2 = true :=
  by decide +kernel
theorem assemble231 : Code.test atlas 8 (frame.build tiles) book 231 2 = true :=
  by decide +kernel
theorem assemble233 : Code.test atlas 8 (frame.build tiles) book 233 2 = true :=
  by decide +kernel
theorem assemble235 : Code.test atlas 8 (frame.build tiles) book 235 2 = true :=
  by decide +kernel
theorem assemble237 : Code.test atlas 8 (frame.build tiles) book 237 2 = true :=
  by decide +kernel
theorem assemble239 : Code.test atlas 8 (frame.build tiles) book 239 2 = true :=
  by decide +kernel
theorem assemble241 : Code.test atlas 8 (frame.build tiles) book 241 2 = true :=
  by decide +kernel
theorem assemble243 : Code.test atlas 8 (frame.build tiles) book 243 2 = true :=
  by decide +kernel
theorem assemble245 : Code.test atlas 8 (frame.build tiles) book 245 2 = true :=
  by decide +kernel
theorem assemble247 : Code.test atlas 8 (frame.build tiles) book 247 2 = true :=
  by decide +kernel
theorem assemble249 : Code.test atlas 8 (frame.build tiles) book 249 2 = true :=
  by decide +kernel
theorem assemble251 : Code.test atlas 8 (frame.build tiles) book 251 2 = true :=
  by decide +kernel
theorem assemble253 : Code.test atlas 8 (frame.build tiles) book 253 2 = true :=
  by decide +kernel
theorem assemble255 : Code.test atlas 8 (frame.build tiles) book 255 2 = true :=
  by decide +kernel
theorem assemble257 : Code.test atlas 8 (frame.build tiles) book 257 2 = true :=
  by decide +kernel
theorem assemble259 : Code.test atlas 8 (frame.build tiles) book 259 2 = true :=
  by decide +kernel
theorem assemble261 : Code.test atlas 8 (frame.build tiles) book 261 2 = true :=
  by decide +kernel
theorem assemble263 : Code.test atlas 8 (frame.build tiles) book 263 2 = true :=
  by decide +kernel
theorem assemble265 : Code.test atlas 8 (frame.build tiles) book 265 2 = true :=
  by decide +kernel
theorem assemble267 : Code.test atlas 8 (frame.build tiles) book 267 2 = true :=
  by decide +kernel
theorem assemble269 : Code.test atlas 8 (frame.build tiles) book 269 2 = true :=
  by decide +kernel
theorem assemble271 : Code.test atlas 8 (frame.build tiles) book 271 2 = true :=
  by decide +kernel
theorem assemble273 : Code.test atlas 8 (frame.build tiles) book 273 2 = true :=
  by decide +kernel
theorem assemble275 : Code.test atlas 8 (frame.build tiles) book 275 2 = true :=
  by decide +kernel
theorem assemble277 : Code.test atlas 8 (frame.build tiles) book 277 2 = true :=
  by decide +kernel
theorem assemble279 : Code.test atlas 8 (frame.build tiles) book 279 2 = true :=
  by decide +kernel
theorem assemble281 : Code.test atlas 8 (frame.build tiles) book 281 2 = true :=
  by decide +kernel
theorem assemble283 : Code.test atlas 8 (frame.build tiles) book 283 2 = true :=
  by decide +kernel
theorem assemble285 : Code.test atlas 8 (frame.build tiles) book 285 2 = true :=
  by decide +kernel
theorem assemble287 : Code.test atlas 8 (frame.build tiles) book 287 2 = true :=
  by decide +kernel
theorem assemble289 : Code.test atlas 8 (frame.build tiles) book 289 2 = true :=
  by decide +kernel
theorem assemble291 : Code.test atlas 8 (frame.build tiles) book 291 2 = true :=
  by decide +kernel
theorem assemble293 : Code.test atlas 8 (frame.build tiles) book 293 2 = true :=
  by decide +kernel
theorem assemble295 : Code.test atlas 8 (frame.build tiles) book 295 2 = true :=
  by decide +kernel
theorem assemble297 : Code.test atlas 8 (frame.build tiles) book 297 2 = true :=
  by decide +kernel
theorem assemble299 : Code.test atlas 8 (frame.build tiles) book 299 2 = true :=
  by decide +kernel
theorem assemble301 : Code.test atlas 8 (frame.build tiles) book 301 1 = true :=
  by decide +kernel

theorem block1 : Code.Part atlas 8 (frame.build tiles) book 151 302 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble151)
    (Code.certify assemble153)) (Code.parts
    (Code.certify assemble155)
    (Code.certify assemble157))) (Code.parts (Code.parts
    (Code.certify assemble159)
    (Code.certify assemble161)) (Code.parts
    (Code.certify assemble163) (Code.parts
    (Code.certify assemble165)
    (Code.certify assemble167))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble169)
    (Code.certify assemble171)) (Code.parts
    (Code.certify assemble173) (Code.parts
    (Code.certify assemble175)
    (Code.certify assemble177)))) (Code.parts (Code.parts
    (Code.certify assemble179)
    (Code.certify assemble181)) (Code.parts
    (Code.certify assemble183) (Code.parts
    (Code.certify assemble185)
    (Code.certify assemble187)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble189)
    (Code.certify assemble191)) (Code.parts
    (Code.certify assemble193)
    (Code.certify assemble195))) (Code.parts (Code.parts
    (Code.certify assemble197)
    (Code.certify assemble199)) (Code.parts
    (Code.certify assemble201) (Code.parts
    (Code.certify assemble203)
    (Code.certify assemble205))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble207)
    (Code.certify assemble209)) (Code.parts
    (Code.certify assemble211) (Code.parts
    (Code.certify assemble213)
    (Code.certify assemble215)))) (Code.parts (Code.parts
    (Code.certify assemble217)
    (Code.certify assemble219)) (Code.parts
    (Code.certify assemble221) (Code.parts
    (Code.certify assemble223)
    (Code.certify assemble225))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble227)
    (Code.certify assemble229)) (Code.parts
    (Code.certify assemble231)
    (Code.certify assemble233))) (Code.parts (Code.parts
    (Code.certify assemble235)
    (Code.certify assemble237)) (Code.parts
    (Code.certify assemble239) (Code.parts
    (Code.certify assemble241)
    (Code.certify assemble243))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble245)
    (Code.certify assemble247)) (Code.parts
    (Code.certify assemble249) (Code.parts
    (Code.certify assemble251)
    (Code.certify assemble253)))) (Code.parts (Code.parts
    (Code.certify assemble255)
    (Code.certify assemble257)) (Code.parts
    (Code.certify assemble259) (Code.parts
    (Code.certify assemble261)
    (Code.certify assemble263)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble265)
    (Code.certify assemble267)) (Code.parts
    (Code.certify assemble269)
    (Code.certify assemble271))) (Code.parts (Code.parts
    (Code.certify assemble273)
    (Code.certify assemble275)) (Code.parts
    (Code.certify assemble277) (Code.parts
    (Code.certify assemble279)
    (Code.certify assemble281))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble283)
    (Code.certify assemble285)) (Code.parts
    (Code.certify assemble287) (Code.parts
    (Code.certify assemble289)
    (Code.certify assemble291)))) (Code.parts (Code.parts
    (Code.certify assemble293)
    (Code.certify assemble295)) (Code.parts
    (Code.certify assemble297) (Code.parts
    (Code.certify assemble299)
    (Code.certify assemble301))))))))

end Tile.Patches.Fork
end Nematic
