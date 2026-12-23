module

public import Nematic.AtlasSquare
public import Nematic.FastRows

/-!
# Reconstruction of the square rows 216 through 323
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Square
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble216 : Code.test atlas 8 (frame.build tiles) book 216 1 = true :=
  by decide +kernel
theorem assemble217 : Code.test atlas 8 (frame.build tiles) book 217 1 = true :=
  by decide +kernel
theorem assemble218 : Code.test atlas 8 (frame.build tiles) book 218 1 = true :=
  by decide +kernel
theorem assemble219 : Code.test atlas 8 (frame.build tiles) book 219 1 = true :=
  by decide +kernel
theorem assemble220 : Code.test atlas 8 (frame.build tiles) book 220 1 = true :=
  by decide +kernel
theorem assemble221 : Code.test atlas 8 (frame.build tiles) book 221 1 = true :=
  by decide +kernel
theorem assemble222 : Code.test atlas 8 (frame.build tiles) book 222 1 = true :=
  by decide +kernel
theorem assemble223 : Code.test atlas 8 (frame.build tiles) book 223 1 = true :=
  by decide +kernel
theorem assemble224 : Code.test atlas 8 (frame.build tiles) book 224 1 = true :=
  by decide +kernel
theorem assemble225 : Code.test atlas 8 (frame.build tiles) book 225 1 = true :=
  by decide +kernel
theorem assemble226 : Code.test atlas 8 (frame.build tiles) book 226 1 = true :=
  by decide +kernel
theorem assemble227 : Code.test atlas 8 (frame.build tiles) book 227 1 = true :=
  by decide +kernel
theorem assemble228 : Code.test atlas 8 (frame.build tiles) book 228 1 = true :=
  by decide +kernel
theorem assemble229 : Code.test atlas 8 (frame.build tiles) book 229 1 = true :=
  by decide +kernel
theorem assemble230 : Code.test atlas 8 (frame.build tiles) book 230 1 = true :=
  by decide +kernel
theorem assemble231 : Code.test atlas 8 (frame.build tiles) book 231 1 = true :=
  by decide +kernel
theorem assemble232 : Code.test atlas 8 (frame.build tiles) book 232 1 = true :=
  by decide +kernel
theorem assemble233 : Code.test atlas 8 (frame.build tiles) book 233 1 = true :=
  by decide +kernel
theorem assemble234 : Code.test atlas 8 (frame.build tiles) book 234 1 = true :=
  by decide +kernel
theorem assemble235 : Code.test atlas 8 (frame.build tiles) book 235 1 = true :=
  by decide +kernel
theorem assemble236 : Code.test atlas 8 (frame.build tiles) book 236 1 = true :=
  by decide +kernel
theorem assemble237 : Code.test atlas 8 (frame.build tiles) book 237 1 = true :=
  by decide +kernel
theorem assemble238 : Code.test atlas 8 (frame.build tiles) book 238 1 = true :=
  by decide +kernel
theorem assemble239 : Code.test atlas 8 (frame.build tiles) book 239 1 = true :=
  by decide +kernel
theorem assemble240 : Code.test atlas 8 (frame.build tiles) book 240 1 = true :=
  by decide +kernel
theorem assemble241 : Code.test atlas 8 (frame.build tiles) book 241 1 = true :=
  by decide +kernel
theorem assemble242 : Code.test atlas 8 (frame.build tiles) book 242 1 = true :=
  by decide +kernel
theorem assemble243 : Code.test atlas 8 (frame.build tiles) book 243 1 = true :=
  by decide +kernel
theorem assemble244 : Code.test atlas 8 (frame.build tiles) book 244 1 = true :=
  by decide +kernel
theorem assemble245 : Code.test atlas 8 (frame.build tiles) book 245 1 = true :=
  by decide +kernel
theorem assemble246 : Code.test atlas 8 (frame.build tiles) book 246 1 = true :=
  by decide +kernel
theorem assemble247 : Code.test atlas 8 (frame.build tiles) book 247 1 = true :=
  by decide +kernel
theorem assemble248 : Code.test atlas 8 (frame.build tiles) book 248 1 = true :=
  by decide +kernel
theorem assemble249 : Code.test atlas 8 (frame.build tiles) book 249 1 = true :=
  by decide +kernel
theorem assemble250 : Code.test atlas 8 (frame.build tiles) book 250 1 = true :=
  by decide +kernel
theorem assemble251 : Code.test atlas 8 (frame.build tiles) book 251 1 = true :=
  by decide +kernel
theorem assemble252 : Code.test atlas 8 (frame.build tiles) book 252 1 = true :=
  by decide +kernel
theorem assemble253 : Code.test atlas 8 (frame.build tiles) book 253 1 = true :=
  by decide +kernel
theorem assemble254 : Code.test atlas 8 (frame.build tiles) book 254 1 = true :=
  by decide +kernel
theorem assemble255 : Code.test atlas 8 (frame.build tiles) book 255 1 = true :=
  by decide +kernel
theorem assemble256 : Code.test atlas 8 (frame.build tiles) book 256 1 = true :=
  by decide +kernel
theorem assemble257 : Code.test atlas 8 (frame.build tiles) book 257 1 = true :=
  by decide +kernel
theorem assemble258 : Code.test atlas 8 (frame.build tiles) book 258 1 = true :=
  by decide +kernel
theorem assemble259 : Code.test atlas 8 (frame.build tiles) book 259 1 = true :=
  by decide +kernel
theorem assemble260 : Code.test atlas 8 (frame.build tiles) book 260 1 = true :=
  by decide +kernel
theorem assemble261 : Code.test atlas 8 (frame.build tiles) book 261 1 = true :=
  by decide +kernel
theorem assemble262 : Code.test atlas 8 (frame.build tiles) book 262 1 = true :=
  by decide +kernel
theorem assemble263 : Code.test atlas 8 (frame.build tiles) book 263 1 = true :=
  by decide +kernel
theorem assemble264 : Code.test atlas 8 (frame.build tiles) book 264 1 = true :=
  by decide +kernel
theorem assemble265 : Code.test atlas 8 (frame.build tiles) book 265 1 = true :=
  by decide +kernel
theorem assemble266 : Code.test atlas 8 (frame.build tiles) book 266 1 = true :=
  by decide +kernel
theorem assemble267 : Code.test atlas 8 (frame.build tiles) book 267 1 = true :=
  by decide +kernel
theorem assemble268 : Code.test atlas 8 (frame.build tiles) book 268 1 = true :=
  by decide +kernel
theorem assemble269 : Code.test atlas 8 (frame.build tiles) book 269 1 = true :=
  by decide +kernel
theorem assemble270 : Code.test atlas 8 (frame.build tiles) book 270 1 = true :=
  by decide +kernel
theorem assemble271 : Code.test atlas 8 (frame.build tiles) book 271 1 = true :=
  by decide +kernel
theorem assemble272 : Code.test atlas 8 (frame.build tiles) book 272 1 = true :=
  by decide +kernel
theorem assemble273 : Code.test atlas 8 (frame.build tiles) book 273 1 = true :=
  by decide +kernel
theorem assemble274 : Code.test atlas 8 (frame.build tiles) book 274 1 = true :=
  by decide +kernel
theorem assemble275 : Code.test atlas 8 (frame.build tiles) book 275 1 = true :=
  by decide +kernel
theorem assemble276 : Code.test atlas 8 (frame.build tiles) book 276 1 = true :=
  by decide +kernel
theorem assemble277 : Code.test atlas 8 (frame.build tiles) book 277 1 = true :=
  by decide +kernel
theorem assemble278 : Code.test atlas 8 (frame.build tiles) book 278 1 = true :=
  by decide +kernel
theorem assemble279 : Code.test atlas 8 (frame.build tiles) book 279 1 = true :=
  by decide +kernel
theorem assemble280 : Code.test atlas 8 (frame.build tiles) book 280 1 = true :=
  by decide +kernel
theorem assemble281 : Code.test atlas 8 (frame.build tiles) book 281 1 = true :=
  by decide +kernel
theorem assemble282 : Code.test atlas 8 (frame.build tiles) book 282 1 = true :=
  by decide +kernel
theorem assemble283 : Code.test atlas 8 (frame.build tiles) book 283 1 = true :=
  by decide +kernel
theorem assemble284 : Code.test atlas 8 (frame.build tiles) book 284 1 = true :=
  by decide +kernel
theorem assemble285 : Code.test atlas 8 (frame.build tiles) book 285 1 = true :=
  by decide +kernel
theorem assemble286 : Code.test atlas 8 (frame.build tiles) book 286 1 = true :=
  by decide +kernel
theorem assemble287 : Code.test atlas 8 (frame.build tiles) book 287 1 = true :=
  by decide +kernel
theorem assemble288 : Code.test atlas 8 (frame.build tiles) book 288 1 = true :=
  by decide +kernel
theorem assemble289 : Code.test atlas 8 (frame.build tiles) book 289 1 = true :=
  by decide +kernel
theorem assemble290 : Code.test atlas 8 (frame.build tiles) book 290 1 = true :=
  by decide +kernel
theorem assemble291 : Code.test atlas 8 (frame.build tiles) book 291 1 = true :=
  by decide +kernel
theorem assemble292 : Code.test atlas 8 (frame.build tiles) book 292 1 = true :=
  by decide +kernel
theorem assemble293 : Code.test atlas 8 (frame.build tiles) book 293 1 = true :=
  by decide +kernel
theorem assemble294 : Code.test atlas 8 (frame.build tiles) book 294 1 = true :=
  by decide +kernel
theorem assemble295 : Code.test atlas 8 (frame.build tiles) book 295 1 = true :=
  by decide +kernel
theorem assemble296 : Code.test atlas 8 (frame.build tiles) book 296 1 = true :=
  by decide +kernel
theorem assemble297 : Code.test atlas 8 (frame.build tiles) book 297 1 = true :=
  by decide +kernel
theorem assemble298 : Code.test atlas 8 (frame.build tiles) book 298 1 = true :=
  by decide +kernel
theorem assemble299 : Code.test atlas 8 (frame.build tiles) book 299 1 = true :=
  by decide +kernel
theorem assemble300 : Code.test atlas 8 (frame.build tiles) book 300 1 = true :=
  by decide +kernel
theorem assemble301 : Code.test atlas 8 (frame.build tiles) book 301 1 = true :=
  by decide +kernel
theorem assemble302 : Code.test atlas 8 (frame.build tiles) book 302 1 = true :=
  by decide +kernel
theorem assemble303 : Code.test atlas 8 (frame.build tiles) book 303 1 = true :=
  by decide +kernel
theorem assemble304 : Code.test atlas 8 (frame.build tiles) book 304 1 = true :=
  by decide +kernel
theorem assemble305 : Code.test atlas 8 (frame.build tiles) book 305 1 = true :=
  by decide +kernel
theorem assemble306 : Code.test atlas 8 (frame.build tiles) book 306 1 = true :=
  by decide +kernel
theorem assemble307 : Code.test atlas 8 (frame.build tiles) book 307 1 = true :=
  by decide +kernel
theorem assemble308 : Code.test atlas 8 (frame.build tiles) book 308 1 = true :=
  by decide +kernel
theorem assemble309 : Code.test atlas 8 (frame.build tiles) book 309 1 = true :=
  by decide +kernel
theorem assemble310 : Code.test atlas 8 (frame.build tiles) book 310 1 = true :=
  by decide +kernel
theorem assemble311 : Code.test atlas 8 (frame.build tiles) book 311 1 = true :=
  by decide +kernel
theorem assemble312 : Code.test atlas 8 (frame.build tiles) book 312 1 = true :=
  by decide +kernel
theorem assemble313 : Code.test atlas 8 (frame.build tiles) book 313 1 = true :=
  by decide +kernel
theorem assemble314 : Code.test atlas 8 (frame.build tiles) book 314 1 = true :=
  by decide +kernel
theorem assemble315 : Code.test atlas 8 (frame.build tiles) book 315 1 = true :=
  by decide +kernel
theorem assemble316 : Code.test atlas 8 (frame.build tiles) book 316 1 = true :=
  by decide +kernel
theorem assemble317 : Code.test atlas 8 (frame.build tiles) book 317 1 = true :=
  by decide +kernel
theorem assemble318 : Code.test atlas 8 (frame.build tiles) book 318 1 = true :=
  by decide +kernel
theorem assemble319 : Code.test atlas 8 (frame.build tiles) book 319 1 = true :=
  by decide +kernel
theorem assemble320 : Code.test atlas 8 (frame.build tiles) book 320 1 = true :=
  by decide +kernel
theorem assemble321 : Code.test atlas 8 (frame.build tiles) book 321 1 = true :=
  by decide +kernel
theorem assemble322 : Code.test atlas 8 (frame.build tiles) book 322 1 = true :=
  by decide +kernel
theorem assemble323 : Code.test atlas 8 (frame.build tiles) book 323 1 = true :=
  by decide +kernel

theorem block2 : Code.Part atlas 8 (frame.build tiles) book 216 324 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble216) (Code.parts
    (Code.certify assemble217)
    (Code.certify assemble218))) (Code.parts
    (Code.certify assemble219) (Code.parts
    (Code.certify assemble220)
    (Code.certify assemble221)))) (Code.parts (Code.parts
    (Code.certify assemble222) (Code.parts
    (Code.certify assemble223)
    (Code.certify assemble224))) (Code.parts (Code.parts
    (Code.certify assemble225)
    (Code.certify assemble226)) (Code.parts
    (Code.certify assemble227)
    (Code.certify assemble228))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble229) (Code.parts
    (Code.certify assemble230)
    (Code.certify assemble231))) (Code.parts (Code.parts
    (Code.certify assemble232)
    (Code.certify assemble233)) (Code.parts
    (Code.certify assemble234)
    (Code.certify assemble235)))) (Code.parts (Code.parts
    (Code.certify assemble236) (Code.parts
    (Code.certify assemble237)
    (Code.certify assemble238))) (Code.parts (Code.parts
    (Code.certify assemble239)
    (Code.certify assemble240)) (Code.parts
    (Code.certify assemble241)
    (Code.certify assemble242)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble243) (Code.parts
    (Code.certify assemble244)
    (Code.certify assemble245))) (Code.parts
    (Code.certify assemble246) (Code.parts
    (Code.certify assemble247)
    (Code.certify assemble248)))) (Code.parts (Code.parts
    (Code.certify assemble249) (Code.parts
    (Code.certify assemble250)
    (Code.certify assemble251))) (Code.parts (Code.parts
    (Code.certify assemble252)
    (Code.certify assemble253)) (Code.parts
    (Code.certify assemble254)
    (Code.certify assemble255))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble256) (Code.parts
    (Code.certify assemble257)
    (Code.certify assemble258))) (Code.parts (Code.parts
    (Code.certify assemble259)
    (Code.certify assemble260)) (Code.parts
    (Code.certify assemble261)
    (Code.certify assemble262)))) (Code.parts (Code.parts
    (Code.certify assemble263) (Code.parts
    (Code.certify assemble264)
    (Code.certify assemble265))) (Code.parts (Code.parts
    (Code.certify assemble266)
    (Code.certify assemble267)) (Code.parts
    (Code.certify assemble268)
    (Code.certify assemble269))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble270) (Code.parts
    (Code.certify assemble271)
    (Code.certify assemble272))) (Code.parts
    (Code.certify assemble273) (Code.parts
    (Code.certify assemble274)
    (Code.certify assemble275)))) (Code.parts (Code.parts
    (Code.certify assemble276) (Code.parts
    (Code.certify assemble277)
    (Code.certify assemble278))) (Code.parts (Code.parts
    (Code.certify assemble279)
    (Code.certify assemble280)) (Code.parts
    (Code.certify assemble281)
    (Code.certify assemble282))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble283) (Code.parts
    (Code.certify assemble284)
    (Code.certify assemble285))) (Code.parts (Code.parts
    (Code.certify assemble286)
    (Code.certify assemble287)) (Code.parts
    (Code.certify assemble288)
    (Code.certify assemble289)))) (Code.parts (Code.parts
    (Code.certify assemble290) (Code.parts
    (Code.certify assemble291)
    (Code.certify assemble292))) (Code.parts (Code.parts
    (Code.certify assemble293)
    (Code.certify assemble294)) (Code.parts
    (Code.certify assemble295)
    (Code.certify assemble296)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble297) (Code.parts
    (Code.certify assemble298)
    (Code.certify assemble299))) (Code.parts
    (Code.certify assemble300) (Code.parts
    (Code.certify assemble301)
    (Code.certify assemble302)))) (Code.parts (Code.parts
    (Code.certify assemble303) (Code.parts
    (Code.certify assemble304)
    (Code.certify assemble305))) (Code.parts (Code.parts
    (Code.certify assemble306)
    (Code.certify assemble307)) (Code.parts
    (Code.certify assemble308)
    (Code.certify assemble309))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble310) (Code.parts
    (Code.certify assemble311)
    (Code.certify assemble312))) (Code.parts (Code.parts
    (Code.certify assemble313)
    (Code.certify assemble314)) (Code.parts
    (Code.certify assemble315)
    (Code.certify assemble316)))) (Code.parts (Code.parts
    (Code.certify assemble317) (Code.parts
    (Code.certify assemble318)
    (Code.certify assemble319))) (Code.parts (Code.parts
    (Code.certify assemble320)
    (Code.certify assemble321)) (Code.parts
    (Code.certify assemble322)
    (Code.certify assemble323))))))))

end Tile.Patches.Square
end Nematic
