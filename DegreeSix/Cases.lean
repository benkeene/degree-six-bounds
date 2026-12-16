module
public import DegreeSix.Tree
@[expose] public section
namespace DegreeSix
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem join {m d : ℕ} {a b : Tree} (ha : walk m (d+1) a = true)
    (hb : walk (m+2^d) (d+1) b = true) : walk m d (.fork a b) = true := by
  simp only [walk,ha,hb,Bool.and_self]

def part0 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part0_ok : walk 0 18 part0 = true := by decide +kernel

def part1 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part1_ok : walk 131072 18 part1 = true := by decide +kernel

def part3 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork (.discard 6) .test)))
theorem part3_ok : walk 65536 17 part3 = true := by decide +kernel

def part5 : Tree := (.fork (.discard 2) (.fork (.discard 6) .test))
theorem part5_ok : walk 32768 18 part5 = true := by decide +kernel

def part6 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part6_ok : walk 163840 18 part6 = true := by decide +kernel

def part8 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part8_ok : walk 98304 17 part8 = true := by decide +kernel

def part11 : Tree := (.discard 24)
theorem part11_ok : walk 16384 16 part11 = true := by decide +kernel

def part12 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part12_ok : walk 49152 17 part12 = true := by decide +kernel

def part13 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part13_ok : walk 114688 18 part13 = true := by decide +kernel

def part14 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part14_ok : walk 245760 18 part14 = true := by decide +kernel

def part19 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))))
theorem part19_ok : walk 8192 14 part19 = true := by decide +kernel

def part21 : Tree := (.discard 6)
theorem part21_ok : walk 4096 15 part21 = true := by decide +kernel

def part22 : Tree := (.discard 24)
theorem part22_ok : walk 20480 16 part22 = true := by decide +kernel

def part23 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part23_ok : walk 53248 17 part23 = true := by decide +kernel

def part24 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part24_ok : walk 118784 18 part24 = true := by decide +kernel

def part25 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part25_ok : walk 249856 18 part25 = true := by decide +kernel

def part30 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.discard 24) (.fork (.discard 126) .test))))
theorem part30_ok : walk 12288 16 part30 = true := by decide +kernel

def part31 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part31_ok : walk 45056 16 part31 = true := by decide +kernel

def part33 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part33_ok : walk 28672 15 part33 = true := by decide +kernel

def part37 : Tree := (.fork (.discard 120) (.fork (.discard 6) (.fork (.discard 6) (.fork (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 288) (.fork (.discard 6) .test)))) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))))))
theorem part37_ok : walk 2048 12 part37 = true := by decide +kernel

def part39 : Tree := (.fork (.discard 24) (.fork (.discard 120) (.fork (.discard 6) (.fork (.discard 6) (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))))))))
theorem part39_ok : walk 1024 11 part39 = true := by decide +kernel

def part41 : Tree := (.discard 1)
theorem part41_ok : walk 512 16 part41 = true := by decide +kernel

def part42 : Tree := (.fork (.discard 2) (.fork (.discard 6) .test))
theorem part42_ok : walk 33280 18 part42 = true := by decide +kernel

def part43 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part43_ok : walk 164352 18 part43 = true := by decide +kernel

def part45 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part45_ok : walk 98816 17 part45 = true := by decide +kernel

def part48 : Tree := (.fork (.discard 2) (.fork (.discard 25) (.fork .test .test)))
theorem part48_ok : walk 16896 17 part48 = true := by decide +kernel

def part49 : Tree := (.fork .test .test)
theorem part49_ok : walk 82432 19 part49 = true := by decide +kernel

def part50 : Tree := (.fork .test .test)
theorem part50_ok : walk 344576 19 part50 = true := by decide +kernel

def part52 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part52_ok : walk 213504 18 part52 = true := by decide +kernel

def part55 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part55_ok : walk 49664 17 part55 = true := by decide +kernel

def part56 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part56_ok : walk 115200 18 part56 = true := by decide +kernel

def part57 : Tree := (.fork .test .test)
theorem part57_ok : walk 246272 19 part57 = true := by decide +kernel

def part58 : Tree := (.fork .test .test)
theorem part58_ok : walk 508416 19 part58 = true := by decide +kernel

def part64 : Tree := (.discard 120)
theorem part64_ok : walk 8704 15 part64 = true := by decide +kernel

def part65 : Tree := (.discard 2)
theorem part65_ok : walk 25088 17 part65 = true := by decide +kernel

def part66 : Tree := (.discard 2)
theorem part66_ok : walk 90624 18 part66 = true := by decide +kernel

def part67 : Tree := (.fork .test .test)
theorem part67_ok : walk 221696 19 part67 = true := by decide +kernel

def part68 : Tree := (.fork .test .test)
theorem part68_ok : walk 483840 19 part68 = true := by decide +kernel

def part72 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part72_ok : walk 57856 16 part72 = true := by decide +kernel

def part76 : Tree := (.discard 6)
theorem part76_ok : walk 4608 15 part76 = true := by decide +kernel

def part77 : Tree := (.fork (.discard 2) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part77_ok : walk 20992 17 part77 = true := by decide +kernel

def part78 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part78_ok : walk 86528 18 part78 = true := by decide +kernel

def part79 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part79_ok : walk 217600 18 part79 = true := by decide +kernel

def part82 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part82_ok : walk 53760 17 part82 = true := by decide +kernel

def part83 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part83_ok : walk 119296 18 part83 = true := by decide +kernel

def part84 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part84_ok : walk 250368 18 part84 = true := by decide +kernel

def part89 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part89_ok : walk 12800 16 part89 = true := by decide +kernel

def part90 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part90_ok : walk 45568 16 part90 = true := by decide +kernel

def part92 : Tree := (.discard 2)
theorem part92_ok : walk 29184 17 part92 = true := by decide +kernel

def part93 : Tree := (.discard 2)
theorem part93_ok : walk 94720 18 part93 = true := by decide +kernel

def part94 : Tree := (.fork .test .test)
theorem part94_ok : walk 225792 19 part94 = true := by decide +kernel

def part95 : Tree := (.fork .test .test)
theorem part95_ok : walk 487936 19 part95 = true := by decide +kernel

def part99 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part99_ok : walk 61952 16 part99 = true := by decide +kernel

def part104 : Tree := (.discard 120)
theorem part104_ok : walk 2560 13 part104 = true := by decide +kernel

def part105 : Tree := (.discard 6)
theorem part105_ok : walk 6656 14 part105 = true := by decide +kernel

def part106 : Tree := (.discard 6)
theorem part106_ok : walk 14848 15 part106 = true := by decide +kernel

def part107 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork .test .test) (.fork (.discard 6) .test))))
theorem part107_ok : walk 31232 16 part107 = true := by decide +kernel

def part108 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))
theorem part108_ok : walk 64000 16 part108 = true := by decide +kernel

def part114 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part114_ok : walk 1536 18 part114 = true := by decide +kernel

def part115 : Tree := (.fork (.fork (.discard 289) .test) (.fork (.discard 6) .test))
theorem part115_ok : walk 132608 18 part115 = true := by decide +kernel

def part117 : Tree := (.fork (.discard 120) (.fork (.discard 289) (.fork (.discard 6) .test)))
theorem part117_ok : walk 67072 17 part117 = true := by decide +kernel

def part119 : Tree := (.fork (.discard 2) (.fork (.discard 6) .test))
theorem part119_ok : walk 34304 18 part119 = true := by decide +kernel

def part120 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part120_ok : walk 165376 18 part120 = true := by decide +kernel

def part122 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part122_ok : walk 99840 17 part122 = true := by decide +kernel

def part125 : Tree := (.discard 2)
theorem part125_ok : walk 17920 18 part125 = true := by decide +kernel

def part126 : Tree := (.fork .test .test)
theorem part126_ok : walk 148992 19 part126 = true := by decide +kernel

def part127 : Tree := (.fork .test .test)
theorem part127_ok : walk 411136 19 part127 = true := by decide +kernel

def part130 : Tree := (.fork .test .test)
theorem part130_ok : walk 83456 19 part130 = true := by decide +kernel

def part131 : Tree := (.fork .test .test)
theorem part131_ok : walk 345600 19 part131 = true := by decide +kernel

def part133 : Tree := (.fork .test .test)
theorem part133_ok : walk 214528 19 part133 = true := by decide +kernel

def part134 : Tree := (.fork .test .test)
theorem part134_ok : walk 476672 19 part134 = true := by decide +kernel

def part138 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part138_ok : walk 50688 17 part138 = true := by decide +kernel

def part139 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part139_ok : walk 116224 18 part139 = true := by decide +kernel

def part140 : Tree := (.fork .test .test)
theorem part140_ok : walk 247296 19 part140 = true := by decide +kernel

def part141 : Tree := (.fork .test .test)
theorem part141_ok : walk 509440 19 part141 = true := by decide +kernel

def part147 : Tree := (.discard 120)
theorem part147_ok : walk 9728 15 part147 = true := by decide +kernel

def part148 : Tree := (.discard 2)
theorem part148_ok : walk 26112 17 part148 = true := by decide +kernel

def part149 : Tree := (.discard 2)
theorem part149_ok : walk 91648 18 part149 = true := by decide +kernel

def part150 : Tree := (.fork .test .test)
theorem part150_ok : walk 222720 19 part150 = true := by decide +kernel

def part151 : Tree := (.fork .test .test)
theorem part151_ok : walk 484864 19 part151 = true := by decide +kernel

def part155 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part155_ok : walk 58880 16 part155 = true := by decide +kernel

def part159 : Tree := (.discard 6)
theorem part159_ok : walk 5632 15 part159 = true := by decide +kernel

def part160 : Tree := (.fork (.discard 2) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part160_ok : walk 22016 17 part160 = true := by decide +kernel

def part161 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part161_ok : walk 87552 18 part161 = true := by decide +kernel

def part162 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part162_ok : walk 218624 18 part162 = true := by decide +kernel

def part165 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part165_ok : walk 54784 17 part165 = true := by decide +kernel

def part166 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part166_ok : walk 120320 18 part166 = true := by decide +kernel

def part167 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part167_ok : walk 251392 18 part167 = true := by decide +kernel

def part172 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part172_ok : walk 13824 16 part172 = true := by decide +kernel

def part173 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part173_ok : walk 46592 16 part173 = true := by decide +kernel

def part175 : Tree := (.discard 2)
theorem part175_ok : walk 30208 17 part175 = true := by decide +kernel

def part176 : Tree := (.discard 2)
theorem part176_ok : walk 95744 18 part176 = true := by decide +kernel

def part177 : Tree := (.fork .test .test)
theorem part177_ok : walk 226816 19 part177 = true := by decide +kernel

def part178 : Tree := (.fork .test .test)
theorem part178_ok : walk 488960 19 part178 = true := by decide +kernel

def part182 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part182_ok : walk 62976 16 part182 = true := by decide +kernel

def part187 : Tree := (.discard 120)
theorem part187_ok : walk 3584 13 part187 = true := by decide +kernel

def part188 : Tree := (.discard 6)
theorem part188_ok : walk 7680 14 part188 = true := by decide +kernel

def part189 : Tree := (.discard 6)
theorem part189_ok : walk 15872 15 part189 = true := by decide +kernel

def part190 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork .test .test) (.fork (.discard 6) .test))))
theorem part190_ok : walk 32256 16 part190 = true := by decide +kernel

def part191 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))
theorem part191_ok : walk 65024 16 part191 = true := by decide +kernel

def part199 : Tree := (.discard 24)
theorem part199_ok : walk 256 10 part199 = true := by decide +kernel

def part200 : Tree := (.discard 1)
theorem part200_ok : walk 768 15 part200 = true := by decide +kernel

def part201 : Tree := (.discard 1)
theorem part201_ok : walk 17152 16 part201 = true := by decide +kernel

def part202 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part202_ok : walk 49920 17 part202 = true := by decide +kernel

def part203 : Tree := (.fork (.discard 123) (.fork .test .test))
theorem part203_ok : walk 115456 18 part203 = true := by decide +kernel

def part204 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part204_ok : walk 246528 18 part204 = true := by decide +kernel

def part209 : Tree := (.discard 121)
theorem part209_ok : walk 8960 16 part209 = true := by decide +kernel

def part210 : Tree := (.discard 2)
theorem part210_ok : walk 41728 17 part210 = true := by decide +kernel

def part211 : Tree := (.discard 121)
theorem part211_ok : walk 107264 18 part211 = true := by decide +kernel

def part212 : Tree := (.fork .test .test)
theorem part212_ok : walk 238336 19 part212 = true := by decide +kernel

def part213 : Tree := (.fork .test .test)
theorem part213_ok : walk 500480 19 part213 = true := by decide +kernel

def part218 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part218_ok : walk 25344 15 part218 = true := by decide +kernel

def part221 : Tree := (.discard 7)
theorem part221_ok : walk 4864 16 part221 = true := by decide +kernel

def part222 : Tree := (.fork (.discard 2) (.fork (.discard 7) .test))
theorem part222_ok : walk 37632 18 part222 = true := by decide +kernel

def part223 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part223_ok : walk 168704 18 part223 = true := by decide +kernel

def part225 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part225_ok : walk 103168 18 part225 = true := by decide +kernel

def part226 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part226_ok : walk 234240 18 part226 = true := by decide +kernel

def part230 : Tree := (.discard 24)
theorem part230_ok : walk 21248 16 part230 = true := by decide +kernel

def part231 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part231_ok : walk 54016 17 part231 = true := by decide +kernel

def part232 : Tree := (.fork .test .test)
theorem part232_ok : walk 119552 19 part232 = true := by decide +kernel

def part233 : Tree := (.fork .test .test)
theorem part233_ok : walk 381696 19 part233 = true := by decide +kernel

def part235 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part235_ok : walk 250624 18 part235 = true := by decide +kernel

def part240 : Tree := (.discard 2)
theorem part240_ok : walk 13056 17 part240 = true := by decide +kernel

def part241 : Tree := (.fork .test .test)
theorem part241_ok : walk 78592 19 part241 = true := by decide +kernel

def part242 : Tree := (.fork .test .test)
theorem part242_ok : walk 340736 19 part242 = true := by decide +kernel

def part244 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part244_ok : walk 209664 18 part244 = true := by decide +kernel

def part247 : Tree := (.discard 2)
theorem part247_ok : walk 45824 17 part247 = true := by decide +kernel

def part248 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part248_ok : walk 111360 18 part248 = true := by decide +kernel

def part249 : Tree := (.fork .test .test)
theorem part249_ok : walk 242432 19 part249 = true := by decide +kernel

def part250 : Tree := (.fork .test .test)
theorem part250_ok : walk 504576 19 part250 = true := by decide +kernel

def part255 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part255_ok : walk 29440 15 part255 = true := by decide +kernel

def part259 : Tree := (.discard 127)
theorem part259_ok : walk 2816 16 part259 = true := by decide +kernel

def part260 : Tree := (.fork (.discard 2) (.fork (.discard 21) .test))
theorem part260_ok : walk 35584 18 part260 = true := by decide +kernel

def part261 : Tree := (.fork .test .test)
theorem part261_ok : walk 166656 19 part261 = true := by decide +kernel

def part262 : Tree := (.fork .test .test)
theorem part262_ok : walk 428800 19 part262 = true := by decide +kernel

def part265 : Tree := (.fork (.discard 127) (.fork (.fork .test .test) (.fork (.discard 127) .test)))
theorem part265_ok : walk 101120 17 part265 = true := by decide +kernel

def part268 : Tree := (.discard 2)
theorem part268_ok : walk 19200 18 part268 = true := by decide +kernel

def part269 : Tree := (.fork .test .test)
theorem part269_ok : walk 150272 19 part269 = true := by decide +kernel

def part270 : Tree := (.fork .test .test)
theorem part270_ok : walk 412416 19 part270 = true := by decide +kernel

def part273 : Tree := (.fork .test .test)
theorem part273_ok : walk 84736 19 part273 = true := by decide +kernel

def part274 : Tree := (.fork .test .test)
theorem part274_ok : walk 346880 19 part274 = true := by decide +kernel

def part276 : Tree := (.fork .test .test)
theorem part276_ok : walk 215808 19 part276 = true := by decide +kernel

def part277 : Tree := (.fork .test .test)
theorem part277_ok : walk 477952 19 part277 = true := by decide +kernel

def part281 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part281_ok : walk 51968 17 part281 = true := by decide +kernel

def part282 : Tree := (.fork .test .test)
theorem part282_ok : walk 117504 19 part282 = true := by decide +kernel

def part283 : Tree := (.fork .test .test)
theorem part283_ok : walk 379648 19 part283 = true := by decide +kernel

def part285 : Tree := (.fork .test .test)
theorem part285_ok : walk 248576 19 part285 = true := by decide +kernel

def part286 : Tree := (.fork .test .test)
theorem part286_ok : walk 510720 19 part286 = true := by decide +kernel

def part292 : Tree := (.discard 2)
theorem part292_ok : walk 11008 17 part292 = true := by decide +kernel

def part293 : Tree := (.fork .test .test)
theorem part293_ok : walk 76544 19 part293 = true := by decide +kernel

def part294 : Tree := (.fork .test .test)
theorem part294_ok : walk 338688 19 part294 = true := by decide +kernel

def part296 : Tree := (.fork .test .test)
theorem part296_ok : walk 207616 19 part296 = true := by decide +kernel

def part297 : Tree := (.fork .test .test)
theorem part297_ok : walk 469760 19 part297 = true := by decide +kernel

def part301 : Tree := (.discard 2)
theorem part301_ok : walk 43776 17 part301 = true := by decide +kernel

def part302 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part302_ok : walk 109312 18 part302 = true := by decide +kernel

def part303 : Tree := (.fork .test .test)
theorem part303_ok : walk 240384 19 part303 = true := by decide +kernel

def part304 : Tree := (.fork .test .test)
theorem part304_ok : walk 502528 19 part304 = true := by decide +kernel

def part309 : Tree := (.discard 2)
theorem part309_ok : walk 27392 17 part309 = true := by decide +kernel

def part310 : Tree := (.discard 2)
theorem part310_ok : walk 92928 18 part310 = true := by decide +kernel

def part311 : Tree := (.fork .test .test)
theorem part311_ok : walk 224000 19 part311 = true := by decide +kernel

def part312 : Tree := (.fork .test .test)
theorem part312_ok : walk 486144 19 part312 = true := by decide +kernel

def part316 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part316_ok : walk 60160 16 part316 = true := by decide +kernel

def part320 : Tree := (.discard 361)
theorem part320_ok : walk 6912 16 part320 = true := by decide +kernel

def part321 : Tree := (.fork (.discard 2) (.fork (.discard 21) .test))
theorem part321_ok : walk 39680 18 part321 = true := by decide +kernel

def part322 : Tree := (.fork .test .test)
theorem part322_ok : walk 170752 19 part322 = true := by decide +kernel

def part323 : Tree := (.fork .test .test)
theorem part323_ok : walk 432896 19 part323 = true := by decide +kernel

def part326 : Tree := (.fork .test .test)
theorem part326_ok : walk 105216 19 part326 = true := by decide +kernel

def part327 : Tree := (.fork .test .test)
theorem part327_ok : walk 367360 19 part327 = true := by decide +kernel

def part329 : Tree := (.fork .test .test)
theorem part329_ok : walk 236288 19 part329 = true := by decide +kernel

def part330 : Tree := (.fork .test .test)
theorem part330_ok : walk 498432 19 part330 = true := by decide +kernel

def part335 : Tree := (.discard 2)
theorem part335_ok : walk 23296 18 part335 = true := by decide +kernel

def part336 : Tree := (.fork .test .test)
theorem part336_ok : walk 154368 19 part336 = true := by decide +kernel

def part337 : Tree := (.fork .test .test)
theorem part337_ok : walk 416512 19 part337 = true := by decide +kernel

def part340 : Tree := (.fork .test .test)
theorem part340_ok : walk 88832 19 part340 = true := by decide +kernel

def part341 : Tree := (.fork .test .test)
theorem part341_ok : walk 350976 19 part341 = true := by decide +kernel

def part343 : Tree := (.fork .test .test)
theorem part343_ok : walk 219904 19 part343 = true := by decide +kernel

def part344 : Tree := (.fork .test .test)
theorem part344_ok : walk 482048 19 part344 = true := by decide +kernel

def part348 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part348_ok : walk 56064 17 part348 = true := by decide +kernel

def part349 : Tree := (.fork .test .test)
theorem part349_ok : walk 121600 19 part349 = true := by decide +kernel

def part350 : Tree := (.fork .test .test)
theorem part350_ok : walk 383744 19 part350 = true := by decide +kernel

def part352 : Tree := (.fork .test .test)
theorem part352_ok : walk 252672 19 part352 = true := by decide +kernel

def part353 : Tree := (.fork .test .test)
theorem part353_ok : walk 514816 19 part353 = true := by decide +kernel

def part359 : Tree := (.discard 2)
theorem part359_ok : walk 15104 17 part359 = true := by decide +kernel

def part360 : Tree := (.fork .test .test)
theorem part360_ok : walk 80640 19 part360 = true := by decide +kernel

def part361 : Tree := (.fork .test .test)
theorem part361_ok : walk 342784 19 part361 = true := by decide +kernel

def part363 : Tree := (.fork .test .test)
theorem part363_ok : walk 211712 19 part363 = true := by decide +kernel

def part364 : Tree := (.fork .test .test)
theorem part364_ok : walk 473856 19 part364 = true := by decide +kernel

def part368 : Tree := (.discard 2)
theorem part368_ok : walk 47872 17 part368 = true := by decide +kernel

def part369 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part369_ok : walk 113408 18 part369 = true := by decide +kernel

def part370 : Tree := (.fork .test .test)
theorem part370_ok : walk 244480 19 part370 = true := by decide +kernel

def part371 : Tree := (.fork .test .test)
theorem part371_ok : walk 506624 19 part371 = true := by decide +kernel

def part376 : Tree := (.discard 2)
theorem part376_ok : walk 31488 17 part376 = true := by decide +kernel

def part377 : Tree := (.discard 2)
theorem part377_ok : walk 97024 18 part377 = true := by decide +kernel

def part378 : Tree := (.fork .test .test)
theorem part378_ok : walk 228096 19 part378 = true := by decide +kernel

def part379 : Tree := (.fork .test .test)
theorem part379_ok : walk 490240 19 part379 = true := by decide +kernel

def part383 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part383_ok : walk 64256 16 part383 = true := by decide +kernel

def part389 : Tree := (.discard 24)
theorem part389_ok : walk 1792 12 part389 = true := by decide +kernel

def part390 : Tree := (.fork .test .test)
theorem part390_ok : walk 3840 19 part390 = true := by decide +kernel

def part391 : Tree := (.fork .test .test)
theorem part391_ok : walk 265984 19 part391 = true := by decide +kernel

def part393 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part393_ok : walk 134912 18 part393 = true := by decide +kernel

def part395 : Tree := (.fork (.fork (.fork (.discard 391) .test) (.fork (.discard 391) .test)) (.fork (.discard 24) (.fork (.discard 391) .test)))
theorem part395_ok : walk 69376 17 part395 = true := by decide +kernel

def part397 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part397_ok : walk 36608 18 part397 = true := by decide +kernel

def part398 : Tree := (.fork .test .test)
theorem part398_ok : walk 167680 19 part398 = true := by decide +kernel

def part399 : Tree := (.fork .test .test)
theorem part399_ok : walk 429824 19 part399 = true := by decide +kernel

def part402 : Tree := (.fork .test .test)
theorem part402_ok : walk 102144 19 part402 = true := by decide +kernel

def part403 : Tree := (.fork .test .test)
theorem part403_ok : walk 364288 19 part403 = true := by decide +kernel

def part405 : Tree := (.fork .test .test)
theorem part405_ok : walk 233216 19 part405 = true := by decide +kernel

def part406 : Tree := (.fork .test .test)
theorem part406_ok : walk 495360 19 part406 = true := by decide +kernel

def part411 : Tree := (.discard 24)
theorem part411_ok : walk 20224 16 part411 = true := by decide +kernel

def part412 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part412_ok : walk 52992 17 part412 = true := by decide +kernel

def part413 : Tree := (.fork .test .test)
theorem part413_ok : walk 118528 19 part413 = true := by decide +kernel

def part414 : Tree := (.fork .test .test)
theorem part414_ok : walk 380672 19 part414 = true := by decide +kernel

def part416 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part416_ok : walk 249600 18 part416 = true := by decide +kernel

def part421 : Tree := (.discard 2)
theorem part421_ok : walk 12032 17 part421 = true := by decide +kernel

def part422 : Tree := (.fork .test .test)
theorem part422_ok : walk 77568 19 part422 = true := by decide +kernel

def part423 : Tree := (.fork .test .test)
theorem part423_ok : walk 339712 19 part423 = true := by decide +kernel

def part425 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part425_ok : walk 208640 18 part425 = true := by decide +kernel

def part428 : Tree := (.discard 2)
theorem part428_ok : walk 44800 17 part428 = true := by decide +kernel

def part429 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part429_ok : walk 110336 18 part429 = true := by decide +kernel

def part430 : Tree := (.fork .test .test)
theorem part430_ok : walk 241408 19 part430 = true := by decide +kernel

def part431 : Tree := (.fork .test .test)
theorem part431_ok : walk 503552 19 part431 = true := by decide +kernel

def part436 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part436_ok : walk 28416 15 part436 = true := by decide +kernel

def part439 : Tree := (.fork .test .test)
theorem part439_ok : walk 7936 19 part439 = true := by decide +kernel

def part440 : Tree := (.fork .test .test)
theorem part440_ok : walk 270080 19 part440 = true := by decide +kernel

def part442 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part442_ok : walk 139008 18 part442 = true := by decide +kernel

def part444 : Tree := (.fork .test .test)
theorem part444_ok : walk 73472 19 part444 = true := by decide +kernel

def part445 : Tree := (.fork .test .test)
theorem part445_ok : walk 335616 19 part445 = true := by decide +kernel

def part447 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part447_ok : walk 204544 18 part447 = true := by decide +kernel

def part450 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part450_ok : walk 40704 18 part450 = true := by decide +kernel

def part451 : Tree := (.fork .test .test)
theorem part451_ok : walk 171776 19 part451 = true := by decide +kernel

def part452 : Tree := (.fork .test .test)
theorem part452_ok : walk 433920 19 part452 = true := by decide +kernel

def part455 : Tree := (.fork .test .test)
theorem part455_ok : walk 106240 19 part455 = true := by decide +kernel

def part456 : Tree := (.fork .test .test)
theorem part456_ok : walk 368384 19 part456 = true := by decide +kernel

def part458 : Tree := (.fork .test .test)
theorem part458_ok : walk 237312 19 part458 = true := by decide +kernel

def part459 : Tree := (.fork .test .test)
theorem part459_ok : walk 499456 19 part459 = true := by decide +kernel

def part464 : Tree := (.discard 24)
theorem part464_ok : walk 24320 16 part464 = true := by decide +kernel

def part465 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part465_ok : walk 57088 17 part465 = true := by decide +kernel

def part466 : Tree := (.fork .test .test)
theorem part466_ok : walk 122624 19 part466 = true := by decide +kernel

def part467 : Tree := (.fork .test .test)
theorem part467_ok : walk 384768 19 part467 = true := by decide +kernel

def part469 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part469_ok : walk 253696 18 part469 = true := by decide +kernel

def part474 : Tree := (.discard 2)
theorem part474_ok : walk 16128 17 part474 = true := by decide +kernel

def part475 : Tree := (.fork .test .test)
theorem part475_ok : walk 81664 19 part475 = true := by decide +kernel

def part476 : Tree := (.fork .test .test)
theorem part476_ok : walk 343808 19 part476 = true := by decide +kernel

def part478 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part478_ok : walk 212736 18 part478 = true := by decide +kernel

def part481 : Tree := (.discard 2)
theorem part481_ok : walk 48896 17 part481 = true := by decide +kernel

def part482 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part482_ok : walk 114432 18 part482 = true := by decide +kernel

def part483 : Tree := (.fork .test .test)
theorem part483_ok : walk 245504 19 part483 = true := by decide +kernel

def part484 : Tree := (.fork .test .test)
theorem part484_ok : walk 507648 19 part484 = true := by decide +kernel

def part489 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part489_ok : walk 32512 15 part489 = true := by decide +kernel

def part497 : Tree := (.discard 120)
theorem part497_ok : walk 128 9 part497 = true := by decide +kernel

def part498 : Tree := (.discard 24)
theorem part498_ok : walk 384 10 part498 = true := by decide +kernel

def part499 : Tree := (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))))
theorem part499_ok : walk 896 13 part499 = true := by decide +kernel

def part500 : Tree := (.discard 7)
theorem part500_ok : walk 4992 15 part500 = true := by decide +kernel

def part501 : Tree := (.discard 24)
theorem part501_ok : walk 21376 16 part501 = true := by decide +kernel

def part502 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part502_ok : walk 54144 17 part502 = true := by decide +kernel

def part503 : Tree := (.fork .test .test)
theorem part503_ok : walk 119680 19 part503 = true := by decide +kernel

def part504 : Tree := (.fork .test .test)
theorem part504_ok : walk 381824 19 part504 = true := by decide +kernel

def part506 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part506_ok : walk 250752 18 part506 = true := by decide +kernel

def part511 : Tree := (.discard 2)
theorem part511_ok : walk 13184 17 part511 = true := by decide +kernel

def part512 : Tree := (.fork .test .test)
theorem part512_ok : walk 78720 19 part512 = true := by decide +kernel

def part513 : Tree := (.fork .test .test)
theorem part513_ok : walk 340864 19 part513 = true := by decide +kernel

def part515 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part515_ok : walk 209792 18 part515 = true := by decide +kernel

def part518 : Tree := (.discard 2)
theorem part518_ok : walk 45952 17 part518 = true := by decide +kernel

def part519 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part519_ok : walk 111488 18 part519 = true := by decide +kernel

def part520 : Tree := (.fork .test .test)
theorem part520_ok : walk 242560 19 part520 = true := by decide +kernel

def part521 : Tree := (.fork .test .test)
theorem part521_ok : walk 504704 19 part521 = true := by decide +kernel

def part526 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part526_ok : walk 29568 15 part526 = true := by decide +kernel

def part530 : Tree := (.discard 120)
theorem part530_ok : walk 2944 13 part530 = true := by decide +kernel

def part531 : Tree := (.discard 7)
theorem part531_ok : walk 7040 16 part531 = true := by decide +kernel

def part532 : Tree := (.fork (.discard 2) (.fork (.discard 7) .test))
theorem part532_ok : walk 39808 18 part532 = true := by decide +kernel

def part533 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part533_ok : walk 170880 18 part533 = true := by decide +kernel

def part535 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 7) .test)))
theorem part535_ok : walk 105344 17 part535 = true := by decide +kernel

def part538 : Tree := (.discard 2)
theorem part538_ok : walk 23424 18 part538 = true := by decide +kernel

def part539 : Tree := (.fork .test .test)
theorem part539_ok : walk 154496 19 part539 = true := by decide +kernel

def part540 : Tree := (.fork .test .test)
theorem part540_ok : walk 416640 19 part540 = true := by decide +kernel

def part543 : Tree := (.fork .test .test)
theorem part543_ok : walk 88960 19 part543 = true := by decide +kernel

def part544 : Tree := (.fork .test .test)
theorem part544_ok : walk 351104 19 part544 = true := by decide +kernel

def part546 : Tree := (.fork .test .test)
theorem part546_ok : walk 220032 19 part546 = true := by decide +kernel

def part547 : Tree := (.fork .test .test)
theorem part547_ok : walk 482176 19 part547 = true := by decide +kernel

def part551 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part551_ok : walk 56192 17 part551 = true := by decide +kernel

def part552 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part552_ok : walk 121728 18 part552 = true := by decide +kernel

def part553 : Tree := (.fork .test .test)
theorem part553_ok : walk 252800 19 part553 = true := by decide +kernel

def part554 : Tree := (.fork .test .test)
theorem part554_ok : walk 514944 19 part554 = true := by decide +kernel

def part560 : Tree := (.discard 120)
theorem part560_ok : walk 15232 15 part560 = true := by decide +kernel

def part561 : Tree := (.discard 2)
theorem part561_ok : walk 31616 17 part561 = true := by decide +kernel

def part562 : Tree := (.discard 2)
theorem part562_ok : walk 97152 18 part562 = true := by decide +kernel

def part563 : Tree := (.fork .test .test)
theorem part563_ok : walk 228224 19 part563 = true := by decide +kernel

def part564 : Tree := (.fork .test .test)
theorem part564_ok : walk 490368 19 part564 = true := by decide +kernel

def part568 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part568_ok : walk 64384 16 part568 = true := by decide +kernel

def part574 : Tree := (.discard 24)
theorem part574_ok : walk 1920 12 part574 = true := by decide +kernel

def part575 : Tree := (.discard 120)
theorem part575_ok : walk 3968 13 part575 = true := by decide +kernel

def part576 : Tree := (.fork .test .test)
theorem part576_ok : walk 8064 19 part576 = true := by decide +kernel

def part577 : Tree := (.fork .test .test)
theorem part577_ok : walk 270208 19 part577 = true := by decide +kernel

def part579 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part579_ok : walk 139136 18 part579 = true := by decide +kernel

def part581 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork .test .test)))
theorem part581_ok : walk 73600 17 part581 = true := by decide +kernel

def part583 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part583_ok : walk 40832 18 part583 = true := by decide +kernel

def part584 : Tree := (.fork .test .test)
theorem part584_ok : walk 171904 19 part584 = true := by decide +kernel

def part585 : Tree := (.fork .test .test)
theorem part585_ok : walk 434048 19 part585 = true := by decide +kernel

def part588 : Tree := (.discard 120)
theorem part588_ok : walk 106368 18 part588 = true := by decide +kernel

def part589 : Tree := (.fork .test .test)
theorem part589_ok : walk 237440 19 part589 = true := by decide +kernel

def part590 : Tree := (.fork .test .test)
theorem part590_ok : walk 499584 19 part590 = true := by decide +kernel

def part595 : Tree := (.discard 24)
theorem part595_ok : walk 24448 16 part595 = true := by decide +kernel

def part596 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part596_ok : walk 57216 17 part596 = true := by decide +kernel

def part597 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part597_ok : walk 122752 18 part597 = true := by decide +kernel

def part598 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part598_ok : walk 253824 18 part598 = true := by decide +kernel

def part603 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))))
theorem part603_ok : walk 16256 14 part603 = true := by decide +kernel

def part611 : Tree := (.discard 6)
theorem part611_ok : walk 64 9 part611 = true := by decide +kernel

def part612 : Tree := (.discard 24)
theorem part612_ok : walk 320 10 part612 = true := by decide +kernel

def part613 : Tree := (.discard 1)
theorem part613_ok : walk 832 13 part613 = true := by decide +kernel

def part614 : Tree := (.discard 1)
theorem part614_ok : walk 4928 15 part614 = true := by decide +kernel

def part615 : Tree := (.discard 1)
theorem part615_ok : walk 21312 16 part615 = true := by decide +kernel

def part616 : Tree := (.fork (.fork (.discard 16) (.fork (.discard 6) .test)) (.fork (.discard 24) (.fork (.discard 6) .test)))
theorem part616_ok : walk 54080 17 part616 = true := by decide +kernel

def part617 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part617_ok : walk 119616 18 part617 = true := by decide +kernel

def part618 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part618_ok : walk 250688 18 part618 = true := by decide +kernel

def part623 : Tree := (.fork (.discard 16) (.fork .test .test))
theorem part623_ok : walk 13120 18 part623 = true := by decide +kernel

def part624 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part624_ok : walk 144192 18 part624 = true := by decide +kernel

def part626 : Tree := (.fork .test .test)
theorem part626_ok : walk 78656 19 part626 = true := by decide +kernel

def part627 : Tree := (.fork .test .test)
theorem part627_ok : walk 340800 19 part627 = true := by decide +kernel

def part629 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part629_ok : walk 209728 18 part629 = true := by decide +kernel

def part632 : Tree := (.fork (.discard 16) (.fork (.discard 16) .test))
theorem part632_ok : walk 45888 18 part632 = true := by decide +kernel

def part633 : Tree := (.fork .test .test)
theorem part633_ok : walk 176960 19 part633 = true := by decide +kernel

def part634 : Tree := (.fork .test .test)
theorem part634_ok : walk 439104 19 part634 = true := by decide +kernel

def part637 : Tree := (.fork .test .test)
theorem part637_ok : walk 111424 19 part637 = true := by decide +kernel

def part638 : Tree := (.fork .test .test)
theorem part638_ok : walk 373568 19 part638 = true := by decide +kernel

def part640 : Tree := (.fork .test .test)
theorem part640_ok : walk 242496 19 part640 = true := by decide +kernel

def part641 : Tree := (.fork .test .test)
theorem part641_ok : walk 504640 19 part641 = true := by decide +kernel

def part646 : Tree := (.discard 24)
theorem part646_ok : walk 29504 16 part646 = true := by decide +kernel

def part647 : Tree := (.fork (.fork (.discard 16) (.fork (.discard 16) .test)) (.fork (.discard 24) (.fork .test .test)))
theorem part647_ok : walk 62272 17 part647 = true := by decide +kernel

def part648 : Tree := (.fork .test .test)
theorem part648_ok : walk 127808 19 part648 = true := by decide +kernel

def part649 : Tree := (.fork .test .test)
theorem part649_ok : walk 389952 19 part649 = true := by decide +kernel

def part651 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part651_ok : walk 258880 18 part651 = true := by decide +kernel

def part658 : Tree := (.discard 6)
theorem part658_ok : walk 2880 14 part658 = true := by decide +kernel

def part659 : Tree := (.discard 121)
theorem part659_ok : walk 11072 16 part659 = true := by decide +kernel

def part660 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part660_ok : walk 43840 18 part660 = true := by decide +kernel

def part661 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part661_ok : walk 174912 18 part661 = true := by decide +kernel

def part663 : Tree := (.fork (.discard 121) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part663_ok : walk 109376 17 part663 = true := by decide +kernel

def part666 : Tree := (.fork .test .test)
theorem part666_ok : walk 27456 19 part666 = true := by decide +kernel

def part667 : Tree := (.fork .test .test)
theorem part667_ok : walk 289600 19 part667 = true := by decide +kernel

def part669 : Tree := (.fork .test .test)
theorem part669_ok : walk 158528 19 part669 = true := by decide +kernel

def part670 : Tree := (.fork .test .test)
theorem part670_ok : walk 420672 19 part670 = true := by decide +kernel

def part673 : Tree := (.fork .test .test)
theorem part673_ok : walk 92992 19 part673 = true := by decide +kernel

def part674 : Tree := (.fork .test .test)
theorem part674_ok : walk 355136 19 part674 = true := by decide +kernel

def part676 : Tree := (.fork .test .test)
theorem part676_ok : walk 224064 19 part676 = true := by decide +kernel

def part677 : Tree := (.fork .test .test)
theorem part677_ok : walk 486208 19 part677 = true := by decide +kernel

def part681 : Tree := (.fork .test .test)
theorem part681_ok : walk 60224 19 part681 = true := by decide +kernel

def part682 : Tree := (.fork .test .test)
theorem part682_ok : walk 322368 19 part682 = true := by decide +kernel

def part684 : Tree := (.fork .test .test)
theorem part684_ok : walk 191296 19 part684 = true := by decide +kernel

def part685 : Tree := (.fork .test .test)
theorem part685_ok : walk 453440 19 part685 = true := by decide +kernel

def part688 : Tree := (.fork .test .test)
theorem part688_ok : walk 125760 19 part688 = true := by decide +kernel

def part689 : Tree := (.fork .test .test)
theorem part689_ok : walk 387904 19 part689 = true := by decide +kernel

def part691 : Tree := (.fork .test .test)
theorem part691_ok : walk 256832 19 part691 = true := by decide +kernel

def part692 : Tree := (.fork .test .test)
theorem part692_ok : walk 518976 19 part692 = true := by decide +kernel

def part699 : Tree := (.discard 6)
theorem part699_ok : walk 6976 14 part699 = true := by decide +kernel

def part700 : Tree := (.discard 6)
theorem part700_ok : walk 15168 15 part700 = true := by decide +kernel

def part701 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part701_ok : walk 31552 18 part701 = true := by decide +kernel

def part702 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part702_ok : walk 162624 18 part702 = true := by decide +kernel

def part704 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part704_ok : walk 97088 18 part704 = true := by decide +kernel

def part705 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part705_ok : walk 228160 18 part705 = true := by decide +kernel

def part708 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part708_ok : walk 64320 18 part708 = true := by decide +kernel

def part709 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part709_ok : walk 195392 18 part709 = true := by decide +kernel

def part711 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part711_ok : walk 129856 18 part711 = true := by decide +kernel

def part712 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part712_ok : walk 260928 18 part712 = true := by decide +kernel

def part720 : Tree := (.discard 24)
theorem part720_ok : walk 1856 12 part720 = true := by decide +kernel

def part721 : Tree := (.discard 6)
theorem part721_ok : walk 3904 14 part721 = true := by decide +kernel

def part722 : Tree := (.discard 151)
theorem part722_ok : walk 12096 16 part722 = true := by decide +kernel

def part723 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part723_ok : walk 44864 18 part723 = true := by decide +kernel

def part724 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part724_ok : walk 175936 18 part724 = true := by decide +kernel

def part726 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part726_ok : walk 110400 18 part726 = true := by decide +kernel

def part727 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part727_ok : walk 241472 18 part727 = true := by decide +kernel

def part731 : Tree := (.discard 24)
theorem part731_ok : walk 28480 16 part731 = true := by decide +kernel

def part732 : Tree := (.fork .test .test)
theorem part732_ok : walk 61248 19 part732 = true := by decide +kernel

def part733 : Tree := (.fork .test .test)
theorem part733_ok : walk 323392 19 part733 = true := by decide +kernel

def part735 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part735_ok : walk 192320 18 part735 = true := by decide +kernel

def part737 : Tree := (.fork .test .test)
theorem part737_ok : walk 126784 19 part737 = true := by decide +kernel

def part738 : Tree := (.fork .test .test)
theorem part738_ok : walk 388928 19 part738 = true := by decide +kernel

def part740 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part740_ok : walk 257856 18 part740 = true := by decide +kernel

def part746 : Tree := (.discard 6)
theorem part746_ok : walk 8000 14 part746 = true := by decide +kernel

def part747 : Tree := (.discard 6)
theorem part747_ok : walk 16192 15 part747 = true := by decide +kernel

def part748 : Tree := (.discard 24)
theorem part748_ok : walk 32576 16 part748 = true := by decide +kernel

def part749 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part749_ok : walk 65344 18 part749 = true := by decide +kernel

def part750 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part750_ok : walk 196416 18 part750 = true := by decide +kernel

def part752 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part752_ok : walk 130880 18 part752 = true := by decide +kernel

def part753 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part753_ok : walk 261952 18 part753 = true := by decide +kernel

def part764 : Tree := (.discard 1)
theorem part764_ok : walk 192 13 part764 = true := by decide +kernel

def part765 : Tree := (.discard 1)
theorem part765_ok : walk 4288 14 part765 = true := by decide +kernel

def part766 : Tree := (.fork (.fork (.discard 16) (.fork (.discard 24) (.fork .test .test))) (.fork (.discard 126) (.fork (.discard 24) (.fork (.discard 126) .test))))
theorem part766_ok : walk 12480 16 part766 = true := by decide +kernel

def part767 : Tree := (.fork (.discard 16) (.fork (.discard 40) (.fork .test .test)))
theorem part767_ok : walk 45248 17 part767 = true := by decide +kernel

def part768 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part768_ok : walk 110784 17 part768 = true := by decide +kernel

def part771 : Tree := (.discard 24)
theorem part771_ok : walk 28864 16 part771 = true := by decide +kernel

def part772 : Tree := (.fork (.discard 16) (.fork (.discard 24) (.fork .test .test)))
theorem part772_ok : walk 61632 17 part772 = true := by decide +kernel

def part773 : Tree := (.fork .test .test)
theorem part773_ok : walk 127168 19 part773 = true := by decide +kernel

def part774 : Tree := (.fork .test .test)
theorem part774_ok : walk 389312 19 part774 = true := by decide +kernel

def part776 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part776_ok : walk 258240 18 part776 = true := by decide +kernel

def part783 : Tree := (.discard 7)
theorem part783_ok : walk 2240 15 part783 = true := by decide +kernel

def part784 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part784_ok : walk 18624 18 part784 = true := by decide +kernel

def part785 : Tree := (.fork (.fork (.discard 288) .test) (.fork (.discard 7) .test))
theorem part785_ok : walk 149696 18 part785 = true := by decide +kernel

def part787 : Tree := (.fork (.discard 121) (.fork (.discard 288) (.fork (.discard 7) .test)))
theorem part787_ok : walk 84160 17 part787 = true := by decide +kernel

def part789 : Tree := (.fork (.fork (.discard 16) .test) (.fork (.discard 126) .test))
theorem part789_ok : walk 51392 18 part789 = true := by decide +kernel

def part790 : Tree := (.fork .test .test)
theorem part790_ok : walk 182464 19 part790 = true := by decide +kernel

def part791 : Tree := (.fork .test .test)
theorem part791_ok : walk 444608 19 part791 = true := by decide +kernel

def part794 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part794_ok : walk 116928 17 part794 = true := by decide +kernel

def part798 : Tree := (.discard 121)
theorem part798_ok : walk 10432 15 part798 = true := by decide +kernel

def part799 : Tree := (.fork .test .test)
theorem part799_ok : walk 26816 19 part799 = true := by decide +kernel

def part800 : Tree := (.fork .test .test)
theorem part800_ok : walk 288960 19 part800 = true := by decide +kernel

def part802 : Tree := (.fork (.fork (.discard 414) .test) (.fork .test .test))
theorem part802_ok : walk 157888 18 part802 = true := by decide +kernel

def part804 : Tree := (.fork (.fork (.fork (.discard 414) .test) (.fork (.discard 414) .test)) (.fork (.discard 414) (.fork (.discard 414) .test)))
theorem part804_ok : walk 92352 17 part804 = true := by decide +kernel

def part806 : Tree := (.fork (.fork (.discard 16) .test) (.fork .test .test))
theorem part806_ok : walk 59584 18 part806 = true := by decide +kernel

def part807 : Tree := (.fork .test .test)
theorem part807_ok : walk 190656 19 part807 = true := by decide +kernel

def part808 : Tree := (.fork .test .test)
theorem part808_ok : walk 452800 19 part808 = true := by decide +kernel

def part811 : Tree := (.fork .test .test)
theorem part811_ok : walk 125120 19 part811 = true := by decide +kernel

def part812 : Tree := (.fork .test .test)
theorem part812_ok : walk 387264 19 part812 = true := by decide +kernel

def part814 : Tree := (.fork .test .test)
theorem part814_ok : walk 256192 19 part814 = true := by decide +kernel

def part815 : Tree := (.fork .test .test)
theorem part815_ok : walk 518336 19 part815 = true := by decide +kernel

def part822 : Tree := (.discard 126)
theorem part822_ok : walk 6336 14 part822 = true := by decide +kernel

def part823 : Tree := (.discard 126)
theorem part823_ok : walk 14528 15 part823 = true := by decide +kernel

def part824 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part824_ok : walk 30912 18 part824 = true := by decide +kernel

def part825 : Tree := (.fork (.fork (.discard 288) .test) (.fork .test .test))
theorem part825_ok : walk 161984 18 part825 = true := by decide +kernel

def part827 : Tree := (.fork (.discard 126) (.fork (.discard 288) (.fork (.discard 126) .test)))
theorem part827_ok : walk 96448 17 part827 = true := by decide +kernel

def part829 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part829_ok : walk 63680 18 part829 = true := by decide +kernel

def part830 : Tree := (.fork .test .test)
theorem part830_ok : walk 194752 19 part830 = true := by decide +kernel

def part831 : Tree := (.fork .test .test)
theorem part831_ok : walk 456896 19 part831 = true := by decide +kernel

def part834 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part834_ok : walk 129216 17 part834 = true := by decide +kernel

def part841 : Tree := (.discard 24)
theorem part841_ok : walk 1216 12 part841 = true := by decide +kernel

def part842 : Tree := (.discard 126)
theorem part842_ok : walk 3264 15 part842 = true := by decide +kernel

def part843 : Tree := (.discard 24)
theorem part843_ok : walk 19648 16 part843 = true := by decide +kernel

def part844 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part844_ok : walk 52416 18 part844 = true := by decide +kernel

def part845 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part845_ok : walk 183488 18 part845 = true := by decide +kernel

def part847 : Tree := (.fork (.discard 126) (.fork (.discard 24) (.fork (.discard 126) .test)))
theorem part847_ok : walk 117952 17 part847 = true := by decide +kernel

def part851 : Tree := (.discard 126)
theorem part851_ok : walk 11456 15 part851 = true := by decide +kernel

def part852 : Tree := (.discard 24)
theorem part852_ok : walk 27840 16 part852 = true := by decide +kernel

def part853 : Tree := (.fork .test .test)
theorem part853_ok : walk 60608 19 part853 = true := by decide +kernel

def part854 : Tree := (.fork .test .test)
theorem part854_ok : walk 322752 19 part854 = true := by decide +kernel

def part856 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part856_ok : walk 191680 18 part856 = true := by decide +kernel

def part858 : Tree := (.fork (.fork (.fork (.discard 390) .test) (.fork (.discard 390) .test)) (.fork (.discard 24) (.fork (.discard 390) .test)))
theorem part858_ok : walk 126144 17 part858 = true := by decide +kernel

def part863 : Tree := (.discard 126)
theorem part863_ok : walk 7360 14 part863 = true := by decide +kernel

def part864 : Tree := (.discard 126)
theorem part864_ok : walk 15552 15 part864 = true := by decide +kernel

def part865 : Tree := (.discard 24)
theorem part865_ok : walk 31936 16 part865 = true := by decide +kernel

def part866 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part866_ok : walk 64704 18 part866 = true := by decide +kernel

def part867 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part867_ok : walk 195776 18 part867 = true := by decide +kernel

def part869 : Tree := (.fork (.discard 126) (.fork (.discard 24) (.fork (.discard 126) .test)))
theorem part869_ok : walk 130240 17 part869 = true := by decide +kernel

def part877 : Tree := (.discard 1)
theorem part877_ok : walk 704 13 part877 = true := by decide +kernel

def part878 : Tree := (.discard 1)
theorem part878_ok : walk 4800 14 part878 = true := by decide +kernel

def part879 : Tree := (.discard 1)
theorem part879_ok : walk 12992 16 part879 = true := by decide +kernel

def part880 : Tree := (.fork (.discard 16) (.fork (.discard 40) (.fork .test .test)))
theorem part880_ok : walk 45760 17 part880 = true := by decide +kernel

def part881 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part881_ok : walk 111296 17 part881 = true := by decide +kernel

def part884 : Tree := (.fork (.discard 16) (.fork (.discard 25) (.fork .test .test)))
theorem part884_ok : walk 29376 17 part884 = true := by decide +kernel

def part885 : Tree := (.fork .test .test)
theorem part885_ok : walk 94912 19 part885 = true := by decide +kernel

def part886 : Tree := (.fork .test .test)
theorem part886_ok : walk 357056 19 part886 = true := by decide +kernel

def part888 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part888_ok : walk 225984 18 part888 = true := by decide +kernel

def part891 : Tree := (.fork (.discard 16) (.fork (.discard 40) (.fork .test .test)))
theorem part891_ok : walk 62144 17 part891 = true := by decide +kernel

def part892 : Tree := (.fork .test .test)
theorem part892_ok : walk 127680 19 part892 = true := by decide +kernel

def part893 : Tree := (.fork .test .test)
theorem part893_ok : walk 389824 19 part893 = true := by decide +kernel

def part895 : Tree := (.fork .test .test)
theorem part895_ok : walk 258752 19 part895 = true := by decide +kernel

def part896 : Tree := (.fork .test .test)
theorem part896_ok : walk 520896 19 part896 = true := by decide +kernel

def part904 : Tree := (.discard 7)
theorem part904_ok : walk 2752 15 part904 = true := by decide +kernel

def part905 : Tree := (.discard 7)
theorem part905_ok : walk 19136 16 part905 = true := by decide +kernel

def part906 : Tree := (.fork (.discard 16) (.fork (.discard 7) .test))
theorem part906_ok : walk 51904 18 part906 = true := by decide +kernel

def part907 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part907_ok : walk 182976 18 part907 = true := by decide +kernel

def part909 : Tree := (.fork (.discard 121) (.fork (.fork .test .test) (.fork (.discard 7) .test)))
theorem part909_ok : walk 117440 17 part909 = true := by decide +kernel

def part913 : Tree := (.discard 121)
theorem part913_ok : walk 10944 15 part913 = true := by decide +kernel

def part914 : Tree := (.fork (.discard 16) (.fork .test .test))
theorem part914_ok : walk 27328 18 part914 = true := by decide +kernel

def part915 : Tree := (.fork .test .test)
theorem part915_ok : walk 158400 19 part915 = true := by decide +kernel

def part916 : Tree := (.fork .test .test)
theorem part916_ok : walk 420544 19 part916 = true := by decide +kernel

def part919 : Tree := (.fork .test .test)
theorem part919_ok : walk 92864 19 part919 = true := by decide +kernel

def part920 : Tree := (.fork .test .test)
theorem part920_ok : walk 355008 19 part920 = true := by decide +kernel

def part922 : Tree := (.fork .test .test)
theorem part922_ok : walk 223936 19 part922 = true := by decide +kernel

def part923 : Tree := (.fork .test .test)
theorem part923_ok : walk 486080 19 part923 = true := by decide +kernel

def part927 : Tree := (.fork (.discard 16) (.fork (.discard 16) .test))
theorem part927_ok : walk 60096 18 part927 = true := by decide +kernel

def part928 : Tree := (.fork .test .test)
theorem part928_ok : walk 191168 19 part928 = true := by decide +kernel

def part929 : Tree := (.fork .test .test)
theorem part929_ok : walk 453312 19 part929 = true := by decide +kernel

def part932 : Tree := (.fork .test .test)
theorem part932_ok : walk 125632 19 part932 = true := by decide +kernel

def part933 : Tree := (.fork .test .test)
theorem part933_ok : walk 387776 19 part933 = true := by decide +kernel

def part935 : Tree := (.fork .test .test)
theorem part935_ok : walk 256704 19 part935 = true := by decide +kernel

def part936 : Tree := (.fork .test .test)
theorem part936_ok : walk 518848 19 part936 = true := by decide +kernel

def part943 : Tree := (.discard 126)
theorem part943_ok : walk 6848 14 part943 = true := by decide +kernel

def part944 : Tree := (.discard 126)
theorem part944_ok : walk 15040 15 part944 = true := by decide +kernel

def part945 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part945_ok : walk 31424 18 part945 = true := by decide +kernel

def part946 : Tree := (.fork .test .test)
theorem part946_ok : walk 162496 19 part946 = true := by decide +kernel

def part947 : Tree := (.fork .test .test)
theorem part947_ok : walk 424640 19 part947 = true := by decide +kernel

def part950 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part950_ok : walk 96960 17 part950 = true := by decide +kernel

def part952 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part952_ok : walk 64192 18 part952 = true := by decide +kernel

def part953 : Tree := (.fork .test .test)
theorem part953_ok : walk 195264 19 part953 = true := by decide +kernel

def part954 : Tree := (.fork .test .test)
theorem part954_ok : walk 457408 19 part954 = true := by decide +kernel

def part957 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part957_ok : walk 129728 17 part957 = true := by decide +kernel

def part964 : Tree := (.discard 31)
theorem part964_ok : walk 1728 14 part964 = true := by decide +kernel

def part965 : Tree := (.discard 151)
theorem part965_ok : walk 9920 16 part965 = true := by decide +kernel

def part966 : Tree := (.fork (.discard 40) (.fork .test .test))
theorem part966_ok : walk 42688 18 part966 = true := by decide +kernel

def part967 : Tree := (.fork (.discard 40) (.fork .test .test))
theorem part967_ok : walk 173760 18 part967 = true := by decide +kernel

def part969 : Tree := (.fork (.discard 265) (.fork .test .test))
theorem part969_ok : walk 108224 18 part969 = true := by decide +kernel

def part970 : Tree := (.fork (.discard 265) (.fork .test .test))
theorem part970_ok : walk 239296 18 part970 = true := by decide +kernel

def part974 : Tree := (.discard 241)
theorem part974_ok : walk 26304 16 part974 = true := by decide +kernel

def part975 : Tree := (.fork (.discard 40) (.fork .test .test))
theorem part975_ok : walk 59072 18 part975 = true := by decide +kernel

def part976 : Tree := (.fork (.discard 40) (.fork .test .test))
theorem part976_ok : walk 190144 18 part976 = true := by decide +kernel

def part978 : Tree := (.fork .test .test)
theorem part978_ok : walk 124608 19 part978 = true := by decide +kernel

def part979 : Tree := (.fork .test .test)
theorem part979_ok : walk 386752 19 part979 = true := by decide +kernel

def part981 : Tree := (.fork .test .test)
theorem part981_ok : walk 255680 19 part981 = true := by decide +kernel

def part982 : Tree := (.fork .test .test)
theorem part982_ok : walk 517824 19 part982 = true := by decide +kernel

def part989 : Tree := (.discard 126)
theorem part989_ok : walk 5824 15 part989 = true := by decide +kernel

def part990 : Tree := (.discard 31)
theorem part990_ok : walk 22208 16 part990 = true := by decide +kernel

def part991 : Tree := (.fork (.fork (.discard 82) .test) (.fork .test .test))
theorem part991_ok : walk 54976 18 part991 = true := by decide +kernel

def part992 : Tree := (.fork .test .test)
theorem part992_ok : walk 186048 19 part992 = true := by decide +kernel

def part993 : Tree := (.fork .test .test)
theorem part993_ok : walk 448192 19 part993 = true := by decide +kernel

def part996 : Tree := (.fork .test .test)
theorem part996_ok : walk 120512 19 part996 = true := by decide +kernel

def part997 : Tree := (.fork .test .test)
theorem part997_ok : walk 382656 19 part997 = true := by decide +kernel

def part999 : Tree := (.fork .test .test)
theorem part999_ok : walk 251584 19 part999 = true := by decide +kernel

def part1000 : Tree := (.fork .test .test)
theorem part1000_ok : walk 513728 19 part1000 = true := by decide +kernel

def part1006 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1006_ok : walk 14016 18 part1006 = true := by decide +kernel

def part1007 : Tree := (.fork (.fork (.discard 289) .test) (.fork .test .test))
theorem part1007_ok : walk 145088 18 part1007 = true := by decide +kernel

def part1009 : Tree := (.fork (.discard 126) (.fork (.discard 289) (.fork (.discard 126) .test)))
theorem part1009_ok : walk 79552 17 part1009 = true := by decide +kernel

def part1011 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1011_ok : walk 46784 18 part1011 = true := by decide +kernel

def part1012 : Tree := (.fork .test .test)
theorem part1012_ok : walk 177856 19 part1012 = true := by decide +kernel

def part1013 : Tree := (.fork .test .test)
theorem part1013_ok : walk 440000 19 part1013 = true := by decide +kernel

def part1016 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part1016_ok : walk 112320 17 part1016 = true := by decide +kernel

def part1019 : Tree := (.fork (.fork (.discard 82) .test) (.fork .test .test))
theorem part1019_ok : walk 30400 18 part1019 = true := by decide +kernel

def part1020 : Tree := (.fork .test .test)
theorem part1020_ok : walk 161472 19 part1020 = true := by decide +kernel

def part1021 : Tree := (.fork .test .test)
theorem part1021_ok : walk 423616 19 part1021 = true := by decide +kernel

def part1024 : Tree := (.fork .test .test)
theorem part1024_ok : walk 95936 19 part1024 = true := by decide +kernel

def part1025 : Tree := (.fork .test .test)
theorem part1025_ok : walk 358080 19 part1025 = true := by decide +kernel

def part1027 : Tree := (.fork .test .test)
theorem part1027_ok : walk 227008 19 part1027 = true := by decide +kernel

def part1028 : Tree := (.fork .test .test)
theorem part1028_ok : walk 489152 19 part1028 = true := by decide +kernel

def part1032 : Tree := (.fork (.fork (.discard 82) .test) (.fork .test .test))
theorem part1032_ok : walk 63168 18 part1032 = true := by decide +kernel

def part1033 : Tree := (.fork .test .test)
theorem part1033_ok : walk 194240 19 part1033 = true := by decide +kernel

def part1034 : Tree := (.fork .test .test)
theorem part1034_ok : walk 456384 19 part1034 = true := by decide +kernel

def part1037 : Tree := (.fork .test .test)
theorem part1037_ok : walk 128704 19 part1037 = true := by decide +kernel

def part1038 : Tree := (.fork .test .test)
theorem part1038_ok : walk 390848 19 part1038 = true := by decide +kernel

def part1040 : Tree := (.fork .test .test)
theorem part1040_ok : walk 259776 19 part1040 = true := by decide +kernel

def part1041 : Tree := (.fork .test .test)
theorem part1041_ok : walk 521920 19 part1041 = true := by decide +kernel

def part1049 : Tree := (.discard 126)
theorem part1049_ok : walk 3776 15 part1049 = true := by decide +kernel

def part1050 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1050_ok : walk 20160 18 part1050 = true := by decide +kernel

def part1051 : Tree := (.fork (.fork (.discard 295) .test) (.fork (.discard 409) .test))
theorem part1051_ok : walk 151232 18 part1051 = true := by decide +kernel

def part1053 : Tree := (.fork (.discard 126) (.fork (.discard 295) (.fork (.discard 126) .test)))
theorem part1053_ok : walk 85696 17 part1053 = true := by decide +kernel

def part1055 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1055_ok : walk 52928 18 part1055 = true := by decide +kernel

def part1056 : Tree := (.fork .test .test)
theorem part1056_ok : walk 184000 19 part1056 = true := by decide +kernel

def part1057 : Tree := (.fork .test .test)
theorem part1057_ok : walk 446144 19 part1057 = true := by decide +kernel

def part1060 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part1060_ok : walk 118464 17 part1060 = true := by decide +kernel

def part1064 : Tree := (.discard 126)
theorem part1064_ok : walk 11968 15 part1064 = true := by decide +kernel

def part1065 : Tree := (.fork .test .test)
theorem part1065_ok : walk 28352 19 part1065 = true := by decide +kernel

def part1066 : Tree := (.fork .test .test)
theorem part1066_ok : walk 290496 19 part1066 = true := by decide +kernel

def part1068 : Tree := (.fork .test .test)
theorem part1068_ok : walk 159424 19 part1068 = true := by decide +kernel

def part1069 : Tree := (.fork .test .test)
theorem part1069_ok : walk 421568 19 part1069 = true := by decide +kernel

def part1072 : Tree := (.fork .test .test)
theorem part1072_ok : walk 93888 19 part1072 = true := by decide +kernel

def part1073 : Tree := (.fork .test .test)
theorem part1073_ok : walk 356032 19 part1073 = true := by decide +kernel

def part1075 : Tree := (.fork .test .test)
theorem part1075_ok : walk 224960 19 part1075 = true := by decide +kernel

def part1076 : Tree := (.fork .test .test)
theorem part1076_ok : walk 487104 19 part1076 = true := by decide +kernel

def part1080 : Tree := (.fork .test .test)
theorem part1080_ok : walk 61120 19 part1080 = true := by decide +kernel

def part1081 : Tree := (.fork .test .test)
theorem part1081_ok : walk 323264 19 part1081 = true := by decide +kernel

def part1083 : Tree := (.fork .test .test)
theorem part1083_ok : walk 192192 19 part1083 = true := by decide +kernel

def part1084 : Tree := (.fork .test .test)
theorem part1084_ok : walk 454336 19 part1084 = true := by decide +kernel

def part1087 : Tree := (.fork .test .test)
theorem part1087_ok : walk 126656 19 part1087 = true := by decide +kernel

def part1088 : Tree := (.fork .test .test)
theorem part1088_ok : walk 388800 19 part1088 = true := by decide +kernel

def part1090 : Tree := (.fork .test .test)
theorem part1090_ok : walk 257728 19 part1090 = true := by decide +kernel

def part1091 : Tree := (.fork .test .test)
theorem part1091_ok : walk 519872 19 part1091 = true := by decide +kernel

def part1098 : Tree := (.discard 126)
theorem part1098_ok : walk 7872 14 part1098 = true := by decide +kernel

def part1099 : Tree := (.discard 126)
theorem part1099_ok : walk 16064 15 part1099 = true := by decide +kernel

def part1100 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1100_ok : walk 32448 18 part1100 = true := by decide +kernel

def part1101 : Tree := (.fork .test .test)
theorem part1101_ok : walk 163520 19 part1101 = true := by decide +kernel

def part1102 : Tree := (.fork .test .test)
theorem part1102_ok : walk 425664 19 part1102 = true := by decide +kernel

def part1105 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part1105_ok : walk 97984 17 part1105 = true := by decide +kernel

def part1107 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1107_ok : walk 65216 18 part1107 = true := by decide +kernel

def part1108 : Tree := (.fork .test .test)
theorem part1108_ok : walk 196288 19 part1108 = true := by decide +kernel

def part1109 : Tree := (.fork .test .test)
theorem part1109_ok : walk 458432 19 part1109 = true := by decide +kernel

def part1112 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part1112_ok : walk 130752 17 part1112 = true := by decide +kernel

def part1121 : Tree := (.discard 24)
theorem part1121_ok : walk 448 10 part1121 = true := by decide +kernel

def part1122 : Tree := (.discard 1)
theorem part1122_ok : walk 960 13 part1122 = true := by decide +kernel

def part1123 : Tree := (.discard 1)
theorem part1123_ok : walk 5056 14 part1123 = true := by decide +kernel

def part1124 : Tree := (.discard 1)
theorem part1124_ok : walk 13248 15 part1124 = true := by decide +kernel

def part1125 : Tree := (.discard 1)
theorem part1125_ok : walk 29632 16 part1125 = true := by decide +kernel

def part1126 : Tree := (.fork (.discard 16) (.fork (.discard 24) (.fork .test .test)))
theorem part1126_ok : walk 62400 17 part1126 = true := by decide +kernel

def part1127 : Tree := (.fork .test .test)
theorem part1127_ok : walk 127936 19 part1127 = true := by decide +kernel

def part1128 : Tree := (.fork .test .test)
theorem part1128_ok : walk 390080 19 part1128 = true := by decide +kernel

def part1130 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1130_ok : walk 259008 18 part1130 = true := by decide +kernel

def part1137 : Tree := (.discard 7)
theorem part1137_ok : walk 3008 14 part1137 = true := by decide +kernel

def part1138 : Tree := (.discard 121)
theorem part1138_ok : walk 11200 15 part1138 = true := by decide +kernel

def part1139 : Tree := (.discard 121)
theorem part1139_ok : walk 27584 16 part1139 = true := by decide +kernel

def part1140 : Tree := (.discard 16)
theorem part1140_ok : walk 60352 18 part1140 = true := by decide +kernel

def part1141 : Tree := (.fork .test .test)
theorem part1141_ok : walk 191424 19 part1141 = true := by decide +kernel

def part1142 : Tree := (.fork .test .test)
theorem part1142_ok : walk 453568 19 part1142 = true := by decide +kernel

def part1145 : Tree := (.discard 121)
theorem part1145_ok : walk 125888 18 part1145 = true := by decide +kernel

def part1146 : Tree := (.fork .test .test)
theorem part1146_ok : walk 256960 19 part1146 = true := by decide +kernel

def part1147 : Tree := (.fork .test .test)
theorem part1147_ok : walk 519104 19 part1147 = true := by decide +kernel

def part1154 : Tree := (.discard 7)
theorem part1154_ok : walk 7104 15 part1154 = true := by decide +kernel

def part1155 : Tree := (.discard 7)
theorem part1155_ok : walk 23488 16 part1155 = true := by decide +kernel

def part1156 : Tree := (.fork (.discard 16) (.fork (.discard 7) .test))
theorem part1156_ok : walk 56256 18 part1156 = true := by decide +kernel

def part1157 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1157_ok : walk 187328 18 part1157 = true := by decide +kernel

def part1159 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1159_ok : walk 121792 18 part1159 = true := by decide +kernel

def part1160 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1160_ok : walk 252864 18 part1160 = true := by decide +kernel

def part1165 : Tree := (.discard 127)
theorem part1165_ok : walk 15296 16 part1165 = true := by decide +kernel

def part1166 : Tree := (.fork (.discard 16) (.fork (.discard 16) .test))
theorem part1166_ok : walk 48064 18 part1166 = true := by decide +kernel

def part1167 : Tree := (.fork .test .test)
theorem part1167_ok : walk 179136 19 part1167 = true := by decide +kernel

def part1168 : Tree := (.fork .test .test)
theorem part1168_ok : walk 441280 19 part1168 = true := by decide +kernel

def part1171 : Tree := (.fork (.discard 127) (.fork (.fork .test .test) (.fork (.discard 127) .test)))
theorem part1171_ok : walk 113600 17 part1171 = true := by decide +kernel

def part1174 : Tree := (.fork (.discard 16) (.fork .test .test))
theorem part1174_ok : walk 31680 18 part1174 = true := by decide +kernel

def part1175 : Tree := (.fork .test .test)
theorem part1175_ok : walk 162752 19 part1175 = true := by decide +kernel

def part1176 : Tree := (.fork .test .test)
theorem part1176_ok : walk 424896 19 part1176 = true := by decide +kernel

def part1179 : Tree := (.fork .test .test)
theorem part1179_ok : walk 97216 19 part1179 = true := by decide +kernel

def part1180 : Tree := (.fork .test .test)
theorem part1180_ok : walk 359360 19 part1180 = true := by decide +kernel

def part1182 : Tree := (.fork .test .test)
theorem part1182_ok : walk 228288 19 part1182 = true := by decide +kernel

def part1183 : Tree := (.fork .test .test)
theorem part1183_ok : walk 490432 19 part1183 = true := by decide +kernel

def part1187 : Tree := (.fork (.discard 16) (.fork (.discard 16) .test))
theorem part1187_ok : walk 64448 18 part1187 = true := by decide +kernel

def part1188 : Tree := (.fork .test .test)
theorem part1188_ok : walk 195520 19 part1188 = true := by decide +kernel

def part1189 : Tree := (.fork .test .test)
theorem part1189_ok : walk 457664 19 part1189 = true := by decide +kernel

def part1192 : Tree := (.fork .test .test)
theorem part1192_ok : walk 129984 19 part1192 = true := by decide +kernel

def part1193 : Tree := (.fork .test .test)
theorem part1193_ok : walk 392128 19 part1193 = true := by decide +kernel

def part1195 : Tree := (.fork .test .test)
theorem part1195_ok : walk 261056 19 part1195 = true := by decide +kernel

def part1196 : Tree := (.fork .test .test)
theorem part1196_ok : walk 523200 19 part1196 = true := by decide +kernel

def part1205 : Tree := (.discard 24)
theorem part1205_ok : walk 1984 12 part1205 = true := by decide +kernel

def part1206 : Tree := (.discard 151)
theorem part1206_ok : walk 4032 15 part1206 = true := by decide +kernel

def part1207 : Tree := (.discard 24)
theorem part1207_ok : walk 20416 16 part1207 = true := by decide +kernel

def part1208 : Tree := (.fork .test .test)
theorem part1208_ok : walk 53184 19 part1208 = true := by decide +kernel

def part1209 : Tree := (.fork .test .test)
theorem part1209_ok : walk 315328 19 part1209 = true := by decide +kernel

def part1211 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1211_ok : walk 184256 18 part1211 = true := by decide +kernel

def part1213 : Tree := (.fork .test .test)
theorem part1213_ok : walk 118720 19 part1213 = true := by decide +kernel

def part1214 : Tree := (.fork .test .test)
theorem part1214_ok : walk 380864 19 part1214 = true := by decide +kernel

def part1216 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1216_ok : walk 249792 18 part1216 = true := by decide +kernel

def part1221 : Tree := (.discard 151)
theorem part1221_ok : walk 12224 16 part1221 = true := by decide +kernel

def part1222 : Tree := (.fork .test .test)
theorem part1222_ok : walk 44992 19 part1222 = true := by decide +kernel

def part1223 : Tree := (.fork .test .test)
theorem part1223_ok : walk 307136 19 part1223 = true := by decide +kernel

def part1225 : Tree := (.fork .test .test)
theorem part1225_ok : walk 176064 19 part1225 = true := by decide +kernel

def part1226 : Tree := (.fork .test .test)
theorem part1226_ok : walk 438208 19 part1226 = true := by decide +kernel

def part1229 : Tree := (.fork .test .test)
theorem part1229_ok : walk 110528 19 part1229 = true := by decide +kernel

def part1230 : Tree := (.fork .test .test)
theorem part1230_ok : walk 372672 19 part1230 = true := by decide +kernel

def part1232 : Tree := (.fork .test .test)
theorem part1232_ok : walk 241600 19 part1232 = true := by decide +kernel

def part1233 : Tree := (.fork .test .test)
theorem part1233_ok : walk 503744 19 part1233 = true := by decide +kernel

def part1238 : Tree := (.discard 24)
theorem part1238_ok : walk 28608 16 part1238 = true := by decide +kernel

def part1239 : Tree := (.fork .test .test)
theorem part1239_ok : walk 61376 19 part1239 = true := by decide +kernel

def part1240 : Tree := (.fork .test .test)
theorem part1240_ok : walk 323520 19 part1240 = true := by decide +kernel

def part1242 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1242_ok : walk 192448 18 part1242 = true := by decide +kernel

def part1244 : Tree := (.fork .test .test)
theorem part1244_ok : walk 126912 19 part1244 = true := by decide +kernel

def part1245 : Tree := (.fork .test .test)
theorem part1245_ok : walk 389056 19 part1245 = true := by decide +kernel

def part1247 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1247_ok : walk 257984 18 part1247 = true := by decide +kernel

def part1253 : Tree := (.discard 361)
theorem part1253_ok : walk 8128 15 part1253 = true := by decide +kernel

def part1254 : Tree := (.discard 24)
theorem part1254_ok : walk 24512 16 part1254 = true := by decide +kernel

def part1255 : Tree := (.fork .test .test)
theorem part1255_ok : walk 57280 19 part1255 = true := by decide +kernel

def part1256 : Tree := (.fork .test .test)
theorem part1256_ok : walk 319424 19 part1256 = true := by decide +kernel

def part1258 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1258_ok : walk 188352 18 part1258 = true := by decide +kernel

def part1260 : Tree := (.fork .test .test)
theorem part1260_ok : walk 122816 19 part1260 = true := by decide +kernel

def part1261 : Tree := (.fork .test .test)
theorem part1261_ok : walk 384960 19 part1261 = true := by decide +kernel

def part1263 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1263_ok : walk 253888 18 part1263 = true := by decide +kernel

def part1268 : Tree := (.fork .test .test)
theorem part1268_ok : walk 16320 19 part1268 = true := by decide +kernel

def part1269 : Tree := (.fork .test .test)
theorem part1269_ok : walk 278464 19 part1269 = true := by decide +kernel

def part1271 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1271_ok : walk 147392 18 part1271 = true := by decide +kernel

def part1273 : Tree := (.fork (.fork (.fork (.discard 391) .test) (.fork (.discard 391) .test)) (.fork (.discard 24) (.fork (.discard 391) .test)))
theorem part1273_ok : walk 81856 17 part1273 = true := by decide +kernel

def part1275 : Tree := (.fork .test .test)
theorem part1275_ok : walk 49088 19 part1275 = true := by decide +kernel

def part1276 : Tree := (.fork .test .test)
theorem part1276_ok : walk 311232 19 part1276 = true := by decide +kernel

def part1278 : Tree := (.fork .test .test)
theorem part1278_ok : walk 180160 19 part1278 = true := by decide +kernel

def part1279 : Tree := (.fork .test .test)
theorem part1279_ok : walk 442304 19 part1279 = true := by decide +kernel

def part1282 : Tree := (.fork .test .test)
theorem part1282_ok : walk 114624 19 part1282 = true := by decide +kernel

def part1283 : Tree := (.fork .test .test)
theorem part1283_ok : walk 376768 19 part1283 = true := by decide +kernel

def part1285 : Tree := (.fork .test .test)
theorem part1285_ok : walk 245696 19 part1285 = true := by decide +kernel

def part1286 : Tree := (.fork .test .test)
theorem part1286_ok : walk 507840 19 part1286 = true := by decide +kernel

def part1291 : Tree := (.discard 24)
theorem part1291_ok : walk 32704 16 part1291 = true := by decide +kernel

def part1292 : Tree := (.fork .test .test)
theorem part1292_ok : walk 65472 19 part1292 = true := by decide +kernel

def part1293 : Tree := (.fork .test .test)
theorem part1293_ok : walk 327616 19 part1293 = true := by decide +kernel

def part1295 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1295_ok : walk 196544 18 part1295 = true := by decide +kernel

def part1297 : Tree := (.fork .test .test)
theorem part1297_ok : walk 131008 19 part1297 = true := by decide +kernel

def part1298 : Tree := (.fork .test .test)
theorem part1298_ok : walk 393152 19 part1298 = true := by decide +kernel

def part1300 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1300_ok : walk 262080 18 part1300 = true := by decide +kernel

def part1313 : Tree := (.discard 120)
theorem part1313_ok : walk 32 7 part1313 = true := by decide +kernel

def part1314 : Tree := (.discard 6)
theorem part1314_ok : walk 96 8 part1314 = true := by decide +kernel

def part1315 : Tree := (.discard 6)
theorem part1315_ok : walk 224 9 part1315 = true := by decide +kernel

def part1316 : Tree := (.discard 1)
theorem part1316_ok : walk 480 12 part1316 = true := by decide +kernel

def part1317 : Tree := (.discard 1)
theorem part1317_ok : walk 2528 13 part1317 = true := by decide +kernel

def part1318 : Tree := (.discard 1)
theorem part1318_ok : walk 6624 14 part1318 = true := by decide +kernel

def part1319 : Tree := (.discard 1)
theorem part1319_ok : walk 14816 15 part1319 = true := by decide +kernel

def part1320 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1320_ok : walk 31200 18 part1320 = true := by decide +kernel

def part1321 : Tree := (.fork (.fork (.discard 288) .test) (.fork (.discard 6) .test))
theorem part1321_ok : walk 162272 18 part1321 = true := by decide +kernel

def part1323 : Tree := (.fork (.discard 120) (.fork (.discard 288) (.fork (.discard 6) .test)))
theorem part1323_ok : walk 96736 17 part1323 = true := by decide +kernel

def part1325 : Tree := (.fork (.fork (.discard 16) .test) (.fork (.discard 6) .test))
theorem part1325_ok : walk 63968 18 part1325 = true := by decide +kernel

def part1326 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1326_ok : walk 195040 18 part1326 = true := by decide +kernel

def part1328 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part1328_ok : walk 129504 17 part1328 = true := by decide +kernel

def part1335 : Tree := (.discard 25)
theorem part1335_ok : walk 1504 13 part1335 = true := by decide +kernel

def part1336 : Tree := (.discard 25)
theorem part1336_ok : walk 5600 14 part1336 = true := by decide +kernel

def part1337 : Tree := (.discard 25)
theorem part1337_ok : walk 13792 16 part1337 = true := by decide +kernel

def part1338 : Tree := (.fork (.fork .test .test) (.fork (.discard 126) .test))
theorem part1338_ok : walk 46560 18 part1338 = true := by decide +kernel

def part1339 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part1339_ok : walk 177632 18 part1339 = true := by decide +kernel

def part1341 : Tree := (.fork (.discard 126) (.fork (.discard 25) (.fork (.discard 126) .test)))
theorem part1341_ok : walk 112096 17 part1341 = true := by decide +kernel

def part1344 : Tree := (.discard 25)
theorem part1344_ok : walk 30176 16 part1344 = true := by decide +kernel

def part1345 : Tree := (.fork .test .test)
theorem part1345_ok : walk 62944 19 part1345 = true := by decide +kernel

def part1346 : Tree := (.fork .test .test)
theorem part1346_ok : walk 325088 19 part1346 = true := by decide +kernel

def part1348 : Tree := (.fork (.fork (.discard 288) .test) (.fork .test .test))
theorem part1348_ok : walk 194016 18 part1348 = true := by decide +kernel

def part1350 : Tree := (.fork (.fork (.discard 288) (.fork .test .test)) (.fork (.discard 288) (.fork (.discard 288) .test)))
theorem part1350_ok : walk 128480 17 part1350 = true := by decide +kernel

def part1356 : Tree := (.discard 120)
theorem part1356_ok : walk 3552 13 part1356 = true := by decide +kernel

def part1357 : Tree := (.discard 6)
theorem part1357_ok : walk 7648 14 part1357 = true := by decide +kernel

def part1358 : Tree := (.discard 6)
theorem part1358_ok : walk 15840 15 part1358 = true := by decide +kernel

def part1359 : Tree := (.discard 288)
theorem part1359_ok : walk 32224 16 part1359 = true := by decide +kernel

def part1360 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1360_ok : walk 64992 18 part1360 = true := by decide +kernel

def part1361 : Tree := (.fork (.fork (.discard 288) .test) (.fork (.discard 6) .test))
theorem part1361_ok : walk 196064 18 part1361 = true := by decide +kernel

def part1363 : Tree := (.fork (.discard 120) (.fork (.discard 288) (.fork (.discard 6) .test)))
theorem part1363_ok : walk 130528 17 part1363 = true := by decide +kernel

def part1371 : Tree := (.discard 1)
theorem part1371_ok : walk 992 12 part1371 = true := by decide +kernel

def part1372 : Tree := (.discard 1)
theorem part1372_ok : walk 3040 13 part1372 = true := by decide +kernel

def part1373 : Tree := (.discard 1)
theorem part1373_ok : walk 7136 14 part1373 = true := by decide +kernel

def part1374 : Tree := (.discard 1)
theorem part1374_ok : walk 15328 15 part1374 = true := by decide +kernel

def part1375 : Tree := (.discard 1)
theorem part1375_ok : walk 31712 16 part1375 = true := by decide +kernel

def part1376 : Tree := (.fork (.discard 16) (.fork (.discard 6) .test))
theorem part1376_ok : walk 64480 18 part1376 = true := by decide +kernel

def part1377 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1377_ok : walk 195552 18 part1377 = true := by decide +kernel

def part1379 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part1379_ok : walk 130016 17 part1379 = true := by decide +kernel

def part1386 : Tree := (.discard 25)
theorem part1386_ok : walk 2016 13 part1386 = true := by decide +kernel

def part1387 : Tree := (.discard 25)
theorem part1387_ok : walk 6112 14 part1387 = true := by decide +kernel

def part1388 : Tree := (.discard 25)
theorem part1388_ok : walk 14304 15 part1388 = true := by decide +kernel

def part1389 : Tree := (.discard 25)
theorem part1389_ok : walk 30688 16 part1389 = true := by decide +kernel

def part1390 : Tree := (.fork .test .test)
theorem part1390_ok : walk 63456 19 part1390 = true := by decide +kernel

def part1391 : Tree := (.fork .test .test)
theorem part1391_ok : walk 325600 19 part1391 = true := by decide +kernel

def part1393 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part1393_ok : walk 194528 18 part1393 = true := by decide +kernel

def part1395 : Tree := (.fork .test .test)
theorem part1395_ok : walk 128992 19 part1395 = true := by decide +kernel

def part1396 : Tree := (.fork .test .test)
theorem part1396_ok : walk 391136 19 part1396 = true := by decide +kernel

def part1398 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part1398_ok : walk 260064 18 part1398 = true := by decide +kernel

def part1405 : Tree := (.discard 120)
theorem part1405_ok : walk 4064 13 part1405 = true := by decide +kernel

def part1406 : Tree := (.discard 6)
theorem part1406_ok : walk 8160 14 part1406 = true := by decide +kernel

def part1407 : Tree := (.discard 6)
theorem part1407_ok : walk 16352 15 part1407 = true := by decide +kernel

def part1408 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1408_ok : walk 32736 18 part1408 = true := by decide +kernel

def part1409 : Tree := (.fork (.fork (.discard 289) .test) (.fork (.discard 6) .test))
theorem part1409_ok : walk 163808 18 part1409 = true := by decide +kernel

def part1411 : Tree := (.fork (.discard 120) (.fork (.discard 289) (.fork (.discard 6) .test)))
theorem part1411_ok : walk 98272 17 part1411 = true := by decide +kernel

def part1413 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1413_ok : walk 65504 18 part1413 = true := by decide +kernel

def part1414 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1414_ok : walk 196576 18 part1414 = true := by decide +kernel

def part1416 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part1416_ok : walk 131040 17 part1416 = true := by decide +kernel

def part1429 : Tree := (.discard 24)
theorem part1429_ok : walk 16 6 part1429 = true := by decide +kernel

def part1430 : Tree := (.discard 120)
theorem part1430_ok : walk 48 7 part1430 = true := by decide +kernel

def part1431 : Tree := (.discard 6)
theorem part1431_ok : walk 112 8 part1431 = true := by decide +kernel

def part1432 : Tree := (.discard 6)
theorem part1432_ok : walk 240 9 part1432 = true := by decide +kernel

def part1433 : Tree := (.discard 24)
theorem part1433_ok : walk 496 10 part1433 = true := by decide +kernel

def part1434 : Tree := (.discard 1)
theorem part1434_ok : walk 1008 11 part1434 = true := by decide +kernel

def part1435 : Tree := (.discard 1)
theorem part1435_ok : walk 2032 12 part1435 = true := by decide +kernel

def part1436 : Tree := (.discard 1)
theorem part1436_ok : walk 4080 13 part1436 = true := by decide +kernel

def part1437 : Tree := (.discard 1)
theorem part1437_ok : walk 8176 14 part1437 = true := by decide +kernel

def part1438 : Tree := (.discard 1)
theorem part1438_ok : walk 16368 15 part1438 = true := by decide +kernel

def part1439 : Tree := (.discard 1)
theorem part1439_ok : walk 32752 16 part1439 = true := by decide +kernel

def part1440 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1440_ok : walk 65520 18 part1440 = true := by decide +kernel

def part1441 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part1441_ok : walk 196592 18 part1441 = true := by decide +kernel

def part1443 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork (.discard 6) .test)))
theorem part1443_ok : walk 131056 17 part1443 = true := by decide +kernel

def part1457 : Tree := (.discard 2)
theorem part1457_ok : walk 8 7 part1457 = true := by decide +kernel

def part1458 : Tree := (.discard 6)
theorem part1458_ok : walk 72 9 part1458 = true := by decide +kernel

def part1459 : Tree := (.discard 24)
theorem part1459_ok : walk 328 10 part1459 = true := by decide +kernel

def part1460 : Tree := (.discard 1)
theorem part1460_ok : walk 840 13 part1460 = true := by decide +kernel

def part1461 : Tree := (.discard 1)
theorem part1461_ok : walk 4936 15 part1461 = true := by decide +kernel

def part1462 : Tree := (.discard 1)
theorem part1462_ok : walk 21320 16 part1462 = true := by decide +kernel

def part1463 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part1463_ok : walk 54088 17 part1463 = true := by decide +kernel

def part1464 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1464_ok : walk 119624 18 part1464 = true := by decide +kernel

def part1465 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part1465_ok : walk 250696 18 part1465 = true := by decide +kernel

def part1470 : Tree := (.discard 2)
theorem part1470_ok : walk 13128 17 part1470 = true := by decide +kernel

def part1471 : Tree := (.fork .test .test)
theorem part1471_ok : walk 78664 19 part1471 = true := by decide +kernel

def part1472 : Tree := (.fork .test .test)
theorem part1472_ok : walk 340808 19 part1472 = true := by decide +kernel

def part1474 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1474_ok : walk 209736 18 part1474 = true := by decide +kernel

def part1477 : Tree := (.discard 2)
theorem part1477_ok : walk 45896 17 part1477 = true := by decide +kernel

def part1478 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part1478_ok : walk 111432 18 part1478 = true := by decide +kernel

def part1479 : Tree := (.fork .test .test)
theorem part1479_ok : walk 242504 19 part1479 = true := by decide +kernel

def part1480 : Tree := (.fork .test .test)
theorem part1480_ok : walk 504648 19 part1480 = true := by decide +kernel

def part1485 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1485_ok : walk 29512 15 part1485 = true := by decide +kernel

def part1489 : Tree := (.discard 6)
theorem part1489_ok : walk 2888 14 part1489 = true := by decide +kernel

def part1490 : Tree := (.discard 2)
theorem part1490_ok : walk 11080 17 part1490 = true := by decide +kernel

def part1491 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1491_ok : walk 76616 18 part1491 = true := by decide +kernel

def part1492 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1492_ok : walk 207688 18 part1492 = true := by decide +kernel

def part1495 : Tree := (.discard 2)
theorem part1495_ok : walk 43848 17 part1495 = true := by decide +kernel

def part1496 : Tree := (.fork (.discard 2) (.fork (.discard 6) .test))
theorem part1496_ok : walk 109384 18 part1496 = true := by decide +kernel

def part1497 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1497_ok : walk 240456 18 part1497 = true := by decide +kernel

def part1501 : Tree := (.discard 2)
theorem part1501_ok : walk 27464 17 part1501 = true := by decide +kernel

def part1502 : Tree := (.discard 2)
theorem part1502_ok : walk 93000 18 part1502 = true := by decide +kernel

def part1503 : Tree := (.fork .test .test)
theorem part1503_ok : walk 224072 19 part1503 = true := by decide +kernel

def part1504 : Tree := (.fork .test .test)
theorem part1504_ok : walk 486216 19 part1504 = true := by decide +kernel

def part1508 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1508_ok : walk 60232 16 part1508 = true := by decide +kernel

def part1512 : Tree := (.discard 6)
theorem part1512_ok : walk 6984 14 part1512 = true := by decide +kernel

def part1513 : Tree := (.discard 6)
theorem part1513_ok : walk 15176 15 part1513 = true := by decide +kernel

def part1514 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork .test .test) (.fork (.discard 6) .test))))
theorem part1514_ok : walk 31560 16 part1514 = true := by decide +kernel

def part1515 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))
theorem part1515_ok : walk 64328 16 part1515 = true := by decide +kernel

def part1521 : Tree := (.discard 24)
theorem part1521_ok : walk 1864 12 part1521 = true := by decide +kernel

def part1522 : Tree := (.discard 6)
theorem part1522_ok : walk 3912 14 part1522 = true := by decide +kernel

def part1523 : Tree := (.discard 2)
theorem part1523_ok : walk 12104 17 part1523 = true := by decide +kernel

def part1524 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1524_ok : walk 77640 18 part1524 = true := by decide +kernel

def part1525 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part1525_ok : walk 208712 18 part1525 = true := by decide +kernel

def part1528 : Tree := (.discard 2)
theorem part1528_ok : walk 44872 17 part1528 = true := by decide +kernel

def part1529 : Tree := (.fork (.discard 2) (.fork (.discard 6) .test))
theorem part1529_ok : walk 110408 18 part1529 = true := by decide +kernel

def part1530 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part1530_ok : walk 241480 18 part1530 = true := by decide +kernel

def part1534 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1534_ok : walk 28488 15 part1534 = true := by decide +kernel

def part1537 : Tree := (.fork (.discard 6) (.fork (.discard 6) (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))))))
theorem part1537_ok : walk 8008 13 part1537 = true := by decide +kernel

def part1543 : Tree := (.discard 1)
theorem part1543_ok : walk 200 13 part1543 = true := by decide +kernel

def part1544 : Tree := (.discard 1)
theorem part1544_ok : walk 4296 14 part1544 = true := by decide +kernel

def part1545 : Tree := (.fork (.discard 2) (.fork (.discard 129) (.fork (.discard 24) (.fork .test .test))))
theorem part1545_ok : walk 12488 16 part1545 = true := by decide +kernel

def part1546 : Tree := (.discard 2)
theorem part1546_ok : walk 45256 17 part1546 = true := by decide +kernel

def part1547 : Tree := (.discard 129)
theorem part1547_ok : walk 110792 18 part1547 = true := by decide +kernel

def part1548 : Tree := (.fork .test .test)
theorem part1548_ok : walk 241864 19 part1548 = true := by decide +kernel

def part1549 : Tree := (.fork .test .test)
theorem part1549_ok : walk 504008 19 part1549 = true := by decide +kernel

def part1554 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1554_ok : walk 28872 15 part1554 = true := by decide +kernel

def part1558 : Tree := (.discard 7)
theorem part1558_ok : walk 2248 15 part1558 = true := by decide +kernel

def part1559 : Tree := (.fork (.discard 2) (.fork (.fork (.discard 301) .test) (.fork (.discard 7) .test)))
theorem part1559_ok : walk 18632 17 part1559 = true := by decide +kernel

def part1560 : Tree := (.fork (.fork (.discard 301) .test) (.fork (.discard 7) .test))
theorem part1560_ok : walk 84168 18 part1560 = true := by decide +kernel

def part1561 : Tree := (.fork (.fork (.discard 301) .test) (.fork (.discard 7) .test))
theorem part1561_ok : walk 215240 18 part1561 = true := by decide +kernel

def part1564 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1564_ok : walk 51400 17 part1564 = true := by decide +kernel

def part1565 : Tree := (.fork (.fork (.discard 137) .test) (.fork (.discard 137) .test))
theorem part1565_ok : walk 116936 18 part1565 = true := by decide +kernel

def part1566 : Tree := (.fork .test .test)
theorem part1566_ok : walk 248008 19 part1566 = true := by decide +kernel

def part1567 : Tree := (.fork .test .test)
theorem part1567_ok : walk 510152 19 part1567 = true := by decide +kernel

def part1573 : Tree := (.fork (.discard 2) (.fork (.discard 129) (.fork (.fork (.discard 301) .test) (.fork .test .test))))
theorem part1573_ok : walk 10440 16 part1573 = true := by decide +kernel

def part1574 : Tree := (.discard 2)
theorem part1574_ok : walk 43208 17 part1574 = true := by decide +kernel

def part1575 : Tree := (.discard 129)
theorem part1575_ok : walk 108744 18 part1575 = true := by decide +kernel

def part1576 : Tree := (.fork .test .test)
theorem part1576_ok : walk 239816 19 part1576 = true := by decide +kernel

def part1577 : Tree := (.fork .test .test)
theorem part1577_ok : walk 501960 19 part1577 = true := by decide +kernel

def part1582 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork (.discard 301) .test) (.fork .test .test))))
theorem part1582_ok : walk 26824 16 part1582 = true := by decide +kernel

def part1583 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1583_ok : walk 59592 16 part1583 = true := by decide +kernel

def part1587 : Tree := (.discard 7)
theorem part1587_ok : walk 6344 15 part1587 = true := by decide +kernel

def part1588 : Tree := (.fork (.discard 2) (.fork (.fork (.discard 301) .test) (.fork .test .test)))
theorem part1588_ok : walk 22728 17 part1588 = true := by decide +kernel

def part1589 : Tree := (.fork (.fork (.discard 135) .test) (.fork (.discard 135) .test))
theorem part1589_ok : walk 88264 18 part1589 = true := by decide +kernel

def part1590 : Tree := (.fork (.fork (.discard 301) .test) (.fork .test .test))
theorem part1590_ok : walk 219336 18 part1590 = true := by decide +kernel

def part1593 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1593_ok : walk 55496 17 part1593 = true := by decide +kernel

def part1594 : Tree := (.fork (.fork (.discard 135) .test) (.fork (.discard 135) .test))
theorem part1594_ok : walk 121032 18 part1594 = true := by decide +kernel

def part1595 : Tree := (.fork .test .test)
theorem part1595_ok : walk 252104 19 part1595 = true := by decide +kernel

def part1596 : Tree := (.fork .test .test)
theorem part1596_ok : walk 514248 19 part1596 = true := by decide +kernel

def part1602 : Tree := (.fork (.discard 2) (.fork (.discard 129) (.fork (.fork (.discard 301) .test) (.fork .test .test))))
theorem part1602_ok : walk 14536 16 part1602 = true := by decide +kernel

def part1603 : Tree := (.discard 2)
theorem part1603_ok : walk 47304 17 part1603 = true := by decide +kernel

def part1604 : Tree := (.discard 129)
theorem part1604_ok : walk 112840 18 part1604 = true := by decide +kernel

def part1605 : Tree := (.fork .test .test)
theorem part1605_ok : walk 243912 19 part1605 = true := by decide +kernel

def part1606 : Tree := (.fork .test .test)
theorem part1606_ok : walk 506056 19 part1606 = true := by decide +kernel

def part1611 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork (.discard 301) .test) (.fork .test .test))))
theorem part1611_ok : walk 30920 16 part1611 = true := by decide +kernel

def part1612 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1612_ok : walk 63688 16 part1612 = true := by decide +kernel

def part1618 : Tree := (.discard 24)
theorem part1618_ok : walk 1224 12 part1618 = true := by decide +kernel

def part1619 : Tree := (.fork (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test)) (.fork (.discard 24) (.fork (.discard 378) .test)))
theorem part1619_ok : walk 3272 17 part1619 = true := by decide +kernel

def part1620 : Tree := (.fork (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test)) (.fork (.discard 24) (.fork (.discard 378) .test)))
theorem part1620_ok : walk 68808 17 part1620 = true := by decide +kernel

def part1622 : Tree := (.discard 181)
theorem part1622_ok : walk 36040 18 part1622 = true := by decide +kernel

def part1623 : Tree := (.fork .test .test)
theorem part1623_ok : walk 167112 19 part1623 = true := by decide +kernel

def part1624 : Tree := (.fork .test .test)
theorem part1624_ok : walk 429256 19 part1624 = true := by decide +kernel

def part1627 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1627_ok : walk 101576 18 part1627 = true := by decide +kernel

def part1628 : Tree := (.fork .test .test)
theorem part1628_ok : walk 232648 19 part1628 = true := by decide +kernel

def part1629 : Tree := (.fork .test .test)
theorem part1629_ok : walk 494792 19 part1629 = true := by decide +kernel

def part1634 : Tree := (.discard 24)
theorem part1634_ok : walk 19656 16 part1634 = true := by decide +kernel

def part1635 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1635_ok : walk 52424 17 part1635 = true := by decide +kernel

def part1636 : Tree := (.fork .test .test)
theorem part1636_ok : walk 117960 19 part1636 = true := by decide +kernel

def part1637 : Tree := (.fork .test .test)
theorem part1637_ok : walk 380104 19 part1637 = true := by decide +kernel

def part1639 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1639_ok : walk 249032 18 part1639 = true := by decide +kernel

def part1644 : Tree := (.discard 2)
theorem part1644_ok : walk 11464 17 part1644 = true := by decide +kernel

def part1645 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1645_ok : walk 77000 18 part1645 = true := by decide +kernel

def part1646 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1646_ok : walk 208072 18 part1646 = true := by decide +kernel

def part1649 : Tree := (.discard 2)
theorem part1649_ok : walk 44232 17 part1649 = true := by decide +kernel

def part1650 : Tree := (.fork (.discard 2) (.fork (.discard 181) .test))
theorem part1650_ok : walk 109768 18 part1650 = true := by decide +kernel

def part1651 : Tree := (.fork .test .test)
theorem part1651_ok : walk 240840 19 part1651 = true := by decide +kernel

def part1652 : Tree := (.fork .test .test)
theorem part1652_ok : walk 502984 19 part1652 = true := by decide +kernel

def part1657 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1657_ok : walk 27848 15 part1657 = true := by decide +kernel

def part1660 : Tree := (.fork (.discard 181) (.fork (.discard 24) (.fork (.discard 403) .test)))
theorem part1660_ok : walk 7368 17 part1660 = true := by decide +kernel

def part1661 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1661_ok : walk 72904 18 part1661 = true := by decide +kernel

def part1662 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1662_ok : walk 203976 18 part1662 = true := by decide +kernel

def part1665 : Tree := (.discard 181)
theorem part1665_ok : walk 40136 18 part1665 = true := by decide +kernel

def part1666 : Tree := (.fork .test .test)
theorem part1666_ok : walk 171208 19 part1666 = true := by decide +kernel

def part1667 : Tree := (.fork .test .test)
theorem part1667_ok : walk 433352 19 part1667 = true := by decide +kernel

def part1670 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1670_ok : walk 105672 18 part1670 = true := by decide +kernel

def part1671 : Tree := (.fork .test .test)
theorem part1671_ok : walk 236744 19 part1671 = true := by decide +kernel

def part1672 : Tree := (.fork .test .test)
theorem part1672_ok : walk 498888 19 part1672 = true := by decide +kernel

def part1677 : Tree := (.discard 24)
theorem part1677_ok : walk 23752 16 part1677 = true := by decide +kernel

def part1678 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1678_ok : walk 56520 17 part1678 = true := by decide +kernel

def part1679 : Tree := (.fork .test .test)
theorem part1679_ok : walk 122056 19 part1679 = true := by decide +kernel

def part1680 : Tree := (.fork .test .test)
theorem part1680_ok : walk 384200 19 part1680 = true := by decide +kernel

def part1682 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1682_ok : walk 253128 18 part1682 = true := by decide +kernel

def part1687 : Tree := (.discard 2)
theorem part1687_ok : walk 15560 17 part1687 = true := by decide +kernel

def part1688 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1688_ok : walk 81096 18 part1688 = true := by decide +kernel

def part1689 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part1689_ok : walk 212168 18 part1689 = true := by decide +kernel

def part1692 : Tree := (.discard 2)
theorem part1692_ok : walk 48328 17 part1692 = true := by decide +kernel

def part1693 : Tree := (.fork (.discard 2) (.fork (.discard 181) .test))
theorem part1693_ok : walk 113864 18 part1693 = true := by decide +kernel

def part1694 : Tree := (.fork .test .test)
theorem part1694_ok : walk 244936 19 part1694 = true := by decide +kernel

def part1695 : Tree := (.fork .test .test)
theorem part1695_ok : walk 507080 19 part1695 = true := by decide +kernel

def part1700 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1700_ok : walk 31944 15 part1700 = true := by decide +kernel

def part1706 : Tree := (.discard 1)
theorem part1706_ok : walk 712 13 part1706 = true := by decide +kernel

def part1707 : Tree := (.discard 1)
theorem part1707_ok : walk 4808 14 part1707 = true := by decide +kernel

def part1708 : Tree := (.discard 1)
theorem part1708_ok : walk 13000 16 part1708 = true := by decide +kernel

def part1709 : Tree := (.discard 2)
theorem part1709_ok : walk 45768 17 part1709 = true := by decide +kernel

def part1710 : Tree := (.discard 129)
theorem part1710_ok : walk 111304 18 part1710 = true := by decide +kernel

def part1711 : Tree := (.fork .test .test)
theorem part1711_ok : walk 242376 19 part1711 = true := by decide +kernel

def part1712 : Tree := (.fork .test .test)
theorem part1712_ok : walk 504520 19 part1712 = true := by decide +kernel

def part1717 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 25) (.fork .test .test))))
theorem part1717_ok : walk 29384 16 part1717 = true := by decide +kernel

def part1718 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1718_ok : walk 62152 16 part1718 = true := by decide +kernel

def part1723 : Tree := (.discard 7)
theorem part1723_ok : walk 2760 15 part1723 = true := by decide +kernel

def part1724 : Tree := (.discard 7)
theorem part1724_ok : walk 19144 16 part1724 = true := by decide +kernel

def part1725 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 7) .test)))
theorem part1725_ok : walk 51912 17 part1725 = true := by decide +kernel

def part1726 : Tree := (.fork (.discard 137) (.fork (.discard 7) .test))
theorem part1726_ok : walk 117448 18 part1726 = true := by decide +kernel

def part1727 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1727_ok : walk 248520 18 part1727 = true := by decide +kernel

def part1732 : Tree := (.discard 138)
theorem part1732_ok : walk 10952 16 part1732 = true := by decide +kernel

def part1733 : Tree := (.discard 2)
theorem part1733_ok : walk 43720 17 part1733 = true := by decide +kernel

def part1734 : Tree := (.discard 129)
theorem part1734_ok : walk 109256 18 part1734 = true := by decide +kernel

def part1735 : Tree := (.fork .test .test)
theorem part1735_ok : walk 240328 19 part1735 = true := by decide +kernel

def part1736 : Tree := (.fork .test .test)
theorem part1736_ok : walk 502472 19 part1736 = true := by decide +kernel

def part1741 : Tree := (.discard 2)
theorem part1741_ok : walk 27336 17 part1741 = true := by decide +kernel

def part1742 : Tree := (.discard 2)
theorem part1742_ok : walk 92872 18 part1742 = true := by decide +kernel

def part1743 : Tree := (.fork .test .test)
theorem part1743_ok : walk 223944 19 part1743 = true := by decide +kernel

def part1744 : Tree := (.fork .test .test)
theorem part1744_ok : walk 486088 19 part1744 = true := by decide +kernel

def part1748 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1748_ok : walk 60104 16 part1748 = true := by decide +kernel

def part1752 : Tree := (.discard 7)
theorem part1752_ok : walk 6856 15 part1752 = true := by decide +kernel

def part1753 : Tree := (.fork (.discard 2) (.fork (.fork (.discard 21) .test) (.fork (.discard 21) .test)))
theorem part1753_ok : walk 23240 17 part1753 = true := by decide +kernel

def part1754 : Tree := (.discard 135)
theorem part1754_ok : walk 88776 18 part1754 = true := by decide +kernel

def part1755 : Tree := (.fork .test .test)
theorem part1755_ok : walk 219848 19 part1755 = true := by decide +kernel

def part1756 : Tree := (.fork .test .test)
theorem part1756_ok : walk 481992 19 part1756 = true := by decide +kernel

def part1760 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 21) .test)))
theorem part1760_ok : walk 56008 17 part1760 = true := by decide +kernel

def part1761 : Tree := (.discard 135)
theorem part1761_ok : walk 121544 18 part1761 = true := by decide +kernel

def part1762 : Tree := (.fork .test .test)
theorem part1762_ok : walk 252616 19 part1762 = true := by decide +kernel

def part1763 : Tree := (.fork .test .test)
theorem part1763_ok : walk 514760 19 part1763 = true := by decide +kernel

def part1769 : Tree := (.discard 2)
theorem part1769_ok : walk 15048 17 part1769 = true := by decide +kernel

def part1770 : Tree := (.discard 129)
theorem part1770_ok : walk 80584 18 part1770 = true := by decide +kernel

def part1771 : Tree := (.fork .test .test)
theorem part1771_ok : walk 211656 19 part1771 = true := by decide +kernel

def part1772 : Tree := (.fork .test .test)
theorem part1772_ok : walk 473800 19 part1772 = true := by decide +kernel

def part1776 : Tree := (.discard 2)
theorem part1776_ok : walk 47816 17 part1776 = true := by decide +kernel

def part1777 : Tree := (.discard 129)
theorem part1777_ok : walk 113352 18 part1777 = true := by decide +kernel

def part1778 : Tree := (.fork .test .test)
theorem part1778_ok : walk 244424 19 part1778 = true := by decide +kernel

def part1779 : Tree := (.fork .test .test)
theorem part1779_ok : walk 506568 19 part1779 = true := by decide +kernel

def part1784 : Tree := (.discard 2)
theorem part1784_ok : walk 31432 17 part1784 = true := by decide +kernel

def part1785 : Tree := (.discard 2)
theorem part1785_ok : walk 96968 18 part1785 = true := by decide +kernel

def part1786 : Tree := (.fork .test .test)
theorem part1786_ok : walk 228040 19 part1786 = true := by decide +kernel

def part1787 : Tree := (.fork .test .test)
theorem part1787_ok : walk 490184 19 part1787 = true := by decide +kernel

def part1791 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1791_ok : walk 64200 16 part1791 = true := by decide +kernel

def part1797 : Tree := (.discard 31)
theorem part1797_ok : walk 1736 14 part1797 = true := by decide +kernel

def part1798 : Tree := (.fork (.discard 258) (.fork (.discard 2) (.fork (.fork (.discard 2) (.fork (.discard 181) .test)) (.fork (.discard 259) (.fork .test .test)))))
theorem part1798_ok : walk 9928 15 part1798 = true := by decide +kernel

def part1799 : Tree := (.fork (.discard 258) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part1799_ok : walk 26312 15 part1799 = true := by decide +kernel

def part1802 : Tree := (.discard 31)
theorem part1802_ok : walk 5832 16 part1802 = true := by decide +kernel

def part1803 : Tree := (.fork (.discard 181) (.fork (.discard 37) (.fork (.discard 55) .test)))
theorem part1803_ok : walk 38600 17 part1803 = true := by decide +kernel

def part1804 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1804_ok : walk 104136 18 part1804 = true := by decide +kernel

def part1805 : Tree := (.fork (.fork (.discard 55) .test) (.fork (.discard 55) .test))
theorem part1805_ok : walk 235208 18 part1805 = true := by decide +kernel

def part1809 : Tree := (.discard 31)
theorem part1809_ok : walk 22216 16 part1809 = true := by decide +kernel

def part1810 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1810_ok : walk 54984 17 part1810 = true := by decide +kernel

def part1811 : Tree := (.fork .test .test)
theorem part1811_ok : walk 120520 19 part1811 = true := by decide +kernel

def part1812 : Tree := (.fork .test .test)
theorem part1812_ok : walk 382664 19 part1812 = true := by decide +kernel

def part1814 : Tree := (.fork .test .test)
theorem part1814_ok : walk 251592 19 part1814 = true := by decide +kernel

def part1815 : Tree := (.fork .test .test)
theorem part1815_ok : walk 513736 19 part1815 = true := by decide +kernel

def part1821 : Tree := (.discard 2)
theorem part1821_ok : walk 14024 17 part1821 = true := by decide +kernel

def part1822 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1822_ok : walk 79560 18 part1822 = true := by decide +kernel

def part1823 : Tree := (.fork .test .test)
theorem part1823_ok : walk 210632 19 part1823 = true := by decide +kernel

def part1824 : Tree := (.fork .test .test)
theorem part1824_ok : walk 472776 19 part1824 = true := by decide +kernel

def part1828 : Tree := (.discard 2)
theorem part1828_ok : walk 46792 17 part1828 = true := by decide +kernel

def part1829 : Tree := (.fork (.discard 2) (.fork (.discard 181) .test))
theorem part1829_ok : walk 112328 18 part1829 = true := by decide +kernel

def part1830 : Tree := (.fork .test .test)
theorem part1830_ok : walk 243400 19 part1830 = true := by decide +kernel

def part1831 : Tree := (.fork .test .test)
theorem part1831_ok : walk 505544 19 part1831 = true := by decide +kernel

def part1836 : Tree := (.discard 2)
theorem part1836_ok : walk 30408 17 part1836 = true := by decide +kernel

def part1837 : Tree := (.discard 2)
theorem part1837_ok : walk 95944 18 part1837 = true := by decide +kernel

def part1838 : Tree := (.fork .test .test)
theorem part1838_ok : walk 227016 19 part1838 = true := by decide +kernel

def part1839 : Tree := (.fork .test .test)
theorem part1839_ok : walk 489160 19 part1839 = true := by decide +kernel

def part1843 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1843_ok : walk 63176 16 part1843 = true := by decide +kernel

def part1848 : Tree := (.discard 378)
theorem part1848_ok : walk 3784 16 part1848 = true := by decide +kernel

def part1849 : Tree := (.fork (.discard 181) (.fork (.fork (.discard 403) .test) (.fork (.discard 403) .test)))
theorem part1849_ok : walk 36552 17 part1849 = true := by decide +kernel

def part1850 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1850_ok : walk 102088 18 part1850 = true := by decide +kernel

def part1851 : Tree := (.fork .test .test)
theorem part1851_ok : walk 233160 19 part1851 = true := by decide +kernel

def part1852 : Tree := (.fork .test .test)
theorem part1852_ok : walk 495304 19 part1852 = true := by decide +kernel

def part1857 : Tree := (.fork (.discard 2) (.fork (.fork (.discard 691) .test) (.fork .test .test)))
theorem part1857_ok : walk 20168 17 part1857 = true := by decide +kernel

def part1858 : Tree := (.fork .test .test)
theorem part1858_ok : walk 85704 19 part1858 = true := by decide +kernel

def part1859 : Tree := (.fork .test .test)
theorem part1859_ok : walk 347848 19 part1859 = true := by decide +kernel

def part1861 : Tree := (.fork .test .test)
theorem part1861_ok : walk 216776 19 part1861 = true := by decide +kernel

def part1862 : Tree := (.fork .test .test)
theorem part1862_ok : walk 478920 19 part1862 = true := by decide +kernel

def part1866 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1866_ok : walk 52936 17 part1866 = true := by decide +kernel

def part1867 : Tree := (.fork .test .test)
theorem part1867_ok : walk 118472 19 part1867 = true := by decide +kernel

def part1868 : Tree := (.fork .test .test)
theorem part1868_ok : walk 380616 19 part1868 = true := by decide +kernel

def part1870 : Tree := (.fork .test .test)
theorem part1870_ok : walk 249544 19 part1870 = true := by decide +kernel

def part1871 : Tree := (.fork .test .test)
theorem part1871_ok : walk 511688 19 part1871 = true := by decide +kernel

def part1877 : Tree := (.discard 2)
theorem part1877_ok : walk 11976 17 part1877 = true := by decide +kernel

def part1878 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1878_ok : walk 77512 18 part1878 = true := by decide +kernel

def part1879 : Tree := (.fork .test .test)
theorem part1879_ok : walk 208584 19 part1879 = true := by decide +kernel

def part1880 : Tree := (.fork .test .test)
theorem part1880_ok : walk 470728 19 part1880 = true := by decide +kernel

def part1884 : Tree := (.discard 2)
theorem part1884_ok : walk 44744 17 part1884 = true := by decide +kernel

def part1885 : Tree := (.fork (.discard 2) (.fork (.discard 181) .test))
theorem part1885_ok : walk 110280 18 part1885 = true := by decide +kernel

def part1886 : Tree := (.fork .test .test)
theorem part1886_ok : walk 241352 19 part1886 = true := by decide +kernel

def part1887 : Tree := (.fork .test .test)
theorem part1887_ok : walk 503496 19 part1887 = true := by decide +kernel

def part1892 : Tree := (.discard 2)
theorem part1892_ok : walk 28360 17 part1892 = true := by decide +kernel

def part1893 : Tree := (.discard 2)
theorem part1893_ok : walk 93896 18 part1893 = true := by decide +kernel

def part1894 : Tree := (.fork .test .test)
theorem part1894_ok : walk 224968 19 part1894 = true := by decide +kernel

def part1895 : Tree := (.fork .test .test)
theorem part1895_ok : walk 487112 19 part1895 = true := by decide +kernel

def part1899 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1899_ok : walk 61128 16 part1899 = true := by decide +kernel

def part1903 : Tree := (.discard 378)
theorem part1903_ok : walk 7880 17 part1903 = true := by decide +kernel

def part1904 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1904_ok : walk 73416 18 part1904 = true := by decide +kernel

def part1905 : Tree := (.fork (.fork (.discard 378) .test) (.fork (.discard 378) .test))
theorem part1905_ok : walk 204488 18 part1905 = true := by decide +kernel

def part1908 : Tree := (.fork (.discard 181) (.fork (.fork (.discard 403) .test) (.fork (.discard 403) .test)))
theorem part1908_ok : walk 40648 17 part1908 = true := by decide +kernel

def part1909 : Tree := (.discard 181)
theorem part1909_ok : walk 106184 18 part1909 = true := by decide +kernel

def part1910 : Tree := (.fork .test .test)
theorem part1910_ok : walk 237256 19 part1910 = true := by decide +kernel

def part1911 : Tree := (.fork .test .test)
theorem part1911_ok : walk 499400 19 part1911 = true := by decide +kernel

def part1916 : Tree := (.fork (.discard 2) (.fork (.fork (.discard 691) .test) (.fork .test .test)))
theorem part1916_ok : walk 24264 17 part1916 = true := by decide +kernel

def part1917 : Tree := (.fork .test .test)
theorem part1917_ok : walk 89800 19 part1917 = true := by decide +kernel

def part1918 : Tree := (.fork .test .test)
theorem part1918_ok : walk 351944 19 part1918 = true := by decide +kernel

def part1920 : Tree := (.fork .test .test)
theorem part1920_ok : walk 220872 19 part1920 = true := by decide +kernel

def part1921 : Tree := (.fork .test .test)
theorem part1921_ok : walk 483016 19 part1921 = true := by decide +kernel

def part1925 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part1925_ok : walk 57032 17 part1925 = true := by decide +kernel

def part1926 : Tree := (.fork .test .test)
theorem part1926_ok : walk 122568 19 part1926 = true := by decide +kernel

def part1927 : Tree := (.fork .test .test)
theorem part1927_ok : walk 384712 19 part1927 = true := by decide +kernel

def part1929 : Tree := (.fork .test .test)
theorem part1929_ok : walk 253640 19 part1929 = true := by decide +kernel

def part1930 : Tree := (.fork .test .test)
theorem part1930_ok : walk 515784 19 part1930 = true := by decide +kernel

def part1936 : Tree := (.discard 2)
theorem part1936_ok : walk 16072 17 part1936 = true := by decide +kernel

def part1937 : Tree := (.fork (.fork (.discard 181) .test) (.fork (.discard 181) .test))
theorem part1937_ok : walk 81608 18 part1937 = true := by decide +kernel

def part1938 : Tree := (.fork .test .test)
theorem part1938_ok : walk 212680 19 part1938 = true := by decide +kernel

def part1939 : Tree := (.fork .test .test)
theorem part1939_ok : walk 474824 19 part1939 = true := by decide +kernel

def part1943 : Tree := (.discard 2)
theorem part1943_ok : walk 48840 17 part1943 = true := by decide +kernel

def part1944 : Tree := (.fork (.discard 2) (.fork (.discard 181) .test))
theorem part1944_ok : walk 114376 18 part1944 = true := by decide +kernel

def part1945 : Tree := (.fork .test .test)
theorem part1945_ok : walk 245448 19 part1945 = true := by decide +kernel

def part1946 : Tree := (.fork .test .test)
theorem part1946_ok : walk 507592 19 part1946 = true := by decide +kernel

def part1951 : Tree := (.discard 2)
theorem part1951_ok : walk 32456 17 part1951 = true := by decide +kernel

def part1952 : Tree := (.discard 2)
theorem part1952_ok : walk 97992 18 part1952 = true := by decide +kernel

def part1953 : Tree := (.fork .test .test)
theorem part1953_ok : walk 229064 19 part1953 = true := by decide +kernel

def part1954 : Tree := (.fork .test .test)
theorem part1954_ok : walk 491208 19 part1954 = true := by decide +kernel

def part1958 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1958_ok : walk 65224 16 part1958 = true := by decide +kernel

def part1966 : Tree := (.discard 24)
theorem part1966_ok : walk 456 10 part1966 = true := by decide +kernel

def part1967 : Tree := (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))))))
theorem part1967_ok : walk 968 12 part1967 = true := by decide +kernel

def part1968 : Tree := (.discard 7)
theorem part1968_ok : walk 3016 14 part1968 = true := by decide +kernel

def part1969 : Tree := (.discard 138)
theorem part1969_ok : walk 11208 15 part1969 = true := by decide +kernel

def part1970 : Tree := (.discard 2)
theorem part1970_ok : walk 27592 17 part1970 = true := by decide +kernel

def part1971 : Tree := (.discard 2)
theorem part1971_ok : walk 93128 18 part1971 = true := by decide +kernel

def part1972 : Tree := (.fork .test .test)
theorem part1972_ok : walk 224200 19 part1972 = true := by decide +kernel

def part1973 : Tree := (.fork .test .test)
theorem part1973_ok : walk 486344 19 part1973 = true := by decide +kernel

def part1977 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part1977_ok : walk 60360 16 part1977 = true := by decide +kernel

def part1981 : Tree := (.discard 7)
theorem part1981_ok : walk 7112 15 part1981 = true := by decide +kernel

def part1982 : Tree := (.discard 7)
theorem part1982_ok : walk 23496 16 part1982 = true := by decide +kernel

def part1983 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 7) .test)))
theorem part1983_ok : walk 56264 17 part1983 = true := by decide +kernel

def part1984 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1984_ok : walk 121800 18 part1984 = true := by decide +kernel

def part1985 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part1985_ok : walk 252872 18 part1985 = true := by decide +kernel

def part1990 : Tree := (.discard 2)
theorem part1990_ok : walk 15304 17 part1990 = true := by decide +kernel

def part1991 : Tree := (.fork (.fork (.discard 141) .test) (.fork (.discard 141) .test))
theorem part1991_ok : walk 80840 18 part1991 = true := by decide +kernel

def part1992 : Tree := (.fork .test .test)
theorem part1992_ok : walk 211912 19 part1992 = true := by decide +kernel

def part1993 : Tree := (.fork .test .test)
theorem part1993_ok : walk 474056 19 part1993 = true := by decide +kernel

def part1997 : Tree := (.discard 2)
theorem part1997_ok : walk 48072 17 part1997 = true := by decide +kernel

def part1998 : Tree := (.fork (.discard 2) (.fork (.discard 141) .test))
theorem part1998_ok : walk 113608 18 part1998 = true := by decide +kernel

def part1999 : Tree := (.fork .test .test)
theorem part1999_ok : walk 244680 19 part1999 = true := by decide +kernel

def part2000 : Tree := (.fork .test .test)
theorem part2000_ok : walk 506824 19 part2000 = true := by decide +kernel

def part2005 : Tree := (.discard 2)
theorem part2005_ok : walk 31688 17 part2005 = true := by decide +kernel

def part2006 : Tree := (.discard 2)
theorem part2006_ok : walk 97224 18 part2006 = true := by decide +kernel

def part2007 : Tree := (.fork .test .test)
theorem part2007_ok : walk 228296 19 part2007 = true := by decide +kernel

def part2008 : Tree := (.fork .test .test)
theorem part2008_ok : walk 490440 19 part2008 = true := by decide +kernel

def part2012 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part2012_ok : walk 64456 16 part2012 = true := by decide +kernel

def part2018 : Tree := (.discard 24)
theorem part2018_ok : walk 1992 12 part2018 = true := by decide +kernel

def part2019 : Tree := (.discard 378)
theorem part2019_ok : walk 4040 16 part2019 = true := by decide +kernel

def part2020 : Tree := (.fork (.discard 2) (.fork (.discard 690) .test))
theorem part2020_ok : walk 36808 18 part2020 = true := by decide +kernel

def part2021 : Tree := (.fork .test .test)
theorem part2021_ok : walk 167880 19 part2021 = true := by decide +kernel

def part2022 : Tree := (.fork .test .test)
theorem part2022_ok : walk 430024 19 part2022 = true := by decide +kernel

def part2025 : Tree := (.fork .test .test)
theorem part2025_ok : walk 102344 19 part2025 = true := by decide +kernel

def part2026 : Tree := (.fork .test .test)
theorem part2026_ok : walk 364488 19 part2026 = true := by decide +kernel

def part2028 : Tree := (.fork .test .test)
theorem part2028_ok : walk 233416 19 part2028 = true := by decide +kernel

def part2029 : Tree := (.fork .test .test)
theorem part2029_ok : walk 495560 19 part2029 = true := by decide +kernel

def part2034 : Tree := (.discard 24)
theorem part2034_ok : walk 20424 16 part2034 = true := by decide +kernel

def part2035 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part2035_ok : walk 53192 17 part2035 = true := by decide +kernel

def part2036 : Tree := (.fork .test .test)
theorem part2036_ok : walk 118728 19 part2036 = true := by decide +kernel

def part2037 : Tree := (.fork .test .test)
theorem part2037_ok : walk 380872 19 part2037 = true := by decide +kernel

def part2039 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2039_ok : walk 249800 18 part2039 = true := by decide +kernel

def part2044 : Tree := (.discard 2)
theorem part2044_ok : walk 12232 17 part2044 = true := by decide +kernel

def part2045 : Tree := (.fork (.fork (.discard 633) .test) (.fork .test .test))
theorem part2045_ok : walk 77768 18 part2045 = true := by decide +kernel

def part2046 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2046_ok : walk 208840 18 part2046 = true := by decide +kernel

def part2049 : Tree := (.discard 2)
theorem part2049_ok : walk 45000 17 part2049 = true := by decide +kernel

def part2050 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part2050_ok : walk 110536 18 part2050 = true := by decide +kernel

def part2051 : Tree := (.fork .test .test)
theorem part2051_ok : walk 241608 19 part2051 = true := by decide +kernel

def part2052 : Tree := (.fork .test .test)
theorem part2052_ok : walk 503752 19 part2052 = true := by decide +kernel

def part2057 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part2057_ok : walk 28616 15 part2057 = true := by decide +kernel

def part2060 : Tree := (.discard 378)
theorem part2060_ok : walk 8136 16 part2060 = true := by decide +kernel

def part2061 : Tree := (.fork (.discard 2) (.fork (.discard 690) .test))
theorem part2061_ok : walk 40904 18 part2061 = true := by decide +kernel

def part2062 : Tree := (.fork .test .test)
theorem part2062_ok : walk 171976 19 part2062 = true := by decide +kernel

def part2063 : Tree := (.fork .test .test)
theorem part2063_ok : walk 434120 19 part2063 = true := by decide +kernel

def part2066 : Tree := (.fork .test .test)
theorem part2066_ok : walk 106440 19 part2066 = true := by decide +kernel

def part2067 : Tree := (.fork .test .test)
theorem part2067_ok : walk 368584 19 part2067 = true := by decide +kernel

def part2069 : Tree := (.fork .test .test)
theorem part2069_ok : walk 237512 19 part2069 = true := by decide +kernel

def part2070 : Tree := (.fork .test .test)
theorem part2070_ok : walk 499656 19 part2070 = true := by decide +kernel

def part2075 : Tree := (.discard 24)
theorem part2075_ok : walk 24520 16 part2075 = true := by decide +kernel

def part2076 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))
theorem part2076_ok : walk 57288 17 part2076 = true := by decide +kernel

def part2077 : Tree := (.fork .test .test)
theorem part2077_ok : walk 122824 19 part2077 = true := by decide +kernel

def part2078 : Tree := (.fork .test .test)
theorem part2078_ok : walk 384968 19 part2078 = true := by decide +kernel

def part2080 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2080_ok : walk 253896 18 part2080 = true := by decide +kernel

def part2085 : Tree := (.discard 2)
theorem part2085_ok : walk 16328 17 part2085 = true := by decide +kernel

def part2086 : Tree := (.fork .test .test)
theorem part2086_ok : walk 81864 19 part2086 = true := by decide +kernel

def part2087 : Tree := (.fork .test .test)
theorem part2087_ok : walk 344008 19 part2087 = true := by decide +kernel

def part2089 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2089_ok : walk 212936 18 part2089 = true := by decide +kernel

def part2092 : Tree := (.discard 2)
theorem part2092_ok : walk 49096 17 part2092 = true := by decide +kernel

def part2093 : Tree := (.fork (.discard 2) (.fork .test .test))
theorem part2093_ok : walk 114632 18 part2093 = true := by decide +kernel

def part2094 : Tree := (.fork .test .test)
theorem part2094_ok : walk 245704 19 part2094 = true := by decide +kernel

def part2095 : Tree := (.fork .test .test)
theorem part2095_ok : walk 507848 19 part2095 = true := by decide +kernel

def part2100 : Tree := (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part2100_ok : walk 32712 15 part2100 = true := by decide +kernel

def part2110 : Tree := (.discard 6)
theorem part2110_ok : walk 40 8 part2110 = true := by decide +kernel

def part2111 : Tree := (.discard 122)
theorem part2111_ok : walk 168 9 part2111 = true := by decide +kernel

def part2112 : Tree := (.discard 1)
theorem part2112_ok : walk 424 12 part2112 = true := by decide +kernel

def part2113 : Tree := (.discard 122)
theorem part2113_ok : walk 2472 13 part2113 = true := by decide +kernel

def part2114 : Tree := (.discard 7)
theorem part2114_ok : walk 6568 14 part2114 = true := by decide +kernel

def part2115 : Tree := (.fork (.discard 16) (.fork (.fork (.discard 304) .test) (.fork (.discard 7) .test)))
theorem part2115_ok : walk 14760 17 part2115 = true := by decide +kernel

def part2116 : Tree := (.fork (.discard 122) (.fork (.fork (.discard 304) .test) (.fork (.discard 7) .test)))
theorem part2116_ok : walk 80296 17 part2116 = true := by decide +kernel

def part2118 : Tree := (.fork (.discard 16) (.fork (.discard 122) (.fork .test .test)))
theorem part2118_ok : walk 47528 17 part2118 = true := by decide +kernel

def part2119 : Tree := (.discard 122)
theorem part2119_ok : walk 113064 18 part2119 = true := by decide +kernel

def part2120 : Tree := (.fork .test .test)
theorem part2120_ok : walk 244136 19 part2120 = true := by decide +kernel

def part2121 : Tree := (.fork .test .test)
theorem part2121_ok : walk 506280 19 part2121 = true := by decide +kernel

def part2126 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.fork (.discard 304) .test) (.fork .test .test))))
theorem part2126_ok : walk 31144 16 part2126 = true := by decide +kernel

def part2127 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test))))
theorem part2127_ok : walk 63912 16 part2127 = true := by decide +kernel

def part2133 : Tree := (.discard 25)
theorem part2133_ok : walk 1448 14 part2133 = true := by decide +kernel

def part2134 : Tree := (.discard 25)
theorem part2134_ok : walk 9640 16 part2134 = true := by decide +kernel

def part2135 : Tree := (.fork (.discard 122) (.fork (.discard 25) (.fork .test .test)))
theorem part2135_ok : walk 42408 17 part2135 = true := by decide +kernel

def part2136 : Tree := (.fork (.discard 122) (.fork (.discard 25) (.fork .test .test)))
theorem part2136_ok : walk 107944 17 part2136 = true := by decide +kernel

def part2139 : Tree := (.fork (.discard 25) (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test)))))
theorem part2139_ok : walk 26024 15 part2139 = true := by decide +kernel

def part2142 : Tree := (.discard 31)
theorem part2142_ok : walk 5544 14 part2142 = true := by decide +kernel

def part2143 : Tree := (.fork (.fork (.discard 193) (.fork .test .test)) (.fork (.discard 250) (.fork (.discard 250) .test)))
theorem part2143_ok : walk 13736 17 part2143 = true := by decide +kernel

def part2144 : Tree := (.fork (.discard 250) (.fork .test .test))
theorem part2144_ok : walk 79272 18 part2144 = true := by decide +kernel

def part2145 : Tree := (.fork (.discard 250) (.fork .test .test))
theorem part2145_ok : walk 210344 18 part2145 = true := by decide +kernel

def part2148 : Tree := (.discard 193)
theorem part2148_ok : walk 46504 18 part2148 = true := by decide +kernel

def part2149 : Tree := (.fork .test .test)
theorem part2149_ok : walk 177576 19 part2149 = true := by decide +kernel

def part2150 : Tree := (.fork .test .test)
theorem part2150_ok : walk 439720 19 part2150 = true := by decide +kernel

def part2153 : Tree := (.fork (.fork (.discard 514) .test) (.fork .test .test))
theorem part2153_ok : walk 112040 18 part2153 = true := by decide +kernel

def part2154 : Tree := (.fork .test .test)
theorem part2154_ok : walk 243112 19 part2154 = true := by decide +kernel

def part2155 : Tree := (.fork .test .test)
theorem part2155_ok : walk 505256 19 part2155 = true := by decide +kernel

def part2160 : Tree := (.fork (.discard 193) (.fork (.discard 307) (.fork .test .test)))
theorem part2160_ok : walk 30120 17 part2160 = true := by decide +kernel

def part2161 : Tree := (.fork (.discard 307) (.fork .test .test))
theorem part2161_ok : walk 95656 18 part2161 = true := by decide +kernel

def part2162 : Tree := (.fork (.discard 307) (.fork .test .test))
theorem part2162_ok : walk 226728 18 part2162 = true := by decide +kernel

def part2165 : Tree := (.discard 193)
theorem part2165_ok : walk 62888 18 part2165 = true := by decide +kernel

def part2166 : Tree := (.fork .test .test)
theorem part2166_ok : walk 193960 19 part2166 = true := by decide +kernel

def part2167 : Tree := (.fork .test .test)
theorem part2167_ok : walk 456104 19 part2167 = true := by decide +kernel

def part2170 : Tree := (.fork (.fork (.discard 514) .test) (.fork .test .test))
theorem part2170_ok : walk 128424 18 part2170 = true := by decide +kernel

def part2171 : Tree := (.fork .test .test)
theorem part2171_ok : walk 259496 19 part2171 = true := by decide +kernel

def part2172 : Tree := (.fork .test .test)
theorem part2172_ok : walk 521640 19 part2172 = true := by decide +kernel

def part2180 : Tree := (.discard 122)
theorem part2180_ok : walk 3496 13 part2180 = true := by decide +kernel

def part2181 : Tree := (.discard 49)
theorem part2181_ok : walk 7592 16 part2181 = true := by decide +kernel

def part2182 : Tree := (.fork (.fork (.discard 122) (.fork (.discard 457) .test)) (.fork (.fork (.discard 457) .test) (.fork (.discard 457) .test)))
theorem part2182_ok : walk 40360 17 part2182 = true := by decide +kernel

def part2183 : Tree := (.fork (.fork (.discard 549) .test) (.fork .test .test))
theorem part2183_ok : walk 105896 18 part2183 = true := by decide +kernel

def part2184 : Tree := (.fork .test .test)
theorem part2184_ok : walk 236968 19 part2184 = true := by decide +kernel

def part2185 : Tree := (.fork .test .test)
theorem part2185_ok : walk 499112 19 part2185 = true := by decide +kernel

def part2190 : Tree := (.fork (.discard 122) (.fork (.discard 427) (.fork (.discard 427) .test)))
theorem part2190_ok : walk 23976 17 part2190 = true := by decide +kernel

def part2191 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 427) .test))
theorem part2191_ok : walk 89512 18 part2191 = true := by decide +kernel

def part2192 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 427) .test))
theorem part2192_ok : walk 220584 18 part2192 = true := by decide +kernel

def part2195 : Tree := (.discard 122)
theorem part2195_ok : walk 56744 18 part2195 = true := by decide +kernel

def part2196 : Tree := (.fork .test .test)
theorem part2196_ok : walk 187816 19 part2196 = true := by decide +kernel

def part2197 : Tree := (.fork .test .test)
theorem part2197_ok : walk 449960 19 part2197 = true := by decide +kernel

def part2200 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part2200_ok : walk 122280 18 part2200 = true := by decide +kernel

def part2201 : Tree := (.fork .test .test)
theorem part2201_ok : walk 253352 19 part2201 = true := by decide +kernel

def part2202 : Tree := (.fork .test .test)
theorem part2202_ok : walk 515496 19 part2202 = true := by decide +kernel

def part2208 : Tree := (.fork (.discard 122) (.fork (.fork (.discard 304) .test) (.fork .test .test)))
theorem part2208_ok : walk 15784 17 part2208 = true := by decide +kernel

def part2209 : Tree := (.fork (.discard 122) (.fork (.fork (.discard 304) .test) (.fork .test .test)))
theorem part2209_ok : walk 81320 17 part2209 = true := by decide +kernel

def part2211 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test)))
theorem part2211_ok : walk 48552 17 part2211 = true := by decide +kernel

def part2212 : Tree := (.discard 122)
theorem part2212_ok : walk 114088 18 part2212 = true := by decide +kernel

def part2213 : Tree := (.fork .test .test)
theorem part2213_ok : walk 245160 19 part2213 = true := by decide +kernel

def part2214 : Tree := (.fork .test .test)
theorem part2214_ok : walk 507304 19 part2214 = true := by decide +kernel

def part2219 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.fork (.discard 304) .test) (.fork .test .test))))
theorem part2219_ok : walk 32168 16 part2219 = true := by decide +kernel

def part2220 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test))))
theorem part2220_ok : walk 64936 16 part2220 = true := by decide +kernel

def part2227 : Tree := (.discard 1)
theorem part2227_ok : walk 936 12 part2227 = true := by decide +kernel

def part2228 : Tree := (.discard 122)
theorem part2228_ok : walk 2984 13 part2228 = true := by decide +kernel

def part2229 : Tree := (.discard 7)
theorem part2229_ok : walk 7080 14 part2229 = true := by decide +kernel

def part2230 : Tree := (.discard 7)
theorem part2230_ok : walk 15272 16 part2230 = true := by decide +kernel

def part2231 : Tree := (.fork (.discard 16) (.fork (.discard 16) (.fork (.discard 7) .test)))
theorem part2231_ok : walk 48040 17 part2231 = true := by decide +kernel

def part2232 : Tree := (.fork (.discard 122) (.fork (.fork .test .test) (.fork (.discard 7) .test)))
theorem part2232_ok : walk 113576 17 part2232 = true := by decide +kernel

def part2235 : Tree := (.discard 122)
theorem part2235_ok : walk 31656 17 part2235 = true := by decide +kernel

def part2236 : Tree := (.discard 122)
theorem part2236_ok : walk 97192 18 part2236 = true := by decide +kernel

def part2237 : Tree := (.fork .test .test)
theorem part2237_ok : walk 228264 19 part2237 = true := by decide +kernel

def part2238 : Tree := (.fork .test .test)
theorem part2238_ok : walk 490408 19 part2238 = true := by decide +kernel

def part2242 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test))))
theorem part2242_ok : walk 64424 16 part2242 = true := by decide +kernel

def part2248 : Tree := (.fork (.discard 25) (.fork (.discard 25) (.fork (.discard 25) (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 25) (.fork .test .test)))))))
theorem part2248_ok : walk 1960 13 part2248 = true := by decide +kernel

def part2249 : Tree := (.discard 31)
theorem part2249_ok : walk 6056 14 part2249 = true := by decide +kernel

def part2250 : Tree := (.discard 31)
theorem part2250_ok : walk 14248 16 part2250 = true := by decide +kernel

def part2251 : Tree := (.discard 193)
theorem part2251_ok : walk 47016 18 part2251 = true := by decide +kernel

def part2252 : Tree := (.fork .test .test)
theorem part2252_ok : walk 178088 19 part2252 = true := by decide +kernel

def part2253 : Tree := (.fork .test .test)
theorem part2253_ok : walk 440232 19 part2253 = true := by decide +kernel

def part2256 : Tree := (.fork (.discard 199) (.fork .test .test))
theorem part2256_ok : walk 112552 18 part2256 = true := by decide +kernel

def part2257 : Tree := (.fork .test .test)
theorem part2257_ok : walk 243624 19 part2257 = true := by decide +kernel

def part2258 : Tree := (.fork .test .test)
theorem part2258_ok : walk 505768 19 part2258 = true := by decide +kernel

def part2263 : Tree := (.fork (.discard 193) (.fork (.fork (.discard 339) .test) (.fork .test .test)))
theorem part2263_ok : walk 30632 17 part2263 = true := by decide +kernel

def part2264 : Tree := (.fork (.discard 199) (.fork .test .test))
theorem part2264_ok : walk 96168 18 part2264 = true := by decide +kernel

def part2265 : Tree := (.fork .test .test)
theorem part2265_ok : walk 227240 19 part2265 = true := by decide +kernel

def part2266 : Tree := (.fork .test .test)
theorem part2266_ok : walk 489384 19 part2266 = true := by decide +kernel

def part2270 : Tree := (.discard 193)
theorem part2270_ok : walk 63400 18 part2270 = true := by decide +kernel

def part2271 : Tree := (.fork .test .test)
theorem part2271_ok : walk 194472 19 part2271 = true := by decide +kernel

def part2272 : Tree := (.fork .test .test)
theorem part2272_ok : walk 456616 19 part2272 = true := by decide +kernel

def part2275 : Tree := (.fork (.discard 199) (.fork .test .test))
theorem part2275_ok : walk 128936 18 part2275 = true := by decide +kernel

def part2276 : Tree := (.fork .test .test)
theorem part2276_ok : walk 260008 19 part2276 = true := by decide +kernel

def part2277 : Tree := (.fork .test .test)
theorem part2277_ok : walk 522152 19 part2277 = true := by decide +kernel

def part2285 : Tree := (.discard 122)
theorem part2285_ok : walk 4008 13 part2285 = true := by decide +kernel

def part2286 : Tree := (.discard 49)
theorem part2286_ok : walk 8104 15 part2286 = true := by decide +kernel

def part2287 : Tree := (.fork (.discard 122) (.fork (.fork (.discard 55) .test) (.fork (.discard 55) .test)))
theorem part2287_ok : walk 24488 17 part2287 = true := by decide +kernel

def part2288 : Tree := (.fork .test .test)
theorem part2288_ok : walk 90024 19 part2288 = true := by decide +kernel

def part2289 : Tree := (.fork .test .test)
theorem part2289_ok : walk 352168 19 part2289 = true := by decide +kernel

def part2291 : Tree := (.fork (.fork (.discard 55) .test) (.fork (.discard 55) .test))
theorem part2291_ok : walk 221096 18 part2291 = true := by decide +kernel

def part2294 : Tree := (.discard 122)
theorem part2294_ok : walk 57256 18 part2294 = true := by decide +kernel

def part2295 : Tree := (.fork .test .test)
theorem part2295_ok : walk 188328 19 part2295 = true := by decide +kernel

def part2296 : Tree := (.fork .test .test)
theorem part2296_ok : walk 450472 19 part2296 = true := by decide +kernel

def part2299 : Tree := (.fork (.discard 122) (.fork .test .test))
theorem part2299_ok : walk 122792 18 part2299 = true := by decide +kernel

def part2300 : Tree := (.fork .test .test)
theorem part2300_ok : walk 253864 19 part2300 = true := by decide +kernel

def part2301 : Tree := (.fork .test .test)
theorem part2301_ok : walk 516008 19 part2301 = true := by decide +kernel

def part2307 : Tree := (.discard 122)
theorem part2307_ok : walk 16296 18 part2307 = true := by decide +kernel

def part2308 : Tree := (.fork .test .test)
theorem part2308_ok : walk 147368 19 part2308 = true := by decide +kernel

def part2309 : Tree := (.fork .test .test)
theorem part2309_ok : walk 409512 19 part2309 = true := by decide +kernel

def part2312 : Tree := (.discard 122)
theorem part2312_ok : walk 81832 18 part2312 = true := by decide +kernel

def part2313 : Tree := (.fork .test .test)
theorem part2313_ok : walk 212904 19 part2313 = true := by decide +kernel

def part2314 : Tree := (.fork .test .test)
theorem part2314_ok : walk 475048 19 part2314 = true := by decide +kernel

def part2318 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test)))
theorem part2318_ok : walk 49064 17 part2318 = true := by decide +kernel

def part2319 : Tree := (.discard 122)
theorem part2319_ok : walk 114600 18 part2319 = true := by decide +kernel

def part2320 : Tree := (.fork .test .test)
theorem part2320_ok : walk 245672 19 part2320 = true := by decide +kernel

def part2321 : Tree := (.fork .test .test)
theorem part2321_ok : walk 507816 19 part2321 = true := by decide +kernel

def part2326 : Tree := (.discard 122)
theorem part2326_ok : walk 32680 17 part2326 = true := by decide +kernel

def part2327 : Tree := (.discard 122)
theorem part2327_ok : walk 98216 18 part2327 = true := by decide +kernel

def part2328 : Tree := (.fork .test .test)
theorem part2328_ok : walk 229288 19 part2328 = true := by decide +kernel

def part2329 : Tree := (.fork .test .test)
theorem part2329_ok : walk 491432 19 part2329 = true := by decide +kernel

def part2333 : Tree := (.fork (.discard 122) (.fork (.discard 122) (.fork (.discard 122) (.fork .test .test))))
theorem part2333_ok : walk 65448 16 part2333 = true := by decide +kernel

def part2343 : Tree := (.discard 6)
theorem part2343_ok : walk 104 8 part2343 = true := by decide +kernel

def part2344 : Tree := (.discard 6)
theorem part2344_ok : walk 232 9 part2344 = true := by decide +kernel

def part2345 : Tree := (.discard 1)
theorem part2345_ok : walk 488 12 part2345 = true := by decide +kernel

def part2346 : Tree := (.discard 1)
theorem part2346_ok : walk 2536 13 part2346 = true := by decide +kernel

def part2347 : Tree := (.discard 1)
theorem part2347_ok : walk 6632 14 part2347 = true := by decide +kernel

def part2348 : Tree := (.discard 1)
theorem part2348_ok : walk 14824 15 part2348 = true := by decide +kernel

def part2349 : Tree := (.fork (.discard 16) (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test)))
theorem part2349_ok : walk 31208 17 part2349 = true := by decide +kernel

def part2350 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2350_ok : walk 96744 18 part2350 = true := by decide +kernel

def part2351 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2351_ok : walk 227816 18 part2351 = true := by decide +kernel

def part2354 : Tree := (.fork (.discard 16) (.fork (.fork (.discard 16) .test) (.fork (.discard 6) .test)))
theorem part2354_ok : walk 63976 17 part2354 = true := by decide +kernel

def part2355 : Tree := (.fork (.fork (.discard 136) .test) (.fork (.discard 6) .test))
theorem part2355_ok : walk 129512 18 part2355 = true := by decide +kernel

def part2356 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2356_ok : walk 260584 18 part2356 = true := by decide +kernel

def part2364 : Tree := (.discard 25)
theorem part2364_ok : walk 1512 13 part2364 = true := by decide +kernel

def part2365 : Tree := (.discard 25)
theorem part2365_ok : walk 5608 14 part2365 = true := by decide +kernel

def part2366 : Tree := (.discard 25)
theorem part2366_ok : walk 13800 16 part2366 = true := by decide +kernel

def part2367 : Tree := (.fork (.fork (.discard 576) (.fork (.discard 577) .test)) (.fork (.discard 25) (.fork .test .test)))
theorem part2367_ok : walk 46568 17 part2367 = true := by decide +kernel

def part2368 : Tree := (.fork (.fork (.discard 593) .test) (.fork .test .test))
theorem part2368_ok : walk 112104 18 part2368 = true := by decide +kernel

def part2369 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part2369_ok : walk 243176 18 part2369 = true := by decide +kernel

def part2373 : Tree := (.discard 25)
theorem part2373_ok : walk 30184 16 part2373 = true := by decide +kernel

def part2374 : Tree := (.fork (.discard 576) (.fork .test .test))
theorem part2374_ok : walk 62952 18 part2374 = true := by decide +kernel

def part2375 : Tree := (.fork (.fork (.discard 592) .test) (.fork .test .test))
theorem part2375_ok : walk 194024 18 part2375 = true := by decide +kernel

def part2377 : Tree := (.fork .test .test)
theorem part2377_ok : walk 128488 19 part2377 = true := by decide +kernel

def part2378 : Tree := (.fork .test .test)
theorem part2378_ok : walk 390632 19 part2378 = true := by decide +kernel

def part2380 : Tree := (.fork .test .test)
theorem part2380_ok : walk 259560 19 part2380 = true := by decide +kernel

def part2381 : Tree := (.fork .test .test)
theorem part2381_ok : walk 521704 19 part2381 = true := by decide +kernel

def part2389 : Tree := (.discard 6)
theorem part2389_ok : walk 3560 14 part2389 = true := by decide +kernel

def part2390 : Tree := (.fork (.fork (.discard 310) (.fork (.discard 6) .test)) (.fork (.discard 310) (.fork (.discard 6) .test)))
theorem part2390_ok : walk 11752 17 part2390 = true := by decide +kernel

def part2391 : Tree := (.fork (.fork (.discard 353) (.fork (.discard 6) .test)) (.fork (.discard 353) (.fork (.discard 6) .test)))
theorem part2391_ok : walk 77288 17 part2391 = true := by decide +kernel

def part2393 : Tree := (.fork (.discard 576) (.fork (.discard 6) .test))
theorem part2393_ok : walk 44520 18 part2393 = true := by decide +kernel

def part2394 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2394_ok : walk 175592 18 part2394 = true := by decide +kernel

def part2396 : Tree := (.fork (.fork (.discard 593) .test) (.fork (.discard 6) .test))
theorem part2396_ok : walk 110056 18 part2396 = true := by decide +kernel

def part2397 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2397_ok : walk 241128 18 part2397 = true := by decide +kernel

def part2401 : Tree := (.fork (.discard 310) (.fork .test .test))
theorem part2401_ok : walk 28136 18 part2401 = true := by decide +kernel

def part2402 : Tree := (.fork (.discard 310) (.fork .test .test))
theorem part2402_ok : walk 159208 18 part2402 = true := by decide +kernel

def part2404 : Tree := (.fork (.discard 353) (.fork .test .test))
theorem part2404_ok : walk 93672 18 part2404 = true := by decide +kernel

def part2405 : Tree := (.fork (.fork (.discard 304) .test) (.fork .test .test))
theorem part2405_ok : walk 224744 18 part2405 = true := by decide +kernel

def part2408 : Tree := (.fork (.discard 576) (.fork (.discard 583) .test))
theorem part2408_ok : walk 60904 18 part2408 = true := by decide +kernel

def part2409 : Tree := (.fork .test .test)
theorem part2409_ok : walk 191976 19 part2409 = true := by decide +kernel

def part2410 : Tree := (.fork .test .test)
theorem part2410_ok : walk 454120 19 part2410 = true := by decide +kernel

def part2413 : Tree := (.fork (.fork (.discard 593) .test) (.fork .test .test))
theorem part2413_ok : walk 126440 18 part2413 = true := by decide +kernel

def part2414 : Tree := (.fork .test .test)
theorem part2414_ok : walk 257512 19 part2414 = true := by decide +kernel

def part2415 : Tree := (.fork .test .test)
theorem part2415_ok : walk 519656 19 part2415 = true := by decide +kernel

def part2422 : Tree := (.discard 6)
theorem part2422_ok : walk 7656 14 part2422 = true := by decide +kernel

def part2423 : Tree := (.discard 6)
theorem part2423_ok : walk 15848 15 part2423 = true := by decide +kernel

def part2424 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2424_ok : walk 32232 18 part2424 = true := by decide +kernel

def part2425 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2425_ok : walk 163304 18 part2425 = true := by decide +kernel

def part2427 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2427_ok : walk 97768 18 part2427 = true := by decide +kernel

def part2428 : Tree := (.fork (.fork (.discard 304) .test) (.fork (.discard 6) .test))
theorem part2428_ok : walk 228840 18 part2428 = true := by decide +kernel

def part2431 : Tree := (.fork (.discard 576) (.fork (.discard 6) .test))
theorem part2431_ok : walk 65000 18 part2431 = true := by decide +kernel

def part2432 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2432_ok : walk 196072 18 part2432 = true := by decide +kernel

def part2434 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2434_ok : walk 130536 18 part2434 = true := by decide +kernel

def part2435 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2435_ok : walk 261608 18 part2435 = true := by decide +kernel

def part2444 : Tree := (.discard 1)
theorem part2444_ok : walk 1000 12 part2444 = true := by decide +kernel

def part2445 : Tree := (.discard 1)
theorem part2445_ok : walk 3048 13 part2445 = true := by decide +kernel

def part2446 : Tree := (.discard 1)
theorem part2446_ok : walk 7144 14 part2446 = true := by decide +kernel

def part2447 : Tree := (.discard 1)
theorem part2447_ok : walk 15336 15 part2447 = true := by decide +kernel

def part2448 : Tree := (.discard 1)
theorem part2448_ok : walk 31720 16 part2448 = true := by decide +kernel

def part2449 : Tree := (.fork (.discard 16) (.fork (.discard 16) (.fork (.discard 6) .test)))
theorem part2449_ok : walk 64488 17 part2449 = true := by decide +kernel

def part2450 : Tree := (.fork (.discard 136) (.fork (.discard 6) .test))
theorem part2450_ok : walk 130024 18 part2450 = true := by decide +kernel

def part2451 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2451_ok : walk 261096 18 part2451 = true := by decide +kernel

def part2459 : Tree := (.discard 25)
theorem part2459_ok : walk 2024 13 part2459 = true := by decide +kernel

def part2460 : Tree := (.discard 25)
theorem part2460_ok : walk 6120 14 part2460 = true := by decide +kernel

def part2461 : Tree := (.discard 25)
theorem part2461_ok : walk 14312 15 part2461 = true := by decide +kernel

def part2462 : Tree := (.discard 25)
theorem part2462_ok : walk 30696 16 part2462 = true := by decide +kernel

def part2463 : Tree := (.fork (.fork (.discard 576) (.fork (.discard 577) .test)) (.fork (.discard 25) (.fork .test .test)))
theorem part2463_ok : walk 63464 17 part2463 = true := by decide +kernel

def part2464 : Tree := (.fork .test .test)
theorem part2464_ok : walk 129000 19 part2464 = true := by decide +kernel

def part2465 : Tree := (.fork .test .test)
theorem part2465_ok : walk 391144 19 part2465 = true := by decide +kernel

def part2467 : Tree := (.fork (.discard 25) (.fork .test .test))
theorem part2467_ok : walk 260072 18 part2467 = true := by decide +kernel

def part2474 : Tree := (.discard 6)
theorem part2474_ok : walk 4072 14 part2474 = true := by decide +kernel

def part2475 : Tree := (.fork (.fork (.discard 576) (.fork (.discard 6) .test)) (.fork (.fork (.discard 657) .test) (.fork (.discard 6) .test)))
theorem part2475_ok : walk 12264 17 part2475 = true := by decide +kernel

def part2476 : Tree := (.fork (.fork (.discard 633) (.fork (.discard 6) .test)) (.fork (.fork (.discard 657) .test) (.fork (.discard 6) .test)))
theorem part2476_ok : walk 77800 17 part2476 = true := by decide +kernel

def part2478 : Tree := (.fork (.discard 576) (.fork (.discard 6) .test))
theorem part2478_ok : walk 45032 18 part2478 = true := by decide +kernel

def part2479 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2479_ok : walk 176104 18 part2479 = true := by decide +kernel

def part2481 : Tree := (.fork (.fork (.discard 635) .test) (.fork (.discard 6) .test))
theorem part2481_ok : walk 110568 18 part2481 = true := by decide +kernel

def part2482 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2482_ok : walk 241640 18 part2482 = true := by decide +kernel

def part2486 : Tree := (.fork (.discard 576) (.fork (.discard 577) .test))
theorem part2486_ok : walk 28648 18 part2486 = true := by decide +kernel

def part2487 : Tree := (.fork (.fork (.discard 665) .test) (.fork .test .test))
theorem part2487_ok : walk 159720 18 part2487 = true := by decide +kernel

def part2489 : Tree := (.fork (.fork (.discard 659) .test) (.fork .test .test))
theorem part2489_ok : walk 94184 18 part2489 = true := by decide +kernel

def part2490 : Tree := (.fork .test .test)
theorem part2490_ok : walk 225256 19 part2490 = true := by decide +kernel

def part2491 : Tree := (.fork .test .test)
theorem part2491_ok : walk 487400 19 part2491 = true := by decide +kernel

def part2495 : Tree := (.fork (.discard 576) (.fork (.discard 577) .test))
theorem part2495_ok : walk 61416 18 part2495 = true := by decide +kernel

def part2496 : Tree := (.fork .test .test)
theorem part2496_ok : walk 192488 19 part2496 = true := by decide +kernel

def part2497 : Tree := (.fork .test .test)
theorem part2497_ok : walk 454632 19 part2497 = true := by decide +kernel

def part2500 : Tree := (.fork (.fork (.discard 705) .test) (.fork .test .test))
theorem part2500_ok : walk 126952 18 part2500 = true := by decide +kernel

def part2501 : Tree := (.fork .test .test)
theorem part2501_ok : walk 258024 19 part2501 = true := by decide +kernel

def part2502 : Tree := (.fork .test .test)
theorem part2502_ok : walk 520168 19 part2502 = true := by decide +kernel

def part2509 : Tree := (.discard 6)
theorem part2509_ok : walk 8168 14 part2509 = true := by decide +kernel

def part2510 : Tree := (.discard 6)
theorem part2510_ok : walk 16360 15 part2510 = true := by decide +kernel

def part2511 : Tree := (.fork (.fork (.discard 576) (.fork (.discard 6) .test)) (.fork (.fork (.discard 712) .test) (.fork (.discard 6) .test)))
theorem part2511_ok : walk 32744 17 part2511 = true := by decide +kernel

def part2512 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2512_ok : walk 98280 18 part2512 = true := by decide +kernel

def part2513 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2513_ok : walk 229352 18 part2513 = true := by decide +kernel

def part2516 : Tree := (.fork (.discard 576) (.fork (.discard 6) .test))
theorem part2516_ok : walk 65512 18 part2516 = true := by decide +kernel

def part2517 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2517_ok : walk 196584 18 part2517 = true := by decide +kernel

def part2519 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2519_ok : walk 131048 18 part2519 = true := by decide +kernel

def part2520 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2520_ok : walk 262120 18 part2520 = true := by decide +kernel

def part2534 : Tree := (.discard 24)
theorem part2534_ok : walk 24 6 part2534 = true := by decide +kernel

def part2535 : Tree := (.discard 6)
theorem part2535_ok : walk 56 8 part2535 = true := by decide +kernel

def part2536 : Tree := (.discard 1)
theorem part2536_ok : walk 184 11 part2536 = true := by decide +kernel

def part2537 : Tree := (.discard 1)
theorem part2537_ok : walk 1208 12 part2537 = true := by decide +kernel

def part2538 : Tree := (.discard 1)
theorem part2538_ok : walk 3256 14 part2538 = true := by decide +kernel

def part2539 : Tree := (.fork (.fork (.discard 160) (.fork (.discard 24) (.fork (.discard 6) .test))) (.fork (.discard 160) (.fork (.discard 24) (.fork (.discard 6) .test))))
theorem part2539_ok : walk 11448 16 part2539 = true := by decide +kernel

def part2540 : Tree := (.fork (.fork (.discard 160) (.fork (.discard 280) (.fork (.discard 6) .test))) (.fork (.discard 160) (.fork (.discard 280) (.fork (.discard 6) .test))))
theorem part2540_ok : walk 44216 16 part2540 = true := by decide +kernel

def part2542 : Tree := (.fork (.discard 24) (.fork (.fork (.discard 160) (.fork (.discard 24) (.fork (.discard 512) .test))) (.fork (.discard 160) (.fork (.discard 24) (.fork (.discard 512) .test)))))
theorem part2542_ok : walk 27832 15 part2542 = true := by decide +kernel

def part2545 : Tree := (.fork (.discard 6) (.fork (.discard 6) (.fork (.discard 24) (.fork (.fork (.discard 512) (.fork (.discard 24) (.fork (.discard 6) .test))) (.fork (.discard 512) (.fork (.discard 24) (.fork (.discard 6) .test)))))))
theorem part2545_ok : walk 7352 13 part2545 = true := by decide +kernel

def part2549 : Tree := (.discard 1)
theorem part2549_ok : walk 696 11 part2549 = true := by decide +kernel

def part2550 : Tree := (.discard 1)
theorem part2550_ok : walk 1720 12 part2550 = true := by decide +kernel

def part2551 : Tree := (.discard 1)
theorem part2551_ok : walk 3768 14 part2551 = true := by decide +kernel

def part2552 : Tree := (.fork (.discard 1) (.fork (.fork (.discard 160) (.fork (.discard 280) (.fork (.discard 6) .test))) (.fork (.discard 160) (.fork (.discard 280) (.fork (.discard 6) .test)))))
theorem part2552_ok : walk 11960 15 part2552 = true := by decide +kernel

def part2553 : Tree := (.fork (.discard 160) (.fork (.discard 25) (.fork .test .test)))
theorem part2553_ok : walk 28344 17 part2553 = true := by decide +kernel

def part2554 : Tree := (.fork (.discard 160) (.fork (.discard 25) (.fork .test .test)))
theorem part2554_ok : walk 93880 17 part2554 = true := by decide +kernel

def part2556 : Tree := (.fork (.discard 160) (.fork (.discard 280) (.fork .test .test)))
theorem part2556_ok : walk 61112 17 part2556 = true := by decide +kernel

def part2557 : Tree := (.fork (.discard 160) (.fork (.discard 280) (.fork .test .test)))
theorem part2557_ok : walk 126648 17 part2557 = true := by decide +kernel

def part2562 : Tree := (.discard 6)
theorem part2562_ok : walk 7864 14 part2562 = true := by decide +kernel

def part2563 : Tree := (.discard 6)
theorem part2563_ok : walk 16056 15 part2563 = true := by decide +kernel

def part2564 : Tree := (.fork (.fork (.discard 514) (.fork (.discard 6) .test)) (.fork (.fork (.discard 664) .test) (.fork (.discard 6) .test)))
theorem part2564_ok : walk 32440 17 part2564 = true := by decide +kernel

def part2565 : Tree := (.fork (.discard 515) (.fork (.discard 6) .test))
theorem part2565_ok : walk 97976 18 part2565 = true := by decide +kernel

def part2566 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2566_ok : walk 229048 18 part2566 = true := by decide +kernel

def part2569 : Tree := (.fork (.discard 514) (.fork (.discard 6) .test))
theorem part2569_ok : walk 65208 18 part2569 = true := by decide +kernel

def part2570 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2570_ok : walk 196280 18 part2570 = true := by decide +kernel

def part2572 : Tree := (.fork (.discard 515) (.fork (.discard 6) .test))
theorem part2572_ok : walk 130744 18 part2572 = true := by decide +kernel

def part2573 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2573_ok : walk 261816 18 part2573 = true := by decide +kernel

def part2583 : Tree := (.discard 24)
theorem part2583_ok : walk 440 10 part2583 = true := by decide +kernel

def part2584 : Tree := (.discard 1)
theorem part2584_ok : walk 952 11 part2584 = true := by decide +kernel

def part2585 : Tree := (.discard 1)
theorem part2585_ok : walk 1976 12 part2585 = true := by decide +kernel

def part2586 : Tree := (.discard 1)
theorem part2586_ok : walk 4024 14 part2586 = true := by decide +kernel

def part2587 : Tree := (.discard 1)
theorem part2587_ok : walk 12216 15 part2587 = true := by decide +kernel

def part2588 : Tree := (.discard 1)
theorem part2588_ok : walk 28600 16 part2588 = true := by decide +kernel

def part2589 : Tree := (.fork (.discard 160) (.fork (.discard 24) (.fork .test .test)))
theorem part2589_ok : walk 61368 17 part2589 = true := by decide +kernel

def part2590 : Tree := (.fork (.discard 160) (.fork (.discard 24) (.fork .test .test)))
theorem part2590_ok : walk 126904 17 part2590 = true := by decide +kernel

def part2595 : Tree := (.discard 7)
theorem part2595_ok : walk 8120 14 part2595 = true := by decide +kernel

def part2596 : Tree := (.discard 7)
theorem part2596_ok : walk 16312 16 part2596 = true := by decide +kernel

def part2597 : Tree := (.fork (.discard 514) (.fork (.discard 7) .test))
theorem part2597_ok : walk 49080 18 part2597 = true := by decide +kernel

def part2598 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part2598_ok : walk 180152 18 part2598 = true := by decide +kernel

def part2600 : Tree := (.fork (.fork (.discard 514) .test) (.fork (.discard 7) .test))
theorem part2600_ok : walk 114616 18 part2600 = true := by decide +kernel

def part2601 : Tree := (.fork (.fork .test .test) (.fork (.discard 7) .test))
theorem part2601_ok : walk 245688 18 part2601 = true := by decide +kernel

def part2605 : Tree := (.discard 24)
theorem part2605_ok : walk 32696 16 part2605 = true := by decide +kernel

def part2606 : Tree := (.fork (.discard 514) (.fork .test .test))
theorem part2606_ok : walk 65464 18 part2606 = true := by decide +kernel

def part2607 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2607_ok : walk 196536 18 part2607 = true := by decide +kernel

def part2609 : Tree := (.fork (.fork (.discard 514) .test) (.fork .test .test))
theorem part2609_ok : walk 131000 18 part2609 = true := by decide +kernel

def part2610 : Tree := (.fork (.discard 24) (.fork .test .test))
theorem part2610_ok : walk 262072 18 part2610 = true := by decide +kernel

def part2622 : Tree := (.discard 6)
theorem part2622_ok : walk 120 8 part2622 = true := by decide +kernel

def part2623 : Tree := (.discard 6)
theorem part2623_ok : walk 248 9 part2623 = true := by decide +kernel

def part2624 : Tree := (.discard 24)
theorem part2624_ok : walk 504 10 part2624 = true := by decide +kernel

def part2625 : Tree := (.discard 1)
theorem part2625_ok : walk 1016 11 part2625 = true := by decide +kernel

def part2626 : Tree := (.discard 1)
theorem part2626_ok : walk 2040 12 part2626 = true := by decide +kernel

def part2627 : Tree := (.discard 1)
theorem part2627_ok : walk 4088 13 part2627 = true := by decide +kernel

def part2628 : Tree := (.discard 1)
theorem part2628_ok : walk 8184 14 part2628 = true := by decide +kernel

def part2629 : Tree := (.discard 1)
theorem part2629_ok : walk 16376 15 part2629 = true := by decide +kernel

def part2630 : Tree := (.discard 1)
theorem part2630_ok : walk 32760 16 part2630 = true := by decide +kernel

def part2631 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2631_ok : walk 65528 18 part2631 = true := by decide +kernel

def part2632 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part2632_ok : walk 196600 18 part2632 = true := by decide +kernel

def part2634 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2634_ok : walk 131064 18 part2634 = true := by decide +kernel

def part2635 : Tree := (.fork (.discard 24) (.fork (.discard 6) .test))
theorem part2635_ok : walk 262136 18 part2635 = true := by decide +kernel

def part2651 : Tree := (.discard 120)
theorem part2651_ok : walk 4 4 part2651 = true := by decide +kernel

def part2652 : Tree := (.discard 2)
theorem part2652_ok : walk 12 6 part2652 = true := by decide +kernel

def part2653 : Tree := (.discard 2)
theorem part2653_ok : walk 44 7 part2653 = true := by decide +kernel

def part2654 : Tree := (.discard 6)
theorem part2654_ok : walk 108 8 part2654 = true := by decide +kernel

def part2655 : Tree := (.discard 6)
theorem part2655_ok : walk 236 9 part2655 = true := by decide +kernel

def part2656 : Tree := (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 304) (.fork (.discard 6) .test)))) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))))))))
theorem part2656_ok : walk 492 11 part2656 = true := by decide +kernel

def part2657 : Tree := (.discard 28)
theorem part2657_ok : walk 1516 13 part2657 = true := by decide +kernel

def part2658 : Tree := (.discard 6)
theorem part2658_ok : walk 5612 15 part2658 = true := by decide +kernel

def part2659 : Tree := (.discard 104)
theorem part2659_ok : walk 21996 16 part2659 = true := by decide +kernel

def part2660 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part2660_ok : walk 54764 17 part2660 = true := by decide +kernel

def part2661 : Tree := (.fork (.fork (.discard 328) .test) (.fork (.discard 6) .test))
theorem part2661_ok : walk 120300 18 part2661 = true := by decide +kernel

def part2662 : Tree := (.fork (.fork (.discard 328) .test) (.fork (.discard 6) .test))
theorem part2662_ok : walk 251372 18 part2662 = true := by decide +kernel

def part2667 : Tree := (.fork (.fork (.discard 2) (.fork (.discard 126) (.fork (.discard 304) (.fork (.discard 126) .test)))) (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork (.discard 328) .test) (.fork (.discard 126) .test)))))
theorem part2667_ok : walk 13804 15 part2667 = true := by decide +kernel

def part2668 : Tree := (.fork (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 304) (.fork (.discard 304) .test)))) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test)))))
theorem part2668_ok : walk 30188 15 part2668 = true := by decide +kernel

def part2672 : Tree := (.fork (.discard 120) (.fork (.discard 6) (.fork (.discard 6) (.fork (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 304) (.fork (.discard 6) .test)))) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))))))
theorem part2672_ok : walk 3564 12 part2672 = true := by decide +kernel

def part2675 : Tree := (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))))))))
theorem part2675_ok : walk 1004 11 part2675 = true := by decide +kernel

def part2676 : Tree := (.discard 28)
theorem part2676_ok : walk 2028 13 part2676 = true := by decide +kernel

def part2677 : Tree := (.discard 6)
theorem part2677_ok : walk 6124 15 part2677 = true := by decide +kernel

def part2678 : Tree := (.discard 104)
theorem part2678_ok : walk 22508 16 part2678 = true := by decide +kernel

def part2679 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))
theorem part2679_ok : walk 55276 17 part2679 = true := by decide +kernel

def part2680 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2680_ok : walk 120812 18 part2680 = true := by decide +kernel

def part2681 : Tree := (.fork (.fork .test .test) (.fork (.discard 6) .test))
theorem part2681_ok : walk 251884 18 part2681 = true := by decide +kernel

def part2686 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork (.discard 339) .test) (.fork (.discard 126) .test))))
theorem part2686_ok : walk 14316 16 part2686 = true := by decide +kernel

def part2687 : Tree := (.fork (.discard 2) (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test))))
theorem part2687_ok : walk 47084 16 part2687 = true := by decide +kernel

def part2689 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork (.discard 339) .test) (.fork .test .test))))
theorem part2689_ok : walk 30700 16 part2689 = true := by decide +kernel

def part2690 : Tree := (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))
theorem part2690_ok : walk 63468 16 part2690 = true := by decide +kernel

def part2695 : Tree := (.fork (.discard 120) (.fork (.discard 6) (.fork (.discard 6) (.fork (.fork (.discard 2) (.fork (.discard 2) (.fork (.fork (.discard 352) .test) (.fork (.discard 6) .test)))) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test))))))))
theorem part2695_ok : walk 4076 12 part2695 = true := by decide +kernel

def part2703 : Tree := (.discard 26)
theorem part2703_ok : walk 28 7 part2703 = true := by decide +kernel

def part2704 : Tree := (.discard 6)
theorem part2704_ok : walk 92 9 part2704 = true := by decide +kernel

def part2705 : Tree := (.discard 26)
theorem part2705_ok : walk 348 10 part2705 = true := by decide +kernel

def part2706 : Tree := (.discard 1)
theorem part2706_ok : walk 860 11 part2706 = true := by decide +kernel

def part2707 : Tree := (.discard 26)
theorem part2707_ok : walk 1884 12 part2707 = true := by decide +kernel

def part2708 : Tree := (.discard 6)
theorem part2708_ok : walk 3932 14 part2708 = true := by decide +kernel

def part2709 : Tree := (.fork (.discard 121) (.fork (.discard 26) (.fork (.discard 121) (.fork (.fork .test .test) (.fork (.discard 6) .test)))))
theorem part2709_ok : walk 12124 15 part2709 = true := by decide +kernel

def part2710 : Tree := (.discard 26)
theorem part2710_ok : walk 28508 17 part2710 = true := by decide +kernel

def part2711 : Tree := (.fork (.discard 26) (.fork .test .test))
theorem part2711_ok : walk 94044 18 part2711 = true := by decide +kernel

def part2712 : Tree := (.fork (.discard 26) (.fork .test .test))
theorem part2712_ok : walk 225116 18 part2712 = true := by decide +kernel

def part2715 : Tree := (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork .test .test))))
theorem part2715_ok : walk 61276 16 part2715 = true := by decide +kernel

def part2719 : Tree := (.fork (.discard 6) (.fork (.discard 6) (.fork (.fork (.discard 26) (.fork (.fork (.discard 26) (.fork (.discard 6) .test)) (.fork (.discard 26) (.fork (.discard 6) .test)))) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 6) .test)))))))
theorem part2719_ok : walk 8028 13 part2719 = true := by decide +kernel

def part2725 : Tree := (.discard 1)
theorem part2725_ok : walk 220 11 part2725 = true := by decide +kernel

def part2726 : Tree := (.discard 26)
theorem part2726_ok : walk 1244 12 part2726 = true := by decide +kernel

def part2727 : Tree := (.discard 7)
theorem part2727_ok : walk 3292 15 part2727 = true := by decide +kernel

def part2728 : Tree := (.fork (.fork (.fork (.discard 26) (.fork (.discard 7) .test)) (.fork (.discard 26) (.fork (.discard 7) .test))) (.fork (.discard 121) (.fork (.discard 243) (.fork (.discard 7) .test))))
theorem part2728_ok : walk 19676 16 part2728 = true := by decide +kernel

def part2729 : Tree := (.fork (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 67) .test))) (.fork (.discard 126) (.fork (.discard 243) (.fork (.discard 126) .test))))
theorem part2729_ok : walk 52444 16 part2729 = true := by decide +kernel

def part2732 : Tree := (.fork (.discard 121) (.fork (.fork (.discard 26) (.fork (.discard 440) (.fork (.discard 26) (.fork (.discard 304) .test)))) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 396) .test))))))
theorem part2732_ok : walk 11484 14 part2732 = true := by decide +kernel

def part2734 : Tree := (.fork (.discard 126) (.fork (.discard 126) (.fork (.discard 314) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 126) .test)))))))
theorem part2734_ok : walk 7388 13 part2734 = true := by decide +kernel

def part2738 : Tree := (.discard 1)
theorem part2738_ok : walk 732 11 part2738 = true := by decide +kernel

def part2739 : Tree := (.discard 27)
theorem part2739_ok : walk 1756 12 part2739 = true := by decide +kernel

def part2740 : Tree := (.fork (.discard 7) (.fork (.discard 7) (.fork (.fork (.discard 37) (.fork (.discard 37) (.fork (.discard 7) .test))) (.fork (.discard 121) (.fork (.discard 243) (.fork (.discard 7) .test))))))
theorem part2740_ok : walk 3804 14 part2740 = true := by decide +kernel

def part2741 : Tree := (.discard 121)
theorem part2741_ok : walk 11996 15 part2741 = true := by decide +kernel

def part2742 : Tree := (.fork (.discard 37) (.fork (.discard 37) (.fork .test .test)))
theorem part2742_ok : walk 28380 17 part2742 = true := by decide +kernel

def part2743 : Tree := (.fork (.discard 148) (.fork (.discard 148) (.fork .test .test)))
theorem part2743_ok : walk 93916 17 part2743 = true := by decide +kernel

def part2745 : Tree := (.fork (.discard 243) (.fork (.fork (.discard 163) (.fork (.discard 181) .test)) (.fork (.discard 243) (.fork .test .test))))
theorem part2745_ok : walk 61148 16 part2745 = true := by decide +kernel

def part2749 : Tree := (.discard 126)
theorem part2749_ok : walk 7900 14 part2749 = true := by decide +kernel

def part2750 : Tree := (.discard 126)
theorem part2750_ok : walk 16092 15 part2750 = true := by decide +kernel

def part2751 : Tree := (.fork (.fork (.discard 37) (.fork (.discard 82) .test)) (.fork (.discard 37) (.fork (.discard 442) .test)))
theorem part2751_ok : walk 32476 17 part2751 = true := by decide +kernel

def part2752 : Tree := (.fork (.discard 126) (.fork (.fork (.discard 331) .test) (.fork (.discard 126) .test)))
theorem part2752_ok : walk 98012 17 part2752 = true := by decide +kernel

def part2754 : Tree := (.fork (.fork (.discard 37) (.fork (.discard 82) .test)) (.fork (.discard 37) (.fork .test .test)))
theorem part2754_ok : walk 65244 17 part2754 = true := by decide +kernel

def part2755 : Tree := (.fork (.discard 126) (.fork (.fork .test .test) (.fork (.discard 126) .test)))
theorem part2755_ok : walk 130780 17 part2755 = true := by decide +kernel

def part2764 : Tree := (.discard 26)
theorem part2764_ok : walk 476 10 part2764 = true := by decide +kernel

def part2765 : Tree := (.discard 1)
theorem part2765_ok : walk 988 11 part2765 = true := by decide +kernel

def part2766 : Tree := (.discard 26)
theorem part2766_ok : walk 2012 12 part2766 = true := by decide +kernel

def part2767 : Tree := (.fork (.discard 7) (.fork (.discard 121) (.fork (.discard 121) (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork .test .test)))))))
theorem part2767_ok : walk 4060 13 part2767 = true := by decide +kernel

def part2768 : Tree := (.discard 7)
theorem part2768_ok : walk 8156 15 part2768 = true := by decide +kernel

def part2769 : Tree := (.discard 7)
theorem part2769_ok : walk 24540 16 part2769 = true := by decide +kernel

def part2770 : Tree := (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 7) .test)))
theorem part2770_ok : walk 57308 17 part2770 = true := by decide +kernel

def part2771 : Tree := (.fork (.fork (.discard 253) (.fork (.discard 7) .test)) (.fork (.fork (.discard 547) .test) (.fork (.discard 7) .test)))
theorem part2771_ok : walk 122844 17 part2771 = true := by decide +kernel

def part2775 : Tree := (.fork (.discard 127) (.fork (.discard 26) (.fork (.discard 127) (.fork (.fork .test .test) (.fork (.discard 127) .test)))))
theorem part2775_ok : walk 16348 15 part2775 = true := by decide +kernel

def part2776 : Tree := (.discard 26)
theorem part2776_ok : walk 32732 17 part2776 = true := by decide +kernel

def part2777 : Tree := (.fork (.discard 26) (.fork .test .test))
theorem part2777_ok : walk 98268 18 part2777 = true := by decide +kernel

def part2778 : Tree := (.fork (.discard 26) (.fork .test .test))
theorem part2778_ok : walk 229340 18 part2778 = true := by decide +kernel

def part2781 : Tree := (.fork (.discard 26) (.fork (.discard 26) (.fork (.discard 26) (.fork .test .test))))
theorem part2781_ok : walk 65500 16 part2781 = true := by decide +kernel

def part2792 : Tree := (.discard 120)
theorem part2792_ok : walk 60 7 part2792 = true := by decide +kernel

def part2793 : Tree := (.discard 6)
theorem part2793_ok : walk 124 8 part2793 = true := by decide +kernel

def part2794 : Tree := (.discard 6)
theorem part2794_ok : walk 252 9 part2794 = true := by decide +kernel

def part2795 : Tree := (.discard 1)
theorem part2795_ok : walk 508 11 part2795 = true := by decide +kernel

def part2796 : Tree := (.discard 1)
theorem part2796_ok : walk 1532 12 part2796 = true := by decide +kernel

def part2797 : Tree := (.discard 1)
theorem part2797_ok : walk 3580 13 part2797 = true := by decide +kernel

def part2798 : Tree := (.discard 1)
theorem part2798_ok : walk 7676 14 part2798 = true := by decide +kernel

def part2799 : Tree := (.discard 1)
theorem part2799_ok : walk 15868 15 part2799 = true := by decide +kernel

def part2800 : Tree := (.fork (.fork (.fork (.discard 304) (.fork (.discard 6) .test)) (.fork (.discard 304) (.fork (.discard 6) .test))) (.fork (.discard 120) (.fork (.discard 304) (.fork (.discard 6) .test))))
theorem part2800_ok : walk 32252 16 part2800 = true := by decide +kernel

def part2801 : Tree := (.fork (.fork (.discard 576) (.fork (.discard 328) (.fork (.discard 6) .test))) (.fork (.discard 120) (.fork (.fork (.discard 328) .test) (.fork (.discard 6) .test))))
theorem part2801_ok : walk 65020 16 part2801 = true := by decide +kernel

def part2808 : Tree := (.discard 1)
theorem part2808_ok : walk 1020 11 part2808 = true := by decide +kernel

def part2809 : Tree := (.discard 1)
theorem part2809_ok : walk 2044 12 part2809 = true := by decide +kernel

def part2810 : Tree := (.discard 1)
theorem part2810_ok : walk 4092 13 part2810 = true := by decide +kernel

def part2811 : Tree := (.discard 1)
theorem part2811_ok : walk 8188 14 part2811 = true := by decide +kernel

def part2812 : Tree := (.discard 1)
theorem part2812_ok : walk 16380 15 part2812 = true := by decide +kernel

def part2813 : Tree := (.discard 1)
theorem part2813_ok : walk 32764 16 part2813 = true := by decide +kernel

def part2814 : Tree := (.fork (.discard 576) (.fork (.discard 578) (.fork (.discard 6) .test)))
theorem part2814_ok : walk 65532 17 part2814 = true := by decide +kernel

def part2815 : Tree := (.fork (.discard 120) (.fork (.fork .test .test) (.fork (.discard 6) .test)))
theorem part2815_ok : walk 131068 17 part2815 = true := by decide +kernel

def part2831 : Tree := (.discard 24)
theorem part2831_ok : walk 2 3 part2831 = true := by decide +kernel

def part2832 : Tree := (.discard 120)
theorem part2832_ok : walk 6 4 part2832 = true := by decide +kernel

def part2833 : Tree := (.discard 2)
theorem part2833_ok : walk 14 5 part2833 = true := by decide +kernel

def part2834 : Tree := (.discard 2)
theorem part2834_ok : walk 30 6 part2834 = true := by decide +kernel

def part2835 : Tree := (.discard 2)
theorem part2835_ok : walk 62 7 part2835 = true := by decide +kernel

def part2836 : Tree := (.fork (.discard 60) (.fork (.discard 24) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 60) (.fork (.fork (.discard 121) (.fork (.discard 2) (.fork (.discard 60) (.fork (.fork (.discard 60) .test) (.fork (.discard 60) .test))))) (.fork (.discard 24) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 60) .test))))))))))))
theorem part2836_ok : walk 126 8 part2836 = true := by decide +kernel

def part2837 : Tree := (.fork (.discard 120) (.fork (.discard 24) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork .test .test))))))))))))
theorem part2837_ok : walk 254 8 part2837 = true := by decide +kernel

def part2845 : Tree := (.fork (.discard 6) (.fork (.discard 24) (.fork (.discard 120) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) (.fork (.discard 6) (.fork (.discard 24) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 1) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 2) (.fork (.discard 6) .test)))))))))))))))))))
theorem part2845_ok : walk 1 1 part2845 = true := by decide +kernel

def part2 : Tree := (.fork part0 part1)
theorem part2_ok : walk 0 17 part2 = true :=
  join (m := 0) (d := 17) part0_ok part1_ok

def part4 : Tree := (.fork part2 part3)
theorem part4_ok : walk 0 16 part4 = true :=
  join (m := 0) (d := 16) part2_ok part3_ok

def part7 : Tree := (.fork part5 part6)
theorem part7_ok : walk 32768 17 part7 = true :=
  join (m := 32768) (d := 17) part5_ok part6_ok

def part9 : Tree := (.fork part7 part8)
theorem part9_ok : walk 32768 16 part9 = true :=
  join (m := 32768) (d := 16) part7_ok part8_ok

def part10 : Tree := (.fork part4 part9)
theorem part10_ok : walk 0 15 part10 = true :=
  join (m := 0) (d := 15) part4_ok part9_ok

def part15 : Tree := (.fork part13 part14)
theorem part15_ok : walk 114688 17 part15 = true :=
  join (m := 114688) (d := 17) part13_ok part14_ok

def part16 : Tree := (.fork part12 part15)
theorem part16_ok : walk 49152 16 part16 = true :=
  join (m := 49152) (d := 16) part12_ok part15_ok

def part17 : Tree := (.fork part11 part16)
theorem part17_ok : walk 16384 15 part17 = true :=
  join (m := 16384) (d := 15) part11_ok part16_ok

def part18 : Tree := (.fork part10 part17)
theorem part18_ok : walk 0 14 part18 = true :=
  join (m := 0) (d := 14) part10_ok part17_ok

def part20 : Tree := (.fork part18 part19)
theorem part20_ok : walk 0 13 part20 = true :=
  join (m := 0) (d := 13) part18_ok part19_ok

def part26 : Tree := (.fork part24 part25)
theorem part26_ok : walk 118784 17 part26 = true :=
  join (m := 118784) (d := 17) part24_ok part25_ok

def part27 : Tree := (.fork part23 part26)
theorem part27_ok : walk 53248 16 part27 = true :=
  join (m := 53248) (d := 16) part23_ok part26_ok

def part28 : Tree := (.fork part22 part27)
theorem part28_ok : walk 20480 15 part28 = true :=
  join (m := 20480) (d := 15) part22_ok part27_ok

def part29 : Tree := (.fork part21 part28)
theorem part29_ok : walk 4096 14 part29 = true :=
  join (m := 4096) (d := 14) part21_ok part28_ok

def part32 : Tree := (.fork part30 part31)
theorem part32_ok : walk 12288 15 part32 = true :=
  join (m := 12288) (d := 15) part30_ok part31_ok

def part34 : Tree := (.fork part32 part33)
theorem part34_ok : walk 12288 14 part34 = true :=
  join (m := 12288) (d := 14) part32_ok part33_ok

def part35 : Tree := (.fork part29 part34)
theorem part35_ok : walk 4096 13 part35 = true :=
  join (m := 4096) (d := 13) part29_ok part34_ok

def part36 : Tree := (.fork part20 part35)
theorem part36_ok : walk 0 12 part36 = true :=
  join (m := 0) (d := 12) part20_ok part35_ok

def part38 : Tree := (.fork part36 part37)
theorem part38_ok : walk 0 11 part38 = true :=
  join (m := 0) (d := 11) part36_ok part37_ok

def part40 : Tree := (.fork part38 part39)
theorem part40_ok : walk 0 10 part40 = true :=
  join (m := 0) (d := 10) part38_ok part39_ok

def part44 : Tree := (.fork part42 part43)
theorem part44_ok : walk 33280 17 part44 = true :=
  join (m := 33280) (d := 17) part42_ok part43_ok

def part46 : Tree := (.fork part44 part45)
theorem part46_ok : walk 33280 16 part46 = true :=
  join (m := 33280) (d := 16) part44_ok part45_ok

def part47 : Tree := (.fork part41 part46)
theorem part47_ok : walk 512 15 part47 = true :=
  join (m := 512) (d := 15) part41_ok part46_ok

def part51 : Tree := (.fork part49 part50)
theorem part51_ok : walk 82432 18 part51 = true :=
  join (m := 82432) (d := 18) part49_ok part50_ok

def part53 : Tree := (.fork part51 part52)
theorem part53_ok : walk 82432 17 part53 = true :=
  join (m := 82432) (d := 17) part51_ok part52_ok

def part54 : Tree := (.fork part48 part53)
theorem part54_ok : walk 16896 16 part54 = true :=
  join (m := 16896) (d := 16) part48_ok part53_ok

def part59 : Tree := (.fork part57 part58)
theorem part59_ok : walk 246272 18 part59 = true :=
  join (m := 246272) (d := 18) part57_ok part58_ok

def part60 : Tree := (.fork part56 part59)
theorem part60_ok : walk 115200 17 part60 = true :=
  join (m := 115200) (d := 17) part56_ok part59_ok

def part61 : Tree := (.fork part55 part60)
theorem part61_ok : walk 49664 16 part61 = true :=
  join (m := 49664) (d := 16) part55_ok part60_ok

def part62 : Tree := (.fork part54 part61)
theorem part62_ok : walk 16896 15 part62 = true :=
  join (m := 16896) (d := 15) part54_ok part61_ok

def part63 : Tree := (.fork part47 part62)
theorem part63_ok : walk 512 14 part63 = true :=
  join (m := 512) (d := 14) part47_ok part62_ok

def part69 : Tree := (.fork part67 part68)
theorem part69_ok : walk 221696 18 part69 = true :=
  join (m := 221696) (d := 18) part67_ok part68_ok

def part70 : Tree := (.fork part66 part69)
theorem part70_ok : walk 90624 17 part70 = true :=
  join (m := 90624) (d := 17) part66_ok part69_ok

def part71 : Tree := (.fork part65 part70)
theorem part71_ok : walk 25088 16 part71 = true :=
  join (m := 25088) (d := 16) part65_ok part70_ok

def part73 : Tree := (.fork part71 part72)
theorem part73_ok : walk 25088 15 part73 = true :=
  join (m := 25088) (d := 15) part71_ok part72_ok

def part74 : Tree := (.fork part64 part73)
theorem part74_ok : walk 8704 14 part74 = true :=
  join (m := 8704) (d := 14) part64_ok part73_ok

def part75 : Tree := (.fork part63 part74)
theorem part75_ok : walk 512 13 part75 = true :=
  join (m := 512) (d := 13) part63_ok part74_ok

def part80 : Tree := (.fork part78 part79)
theorem part80_ok : walk 86528 17 part80 = true :=
  join (m := 86528) (d := 17) part78_ok part79_ok

def part81 : Tree := (.fork part77 part80)
theorem part81_ok : walk 20992 16 part81 = true :=
  join (m := 20992) (d := 16) part77_ok part80_ok

def part85 : Tree := (.fork part83 part84)
theorem part85_ok : walk 119296 17 part85 = true :=
  join (m := 119296) (d := 17) part83_ok part84_ok

def part86 : Tree := (.fork part82 part85)
theorem part86_ok : walk 53760 16 part86 = true :=
  join (m := 53760) (d := 16) part82_ok part85_ok

def part87 : Tree := (.fork part81 part86)
theorem part87_ok : walk 20992 15 part87 = true :=
  join (m := 20992) (d := 15) part81_ok part86_ok

def part88 : Tree := (.fork part76 part87)
theorem part88_ok : walk 4608 14 part88 = true :=
  join (m := 4608) (d := 14) part76_ok part87_ok

def part91 : Tree := (.fork part89 part90)
theorem part91_ok : walk 12800 15 part91 = true :=
  join (m := 12800) (d := 15) part89_ok part90_ok

def part96 : Tree := (.fork part94 part95)
theorem part96_ok : walk 225792 18 part96 = true :=
  join (m := 225792) (d := 18) part94_ok part95_ok

def part97 : Tree := (.fork part93 part96)
theorem part97_ok : walk 94720 17 part97 = true :=
  join (m := 94720) (d := 17) part93_ok part96_ok

def part98 : Tree := (.fork part92 part97)
theorem part98_ok : walk 29184 16 part98 = true :=
  join (m := 29184) (d := 16) part92_ok part97_ok

def part100 : Tree := (.fork part98 part99)
theorem part100_ok : walk 29184 15 part100 = true :=
  join (m := 29184) (d := 15) part98_ok part99_ok

def part101 : Tree := (.fork part91 part100)
theorem part101_ok : walk 12800 14 part101 = true :=
  join (m := 12800) (d := 14) part91_ok part100_ok

def part102 : Tree := (.fork part88 part101)
theorem part102_ok : walk 4608 13 part102 = true :=
  join (m := 4608) (d := 13) part88_ok part101_ok

def part103 : Tree := (.fork part75 part102)
theorem part103_ok : walk 512 12 part103 = true :=
  join (m := 512) (d := 12) part75_ok part102_ok

def part109 : Tree := (.fork part107 part108)
theorem part109_ok : walk 31232 15 part109 = true :=
  join (m := 31232) (d := 15) part107_ok part108_ok

def part110 : Tree := (.fork part106 part109)
theorem part110_ok : walk 14848 14 part110 = true :=
  join (m := 14848) (d := 14) part106_ok part109_ok

def part111 : Tree := (.fork part105 part110)
theorem part111_ok : walk 6656 13 part111 = true :=
  join (m := 6656) (d := 13) part105_ok part110_ok

def part112 : Tree := (.fork part104 part111)
theorem part112_ok : walk 2560 12 part112 = true :=
  join (m := 2560) (d := 12) part104_ok part111_ok

def part113 : Tree := (.fork part103 part112)
theorem part113_ok : walk 512 11 part113 = true :=
  join (m := 512) (d := 11) part103_ok part112_ok

def part116 : Tree := (.fork part114 part115)
theorem part116_ok : walk 1536 17 part116 = true :=
  join (m := 1536) (d := 17) part114_ok part115_ok

def part118 : Tree := (.fork part116 part117)
theorem part118_ok : walk 1536 16 part118 = true :=
  join (m := 1536) (d := 16) part116_ok part117_ok

def part121 : Tree := (.fork part119 part120)
theorem part121_ok : walk 34304 17 part121 = true :=
  join (m := 34304) (d := 17) part119_ok part120_ok

def part123 : Tree := (.fork part121 part122)
theorem part123_ok : walk 34304 16 part123 = true :=
  join (m := 34304) (d := 16) part121_ok part122_ok

def part124 : Tree := (.fork part118 part123)
theorem part124_ok : walk 1536 15 part124 = true :=
  join (m := 1536) (d := 15) part118_ok part123_ok

def part128 : Tree := (.fork part126 part127)
theorem part128_ok : walk 148992 18 part128 = true :=
  join (m := 148992) (d := 18) part126_ok part127_ok

def part129 : Tree := (.fork part125 part128)
theorem part129_ok : walk 17920 17 part129 = true :=
  join (m := 17920) (d := 17) part125_ok part128_ok

def part132 : Tree := (.fork part130 part131)
theorem part132_ok : walk 83456 18 part132 = true :=
  join (m := 83456) (d := 18) part130_ok part131_ok

def part135 : Tree := (.fork part133 part134)
theorem part135_ok : walk 214528 18 part135 = true :=
  join (m := 214528) (d := 18) part133_ok part134_ok

def part136 : Tree := (.fork part132 part135)
theorem part136_ok : walk 83456 17 part136 = true :=
  join (m := 83456) (d := 17) part132_ok part135_ok

def part137 : Tree := (.fork part129 part136)
theorem part137_ok : walk 17920 16 part137 = true :=
  join (m := 17920) (d := 16) part129_ok part136_ok

def part142 : Tree := (.fork part140 part141)
theorem part142_ok : walk 247296 18 part142 = true :=
  join (m := 247296) (d := 18) part140_ok part141_ok

def part143 : Tree := (.fork part139 part142)
theorem part143_ok : walk 116224 17 part143 = true :=
  join (m := 116224) (d := 17) part139_ok part142_ok

def part144 : Tree := (.fork part138 part143)
theorem part144_ok : walk 50688 16 part144 = true :=
  join (m := 50688) (d := 16) part138_ok part143_ok

def part145 : Tree := (.fork part137 part144)
theorem part145_ok : walk 17920 15 part145 = true :=
  join (m := 17920) (d := 15) part137_ok part144_ok

def part146 : Tree := (.fork part124 part145)
theorem part146_ok : walk 1536 14 part146 = true :=
  join (m := 1536) (d := 14) part124_ok part145_ok

def part152 : Tree := (.fork part150 part151)
theorem part152_ok : walk 222720 18 part152 = true :=
  join (m := 222720) (d := 18) part150_ok part151_ok

def part153 : Tree := (.fork part149 part152)
theorem part153_ok : walk 91648 17 part153 = true :=
  join (m := 91648) (d := 17) part149_ok part152_ok

def part154 : Tree := (.fork part148 part153)
theorem part154_ok : walk 26112 16 part154 = true :=
  join (m := 26112) (d := 16) part148_ok part153_ok

def part156 : Tree := (.fork part154 part155)
theorem part156_ok : walk 26112 15 part156 = true :=
  join (m := 26112) (d := 15) part154_ok part155_ok

def part157 : Tree := (.fork part147 part156)
theorem part157_ok : walk 9728 14 part157 = true :=
  join (m := 9728) (d := 14) part147_ok part156_ok

def part158 : Tree := (.fork part146 part157)
theorem part158_ok : walk 1536 13 part158 = true :=
  join (m := 1536) (d := 13) part146_ok part157_ok

def part163 : Tree := (.fork part161 part162)
theorem part163_ok : walk 87552 17 part163 = true :=
  join (m := 87552) (d := 17) part161_ok part162_ok

def part164 : Tree := (.fork part160 part163)
theorem part164_ok : walk 22016 16 part164 = true :=
  join (m := 22016) (d := 16) part160_ok part163_ok

def part168 : Tree := (.fork part166 part167)
theorem part168_ok : walk 120320 17 part168 = true :=
  join (m := 120320) (d := 17) part166_ok part167_ok

def part169 : Tree := (.fork part165 part168)
theorem part169_ok : walk 54784 16 part169 = true :=
  join (m := 54784) (d := 16) part165_ok part168_ok

def part170 : Tree := (.fork part164 part169)
theorem part170_ok : walk 22016 15 part170 = true :=
  join (m := 22016) (d := 15) part164_ok part169_ok

def part171 : Tree := (.fork part159 part170)
theorem part171_ok : walk 5632 14 part171 = true :=
  join (m := 5632) (d := 14) part159_ok part170_ok

def part174 : Tree := (.fork part172 part173)
theorem part174_ok : walk 13824 15 part174 = true :=
  join (m := 13824) (d := 15) part172_ok part173_ok

def part179 : Tree := (.fork part177 part178)
theorem part179_ok : walk 226816 18 part179 = true :=
  join (m := 226816) (d := 18) part177_ok part178_ok

def part180 : Tree := (.fork part176 part179)
theorem part180_ok : walk 95744 17 part180 = true :=
  join (m := 95744) (d := 17) part176_ok part179_ok

def part181 : Tree := (.fork part175 part180)
theorem part181_ok : walk 30208 16 part181 = true :=
  join (m := 30208) (d := 16) part175_ok part180_ok

def part183 : Tree := (.fork part181 part182)
theorem part183_ok : walk 30208 15 part183 = true :=
  join (m := 30208) (d := 15) part181_ok part182_ok

def part184 : Tree := (.fork part174 part183)
theorem part184_ok : walk 13824 14 part184 = true :=
  join (m := 13824) (d := 14) part174_ok part183_ok

def part185 : Tree := (.fork part171 part184)
theorem part185_ok : walk 5632 13 part185 = true :=
  join (m := 5632) (d := 13) part171_ok part184_ok

def part186 : Tree := (.fork part158 part185)
theorem part186_ok : walk 1536 12 part186 = true :=
  join (m := 1536) (d := 12) part158_ok part185_ok

def part192 : Tree := (.fork part190 part191)
theorem part192_ok : walk 32256 15 part192 = true :=
  join (m := 32256) (d := 15) part190_ok part191_ok

def part193 : Tree := (.fork part189 part192)
theorem part193_ok : walk 15872 14 part193 = true :=
  join (m := 15872) (d := 14) part189_ok part192_ok

def part194 : Tree := (.fork part188 part193)
theorem part194_ok : walk 7680 13 part194 = true :=
  join (m := 7680) (d := 13) part188_ok part193_ok

def part195 : Tree := (.fork part187 part194)
theorem part195_ok : walk 3584 12 part195 = true :=
  join (m := 3584) (d := 12) part187_ok part194_ok

def part196 : Tree := (.fork part186 part195)
theorem part196_ok : walk 1536 11 part196 = true :=
  join (m := 1536) (d := 11) part186_ok part195_ok

def part197 : Tree := (.fork part113 part196)
theorem part197_ok : walk 512 10 part197 = true :=
  join (m := 512) (d := 10) part113_ok part196_ok

def part198 : Tree := (.fork part40 part197)
theorem part198_ok : walk 0 9 part198 = true :=
  join (m := 0) (d := 9) part40_ok part197_ok

def part205 : Tree := (.fork part203 part204)
theorem part205_ok : walk 115456 17 part205 = true :=
  join (m := 115456) (d := 17) part203_ok part204_ok

def part206 : Tree := (.fork part202 part205)
theorem part206_ok : walk 49920 16 part206 = true :=
  join (m := 49920) (d := 16) part202_ok part205_ok

def part207 : Tree := (.fork part201 part206)
theorem part207_ok : walk 17152 15 part207 = true :=
  join (m := 17152) (d := 15) part201_ok part206_ok

def part208 : Tree := (.fork part200 part207)
theorem part208_ok : walk 768 14 part208 = true :=
  join (m := 768) (d := 14) part200_ok part207_ok

def part214 : Tree := (.fork part212 part213)
theorem part214_ok : walk 238336 18 part214 = true :=
  join (m := 238336) (d := 18) part212_ok part213_ok

def part215 : Tree := (.fork part211 part214)
theorem part215_ok : walk 107264 17 part215 = true :=
  join (m := 107264) (d := 17) part211_ok part214_ok

def part216 : Tree := (.fork part210 part215)
theorem part216_ok : walk 41728 16 part216 = true :=
  join (m := 41728) (d := 16) part210_ok part215_ok

def part217 : Tree := (.fork part209 part216)
theorem part217_ok : walk 8960 15 part217 = true :=
  join (m := 8960) (d := 15) part209_ok part216_ok

def part219 : Tree := (.fork part217 part218)
theorem part219_ok : walk 8960 14 part219 = true :=
  join (m := 8960) (d := 14) part217_ok part218_ok

def part220 : Tree := (.fork part208 part219)
theorem part220_ok : walk 768 13 part220 = true :=
  join (m := 768) (d := 13) part208_ok part219_ok

def part224 : Tree := (.fork part222 part223)
theorem part224_ok : walk 37632 17 part224 = true :=
  join (m := 37632) (d := 17) part222_ok part223_ok

def part227 : Tree := (.fork part225 part226)
theorem part227_ok : walk 103168 17 part227 = true :=
  join (m := 103168) (d := 17) part225_ok part226_ok

def part228 : Tree := (.fork part224 part227)
theorem part228_ok : walk 37632 16 part228 = true :=
  join (m := 37632) (d := 16) part224_ok part227_ok

def part229 : Tree := (.fork part221 part228)
theorem part229_ok : walk 4864 15 part229 = true :=
  join (m := 4864) (d := 15) part221_ok part228_ok

def part234 : Tree := (.fork part232 part233)
theorem part234_ok : walk 119552 18 part234 = true :=
  join (m := 119552) (d := 18) part232_ok part233_ok

def part236 : Tree := (.fork part234 part235)
theorem part236_ok : walk 119552 17 part236 = true :=
  join (m := 119552) (d := 17) part234_ok part235_ok

def part237 : Tree := (.fork part231 part236)
theorem part237_ok : walk 54016 16 part237 = true :=
  join (m := 54016) (d := 16) part231_ok part236_ok

def part238 : Tree := (.fork part230 part237)
theorem part238_ok : walk 21248 15 part238 = true :=
  join (m := 21248) (d := 15) part230_ok part237_ok

def part239 : Tree := (.fork part229 part238)
theorem part239_ok : walk 4864 14 part239 = true :=
  join (m := 4864) (d := 14) part229_ok part238_ok

def part243 : Tree := (.fork part241 part242)
theorem part243_ok : walk 78592 18 part243 = true :=
  join (m := 78592) (d := 18) part241_ok part242_ok

def part245 : Tree := (.fork part243 part244)
theorem part245_ok : walk 78592 17 part245 = true :=
  join (m := 78592) (d := 17) part243_ok part244_ok

def part246 : Tree := (.fork part240 part245)
theorem part246_ok : walk 13056 16 part246 = true :=
  join (m := 13056) (d := 16) part240_ok part245_ok

def part251 : Tree := (.fork part249 part250)
theorem part251_ok : walk 242432 18 part251 = true :=
  join (m := 242432) (d := 18) part249_ok part250_ok

def part252 : Tree := (.fork part248 part251)
theorem part252_ok : walk 111360 17 part252 = true :=
  join (m := 111360) (d := 17) part248_ok part251_ok

def part253 : Tree := (.fork part247 part252)
theorem part253_ok : walk 45824 16 part253 = true :=
  join (m := 45824) (d := 16) part247_ok part252_ok

def part254 : Tree := (.fork part246 part253)
theorem part254_ok : walk 13056 15 part254 = true :=
  join (m := 13056) (d := 15) part246_ok part253_ok

def part256 : Tree := (.fork part254 part255)
theorem part256_ok : walk 13056 14 part256 = true :=
  join (m := 13056) (d := 14) part254_ok part255_ok

def part257 : Tree := (.fork part239 part256)
theorem part257_ok : walk 4864 13 part257 = true :=
  join (m := 4864) (d := 13) part239_ok part256_ok

def part258 : Tree := (.fork part220 part257)
theorem part258_ok : walk 768 12 part258 = true :=
  join (m := 768) (d := 12) part220_ok part257_ok

def part263 : Tree := (.fork part261 part262)
theorem part263_ok : walk 166656 18 part263 = true :=
  join (m := 166656) (d := 18) part261_ok part262_ok

def part264 : Tree := (.fork part260 part263)
theorem part264_ok : walk 35584 17 part264 = true :=
  join (m := 35584) (d := 17) part260_ok part263_ok

def part266 : Tree := (.fork part264 part265)
theorem part266_ok : walk 35584 16 part266 = true :=
  join (m := 35584) (d := 16) part264_ok part265_ok

def part267 : Tree := (.fork part259 part266)
theorem part267_ok : walk 2816 15 part267 = true :=
  join (m := 2816) (d := 15) part259_ok part266_ok

def part271 : Tree := (.fork part269 part270)
theorem part271_ok : walk 150272 18 part271 = true :=
  join (m := 150272) (d := 18) part269_ok part270_ok

def part272 : Tree := (.fork part268 part271)
theorem part272_ok : walk 19200 17 part272 = true :=
  join (m := 19200) (d := 17) part268_ok part271_ok

def part275 : Tree := (.fork part273 part274)
theorem part275_ok : walk 84736 18 part275 = true :=
  join (m := 84736) (d := 18) part273_ok part274_ok

def part278 : Tree := (.fork part276 part277)
theorem part278_ok : walk 215808 18 part278 = true :=
  join (m := 215808) (d := 18) part276_ok part277_ok

def part279 : Tree := (.fork part275 part278)
theorem part279_ok : walk 84736 17 part279 = true :=
  join (m := 84736) (d := 17) part275_ok part278_ok

def part280 : Tree := (.fork part272 part279)
theorem part280_ok : walk 19200 16 part280 = true :=
  join (m := 19200) (d := 16) part272_ok part279_ok

def part284 : Tree := (.fork part282 part283)
theorem part284_ok : walk 117504 18 part284 = true :=
  join (m := 117504) (d := 18) part282_ok part283_ok

def part287 : Tree := (.fork part285 part286)
theorem part287_ok : walk 248576 18 part287 = true :=
  join (m := 248576) (d := 18) part285_ok part286_ok

def part288 : Tree := (.fork part284 part287)
theorem part288_ok : walk 117504 17 part288 = true :=
  join (m := 117504) (d := 17) part284_ok part287_ok

def part289 : Tree := (.fork part281 part288)
theorem part289_ok : walk 51968 16 part289 = true :=
  join (m := 51968) (d := 16) part281_ok part288_ok

def part290 : Tree := (.fork part280 part289)
theorem part290_ok : walk 19200 15 part290 = true :=
  join (m := 19200) (d := 15) part280_ok part289_ok

def part291 : Tree := (.fork part267 part290)
theorem part291_ok : walk 2816 14 part291 = true :=
  join (m := 2816) (d := 14) part267_ok part290_ok

def part295 : Tree := (.fork part293 part294)
theorem part295_ok : walk 76544 18 part295 = true :=
  join (m := 76544) (d := 18) part293_ok part294_ok

def part298 : Tree := (.fork part296 part297)
theorem part298_ok : walk 207616 18 part298 = true :=
  join (m := 207616) (d := 18) part296_ok part297_ok

def part299 : Tree := (.fork part295 part298)
theorem part299_ok : walk 76544 17 part299 = true :=
  join (m := 76544) (d := 17) part295_ok part298_ok

def part300 : Tree := (.fork part292 part299)
theorem part300_ok : walk 11008 16 part300 = true :=
  join (m := 11008) (d := 16) part292_ok part299_ok

def part305 : Tree := (.fork part303 part304)
theorem part305_ok : walk 240384 18 part305 = true :=
  join (m := 240384) (d := 18) part303_ok part304_ok

def part306 : Tree := (.fork part302 part305)
theorem part306_ok : walk 109312 17 part306 = true :=
  join (m := 109312) (d := 17) part302_ok part305_ok

def part307 : Tree := (.fork part301 part306)
theorem part307_ok : walk 43776 16 part307 = true :=
  join (m := 43776) (d := 16) part301_ok part306_ok

def part308 : Tree := (.fork part300 part307)
theorem part308_ok : walk 11008 15 part308 = true :=
  join (m := 11008) (d := 15) part300_ok part307_ok

def part313 : Tree := (.fork part311 part312)
theorem part313_ok : walk 224000 18 part313 = true :=
  join (m := 224000) (d := 18) part311_ok part312_ok

def part314 : Tree := (.fork part310 part313)
theorem part314_ok : walk 92928 17 part314 = true :=
  join (m := 92928) (d := 17) part310_ok part313_ok

def part315 : Tree := (.fork part309 part314)
theorem part315_ok : walk 27392 16 part315 = true :=
  join (m := 27392) (d := 16) part309_ok part314_ok

def part317 : Tree := (.fork part315 part316)
theorem part317_ok : walk 27392 15 part317 = true :=
  join (m := 27392) (d := 15) part315_ok part316_ok

def part318 : Tree := (.fork part308 part317)
theorem part318_ok : walk 11008 14 part318 = true :=
  join (m := 11008) (d := 14) part308_ok part317_ok

def part319 : Tree := (.fork part291 part318)
theorem part319_ok : walk 2816 13 part319 = true :=
  join (m := 2816) (d := 13) part291_ok part318_ok

def part324 : Tree := (.fork part322 part323)
theorem part324_ok : walk 170752 18 part324 = true :=
  join (m := 170752) (d := 18) part322_ok part323_ok

def part325 : Tree := (.fork part321 part324)
theorem part325_ok : walk 39680 17 part325 = true :=
  join (m := 39680) (d := 17) part321_ok part324_ok

def part328 : Tree := (.fork part326 part327)
theorem part328_ok : walk 105216 18 part328 = true :=
  join (m := 105216) (d := 18) part326_ok part327_ok

def part331 : Tree := (.fork part329 part330)
theorem part331_ok : walk 236288 18 part331 = true :=
  join (m := 236288) (d := 18) part329_ok part330_ok

def part332 : Tree := (.fork part328 part331)
theorem part332_ok : walk 105216 17 part332 = true :=
  join (m := 105216) (d := 17) part328_ok part331_ok

def part333 : Tree := (.fork part325 part332)
theorem part333_ok : walk 39680 16 part333 = true :=
  join (m := 39680) (d := 16) part325_ok part332_ok

def part334 : Tree := (.fork part320 part333)
theorem part334_ok : walk 6912 15 part334 = true :=
  join (m := 6912) (d := 15) part320_ok part333_ok

def part338 : Tree := (.fork part336 part337)
theorem part338_ok : walk 154368 18 part338 = true :=
  join (m := 154368) (d := 18) part336_ok part337_ok

def part339 : Tree := (.fork part335 part338)
theorem part339_ok : walk 23296 17 part339 = true :=
  join (m := 23296) (d := 17) part335_ok part338_ok

def part342 : Tree := (.fork part340 part341)
theorem part342_ok : walk 88832 18 part342 = true :=
  join (m := 88832) (d := 18) part340_ok part341_ok

def part345 : Tree := (.fork part343 part344)
theorem part345_ok : walk 219904 18 part345 = true :=
  join (m := 219904) (d := 18) part343_ok part344_ok

def part346 : Tree := (.fork part342 part345)
theorem part346_ok : walk 88832 17 part346 = true :=
  join (m := 88832) (d := 17) part342_ok part345_ok

def part347 : Tree := (.fork part339 part346)
theorem part347_ok : walk 23296 16 part347 = true :=
  join (m := 23296) (d := 16) part339_ok part346_ok

def part351 : Tree := (.fork part349 part350)
theorem part351_ok : walk 121600 18 part351 = true :=
  join (m := 121600) (d := 18) part349_ok part350_ok

def part354 : Tree := (.fork part352 part353)
theorem part354_ok : walk 252672 18 part354 = true :=
  join (m := 252672) (d := 18) part352_ok part353_ok

def part355 : Tree := (.fork part351 part354)
theorem part355_ok : walk 121600 17 part355 = true :=
  join (m := 121600) (d := 17) part351_ok part354_ok

def part356 : Tree := (.fork part348 part355)
theorem part356_ok : walk 56064 16 part356 = true :=
  join (m := 56064) (d := 16) part348_ok part355_ok

def part357 : Tree := (.fork part347 part356)
theorem part357_ok : walk 23296 15 part357 = true :=
  join (m := 23296) (d := 15) part347_ok part356_ok

def part358 : Tree := (.fork part334 part357)
theorem part358_ok : walk 6912 14 part358 = true :=
  join (m := 6912) (d := 14) part334_ok part357_ok

def part362 : Tree := (.fork part360 part361)
theorem part362_ok : walk 80640 18 part362 = true :=
  join (m := 80640) (d := 18) part360_ok part361_ok

def part365 : Tree := (.fork part363 part364)
theorem part365_ok : walk 211712 18 part365 = true :=
  join (m := 211712) (d := 18) part363_ok part364_ok

def part366 : Tree := (.fork part362 part365)
theorem part366_ok : walk 80640 17 part366 = true :=
  join (m := 80640) (d := 17) part362_ok part365_ok

def part367 : Tree := (.fork part359 part366)
theorem part367_ok : walk 15104 16 part367 = true :=
  join (m := 15104) (d := 16) part359_ok part366_ok

def part372 : Tree := (.fork part370 part371)
theorem part372_ok : walk 244480 18 part372 = true :=
  join (m := 244480) (d := 18) part370_ok part371_ok

def part373 : Tree := (.fork part369 part372)
theorem part373_ok : walk 113408 17 part373 = true :=
  join (m := 113408) (d := 17) part369_ok part372_ok

def part374 : Tree := (.fork part368 part373)
theorem part374_ok : walk 47872 16 part374 = true :=
  join (m := 47872) (d := 16) part368_ok part373_ok

def part375 : Tree := (.fork part367 part374)
theorem part375_ok : walk 15104 15 part375 = true :=
  join (m := 15104) (d := 15) part367_ok part374_ok

def part380 : Tree := (.fork part378 part379)
theorem part380_ok : walk 228096 18 part380 = true :=
  join (m := 228096) (d := 18) part378_ok part379_ok

def part381 : Tree := (.fork part377 part380)
theorem part381_ok : walk 97024 17 part381 = true :=
  join (m := 97024) (d := 17) part377_ok part380_ok

def part382 : Tree := (.fork part376 part381)
theorem part382_ok : walk 31488 16 part382 = true :=
  join (m := 31488) (d := 16) part376_ok part381_ok

def part384 : Tree := (.fork part382 part383)
theorem part384_ok : walk 31488 15 part384 = true :=
  join (m := 31488) (d := 15) part382_ok part383_ok

def part385 : Tree := (.fork part375 part384)
theorem part385_ok : walk 15104 14 part385 = true :=
  join (m := 15104) (d := 14) part375_ok part384_ok

def part386 : Tree := (.fork part358 part385)
theorem part386_ok : walk 6912 13 part386 = true :=
  join (m := 6912) (d := 13) part358_ok part385_ok

def part387 : Tree := (.fork part319 part386)
theorem part387_ok : walk 2816 12 part387 = true :=
  join (m := 2816) (d := 12) part319_ok part386_ok

def part388 : Tree := (.fork part258 part387)
theorem part388_ok : walk 768 11 part388 = true :=
  join (m := 768) (d := 11) part258_ok part387_ok

def part392 : Tree := (.fork part390 part391)
theorem part392_ok : walk 3840 18 part392 = true :=
  join (m := 3840) (d := 18) part390_ok part391_ok

def part394 : Tree := (.fork part392 part393)
theorem part394_ok : walk 3840 17 part394 = true :=
  join (m := 3840) (d := 17) part392_ok part393_ok

def part396 : Tree := (.fork part394 part395)
theorem part396_ok : walk 3840 16 part396 = true :=
  join (m := 3840) (d := 16) part394_ok part395_ok

def part400 : Tree := (.fork part398 part399)
theorem part400_ok : walk 167680 18 part400 = true :=
  join (m := 167680) (d := 18) part398_ok part399_ok

def part401 : Tree := (.fork part397 part400)
theorem part401_ok : walk 36608 17 part401 = true :=
  join (m := 36608) (d := 17) part397_ok part400_ok

def part404 : Tree := (.fork part402 part403)
theorem part404_ok : walk 102144 18 part404 = true :=
  join (m := 102144) (d := 18) part402_ok part403_ok

def part407 : Tree := (.fork part405 part406)
theorem part407_ok : walk 233216 18 part407 = true :=
  join (m := 233216) (d := 18) part405_ok part406_ok

def part408 : Tree := (.fork part404 part407)
theorem part408_ok : walk 102144 17 part408 = true :=
  join (m := 102144) (d := 17) part404_ok part407_ok

def part409 : Tree := (.fork part401 part408)
theorem part409_ok : walk 36608 16 part409 = true :=
  join (m := 36608) (d := 16) part401_ok part408_ok

def part410 : Tree := (.fork part396 part409)
theorem part410_ok : walk 3840 15 part410 = true :=
  join (m := 3840) (d := 15) part396_ok part409_ok

def part415 : Tree := (.fork part413 part414)
theorem part415_ok : walk 118528 18 part415 = true :=
  join (m := 118528) (d := 18) part413_ok part414_ok

def part417 : Tree := (.fork part415 part416)
theorem part417_ok : walk 118528 17 part417 = true :=
  join (m := 118528) (d := 17) part415_ok part416_ok

def part418 : Tree := (.fork part412 part417)
theorem part418_ok : walk 52992 16 part418 = true :=
  join (m := 52992) (d := 16) part412_ok part417_ok

def part419 : Tree := (.fork part411 part418)
theorem part419_ok : walk 20224 15 part419 = true :=
  join (m := 20224) (d := 15) part411_ok part418_ok

def part420 : Tree := (.fork part410 part419)
theorem part420_ok : walk 3840 14 part420 = true :=
  join (m := 3840) (d := 14) part410_ok part419_ok

def part424 : Tree := (.fork part422 part423)
theorem part424_ok : walk 77568 18 part424 = true :=
  join (m := 77568) (d := 18) part422_ok part423_ok

def part426 : Tree := (.fork part424 part425)
theorem part426_ok : walk 77568 17 part426 = true :=
  join (m := 77568) (d := 17) part424_ok part425_ok

def part427 : Tree := (.fork part421 part426)
theorem part427_ok : walk 12032 16 part427 = true :=
  join (m := 12032) (d := 16) part421_ok part426_ok

def part432 : Tree := (.fork part430 part431)
theorem part432_ok : walk 241408 18 part432 = true :=
  join (m := 241408) (d := 18) part430_ok part431_ok

def part433 : Tree := (.fork part429 part432)
theorem part433_ok : walk 110336 17 part433 = true :=
  join (m := 110336) (d := 17) part429_ok part432_ok

def part434 : Tree := (.fork part428 part433)
theorem part434_ok : walk 44800 16 part434 = true :=
  join (m := 44800) (d := 16) part428_ok part433_ok

def part435 : Tree := (.fork part427 part434)
theorem part435_ok : walk 12032 15 part435 = true :=
  join (m := 12032) (d := 15) part427_ok part434_ok

def part437 : Tree := (.fork part435 part436)
theorem part437_ok : walk 12032 14 part437 = true :=
  join (m := 12032) (d := 14) part435_ok part436_ok

def part438 : Tree := (.fork part420 part437)
theorem part438_ok : walk 3840 13 part438 = true :=
  join (m := 3840) (d := 13) part420_ok part437_ok

def part441 : Tree := (.fork part439 part440)
theorem part441_ok : walk 7936 18 part441 = true :=
  join (m := 7936) (d := 18) part439_ok part440_ok

def part443 : Tree := (.fork part441 part442)
theorem part443_ok : walk 7936 17 part443 = true :=
  join (m := 7936) (d := 17) part441_ok part442_ok

def part446 : Tree := (.fork part444 part445)
theorem part446_ok : walk 73472 18 part446 = true :=
  join (m := 73472) (d := 18) part444_ok part445_ok

def part448 : Tree := (.fork part446 part447)
theorem part448_ok : walk 73472 17 part448 = true :=
  join (m := 73472) (d := 17) part446_ok part447_ok

def part449 : Tree := (.fork part443 part448)
theorem part449_ok : walk 7936 16 part449 = true :=
  join (m := 7936) (d := 16) part443_ok part448_ok

def part453 : Tree := (.fork part451 part452)
theorem part453_ok : walk 171776 18 part453 = true :=
  join (m := 171776) (d := 18) part451_ok part452_ok

def part454 : Tree := (.fork part450 part453)
theorem part454_ok : walk 40704 17 part454 = true :=
  join (m := 40704) (d := 17) part450_ok part453_ok

def part457 : Tree := (.fork part455 part456)
theorem part457_ok : walk 106240 18 part457 = true :=
  join (m := 106240) (d := 18) part455_ok part456_ok

def part460 : Tree := (.fork part458 part459)
theorem part460_ok : walk 237312 18 part460 = true :=
  join (m := 237312) (d := 18) part458_ok part459_ok

def part461 : Tree := (.fork part457 part460)
theorem part461_ok : walk 106240 17 part461 = true :=
  join (m := 106240) (d := 17) part457_ok part460_ok

def part462 : Tree := (.fork part454 part461)
theorem part462_ok : walk 40704 16 part462 = true :=
  join (m := 40704) (d := 16) part454_ok part461_ok

def part463 : Tree := (.fork part449 part462)
theorem part463_ok : walk 7936 15 part463 = true :=
  join (m := 7936) (d := 15) part449_ok part462_ok

def part468 : Tree := (.fork part466 part467)
theorem part468_ok : walk 122624 18 part468 = true :=
  join (m := 122624) (d := 18) part466_ok part467_ok

def part470 : Tree := (.fork part468 part469)
theorem part470_ok : walk 122624 17 part470 = true :=
  join (m := 122624) (d := 17) part468_ok part469_ok

def part471 : Tree := (.fork part465 part470)
theorem part471_ok : walk 57088 16 part471 = true :=
  join (m := 57088) (d := 16) part465_ok part470_ok

def part472 : Tree := (.fork part464 part471)
theorem part472_ok : walk 24320 15 part472 = true :=
  join (m := 24320) (d := 15) part464_ok part471_ok

def part473 : Tree := (.fork part463 part472)
theorem part473_ok : walk 7936 14 part473 = true :=
  join (m := 7936) (d := 14) part463_ok part472_ok

def part477 : Tree := (.fork part475 part476)
theorem part477_ok : walk 81664 18 part477 = true :=
  join (m := 81664) (d := 18) part475_ok part476_ok

def part479 : Tree := (.fork part477 part478)
theorem part479_ok : walk 81664 17 part479 = true :=
  join (m := 81664) (d := 17) part477_ok part478_ok

def part480 : Tree := (.fork part474 part479)
theorem part480_ok : walk 16128 16 part480 = true :=
  join (m := 16128) (d := 16) part474_ok part479_ok

def part485 : Tree := (.fork part483 part484)
theorem part485_ok : walk 245504 18 part485 = true :=
  join (m := 245504) (d := 18) part483_ok part484_ok

def part486 : Tree := (.fork part482 part485)
theorem part486_ok : walk 114432 17 part486 = true :=
  join (m := 114432) (d := 17) part482_ok part485_ok

def part487 : Tree := (.fork part481 part486)
theorem part487_ok : walk 48896 16 part487 = true :=
  join (m := 48896) (d := 16) part481_ok part486_ok

def part488 : Tree := (.fork part480 part487)
theorem part488_ok : walk 16128 15 part488 = true :=
  join (m := 16128) (d := 15) part480_ok part487_ok

def part490 : Tree := (.fork part488 part489)
theorem part490_ok : walk 16128 14 part490 = true :=
  join (m := 16128) (d := 14) part488_ok part489_ok

def part491 : Tree := (.fork part473 part490)
theorem part491_ok : walk 7936 13 part491 = true :=
  join (m := 7936) (d := 13) part473_ok part490_ok

def part492 : Tree := (.fork part438 part491)
theorem part492_ok : walk 3840 12 part492 = true :=
  join (m := 3840) (d := 12) part438_ok part491_ok

def part493 : Tree := (.fork part389 part492)
theorem part493_ok : walk 1792 11 part493 = true :=
  join (m := 1792) (d := 11) part389_ok part492_ok

def part494 : Tree := (.fork part388 part493)
theorem part494_ok : walk 768 10 part494 = true :=
  join (m := 768) (d := 10) part388_ok part493_ok

def part495 : Tree := (.fork part199 part494)
theorem part495_ok : walk 256 9 part495 = true :=
  join (m := 256) (d := 9) part199_ok part494_ok

def part496 : Tree := (.fork part198 part495)
theorem part496_ok : walk 0 8 part496 = true :=
  join (m := 0) (d := 8) part198_ok part495_ok

def part505 : Tree := (.fork part503 part504)
theorem part505_ok : walk 119680 18 part505 = true :=
  join (m := 119680) (d := 18) part503_ok part504_ok

def part507 : Tree := (.fork part505 part506)
theorem part507_ok : walk 119680 17 part507 = true :=
  join (m := 119680) (d := 17) part505_ok part506_ok

def part508 : Tree := (.fork part502 part507)
theorem part508_ok : walk 54144 16 part508 = true :=
  join (m := 54144) (d := 16) part502_ok part507_ok

def part509 : Tree := (.fork part501 part508)
theorem part509_ok : walk 21376 15 part509 = true :=
  join (m := 21376) (d := 15) part501_ok part508_ok

def part510 : Tree := (.fork part500 part509)
theorem part510_ok : walk 4992 14 part510 = true :=
  join (m := 4992) (d := 14) part500_ok part509_ok

def part514 : Tree := (.fork part512 part513)
theorem part514_ok : walk 78720 18 part514 = true :=
  join (m := 78720) (d := 18) part512_ok part513_ok

def part516 : Tree := (.fork part514 part515)
theorem part516_ok : walk 78720 17 part516 = true :=
  join (m := 78720) (d := 17) part514_ok part515_ok

def part517 : Tree := (.fork part511 part516)
theorem part517_ok : walk 13184 16 part517 = true :=
  join (m := 13184) (d := 16) part511_ok part516_ok

def part522 : Tree := (.fork part520 part521)
theorem part522_ok : walk 242560 18 part522 = true :=
  join (m := 242560) (d := 18) part520_ok part521_ok

def part523 : Tree := (.fork part519 part522)
theorem part523_ok : walk 111488 17 part523 = true :=
  join (m := 111488) (d := 17) part519_ok part522_ok

def part524 : Tree := (.fork part518 part523)
theorem part524_ok : walk 45952 16 part524 = true :=
  join (m := 45952) (d := 16) part518_ok part523_ok

def part525 : Tree := (.fork part517 part524)
theorem part525_ok : walk 13184 15 part525 = true :=
  join (m := 13184) (d := 15) part517_ok part524_ok

def part527 : Tree := (.fork part525 part526)
theorem part527_ok : walk 13184 14 part527 = true :=
  join (m := 13184) (d := 14) part525_ok part526_ok

def part528 : Tree := (.fork part510 part527)
theorem part528_ok : walk 4992 13 part528 = true :=
  join (m := 4992) (d := 13) part510_ok part527_ok

def part529 : Tree := (.fork part499 part528)
theorem part529_ok : walk 896 12 part529 = true :=
  join (m := 896) (d := 12) part499_ok part528_ok

def part534 : Tree := (.fork part532 part533)
theorem part534_ok : walk 39808 17 part534 = true :=
  join (m := 39808) (d := 17) part532_ok part533_ok

def part536 : Tree := (.fork part534 part535)
theorem part536_ok : walk 39808 16 part536 = true :=
  join (m := 39808) (d := 16) part534_ok part535_ok

def part537 : Tree := (.fork part531 part536)
theorem part537_ok : walk 7040 15 part537 = true :=
  join (m := 7040) (d := 15) part531_ok part536_ok

def part541 : Tree := (.fork part539 part540)
theorem part541_ok : walk 154496 18 part541 = true :=
  join (m := 154496) (d := 18) part539_ok part540_ok

def part542 : Tree := (.fork part538 part541)
theorem part542_ok : walk 23424 17 part542 = true :=
  join (m := 23424) (d := 17) part538_ok part541_ok

def part545 : Tree := (.fork part543 part544)
theorem part545_ok : walk 88960 18 part545 = true :=
  join (m := 88960) (d := 18) part543_ok part544_ok

def part548 : Tree := (.fork part546 part547)
theorem part548_ok : walk 220032 18 part548 = true :=
  join (m := 220032) (d := 18) part546_ok part547_ok

def part549 : Tree := (.fork part545 part548)
theorem part549_ok : walk 88960 17 part549 = true :=
  join (m := 88960) (d := 17) part545_ok part548_ok

def part550 : Tree := (.fork part542 part549)
theorem part550_ok : walk 23424 16 part550 = true :=
  join (m := 23424) (d := 16) part542_ok part549_ok

def part555 : Tree := (.fork part553 part554)
theorem part555_ok : walk 252800 18 part555 = true :=
  join (m := 252800) (d := 18) part553_ok part554_ok

def part556 : Tree := (.fork part552 part555)
theorem part556_ok : walk 121728 17 part556 = true :=
  join (m := 121728) (d := 17) part552_ok part555_ok

def part557 : Tree := (.fork part551 part556)
theorem part557_ok : walk 56192 16 part557 = true :=
  join (m := 56192) (d := 16) part551_ok part556_ok

def part558 : Tree := (.fork part550 part557)
theorem part558_ok : walk 23424 15 part558 = true :=
  join (m := 23424) (d := 15) part550_ok part557_ok

def part559 : Tree := (.fork part537 part558)
theorem part559_ok : walk 7040 14 part559 = true :=
  join (m := 7040) (d := 14) part537_ok part558_ok

def part565 : Tree := (.fork part563 part564)
theorem part565_ok : walk 228224 18 part565 = true :=
  join (m := 228224) (d := 18) part563_ok part564_ok

def part566 : Tree := (.fork part562 part565)
theorem part566_ok : walk 97152 17 part566 = true :=
  join (m := 97152) (d := 17) part562_ok part565_ok

def part567 : Tree := (.fork part561 part566)
theorem part567_ok : walk 31616 16 part567 = true :=
  join (m := 31616) (d := 16) part561_ok part566_ok

def part569 : Tree := (.fork part567 part568)
theorem part569_ok : walk 31616 15 part569 = true :=
  join (m := 31616) (d := 15) part567_ok part568_ok

def part570 : Tree := (.fork part560 part569)
theorem part570_ok : walk 15232 14 part570 = true :=
  join (m := 15232) (d := 14) part560_ok part569_ok

def part571 : Tree := (.fork part559 part570)
theorem part571_ok : walk 7040 13 part571 = true :=
  join (m := 7040) (d := 13) part559_ok part570_ok

def part572 : Tree := (.fork part530 part571)
theorem part572_ok : walk 2944 12 part572 = true :=
  join (m := 2944) (d := 12) part530_ok part571_ok

def part573 : Tree := (.fork part529 part572)
theorem part573_ok : walk 896 11 part573 = true :=
  join (m := 896) (d := 11) part529_ok part572_ok

def part578 : Tree := (.fork part576 part577)
theorem part578_ok : walk 8064 18 part578 = true :=
  join (m := 8064) (d := 18) part576_ok part577_ok

def part580 : Tree := (.fork part578 part579)
theorem part580_ok : walk 8064 17 part580 = true :=
  join (m := 8064) (d := 17) part578_ok part579_ok

def part582 : Tree := (.fork part580 part581)
theorem part582_ok : walk 8064 16 part582 = true :=
  join (m := 8064) (d := 16) part580_ok part581_ok

def part586 : Tree := (.fork part584 part585)
theorem part586_ok : walk 171904 18 part586 = true :=
  join (m := 171904) (d := 18) part584_ok part585_ok

def part587 : Tree := (.fork part583 part586)
theorem part587_ok : walk 40832 17 part587 = true :=
  join (m := 40832) (d := 17) part583_ok part586_ok

def part591 : Tree := (.fork part589 part590)
theorem part591_ok : walk 237440 18 part591 = true :=
  join (m := 237440) (d := 18) part589_ok part590_ok

def part592 : Tree := (.fork part588 part591)
theorem part592_ok : walk 106368 17 part592 = true :=
  join (m := 106368) (d := 17) part588_ok part591_ok

def part593 : Tree := (.fork part587 part592)
theorem part593_ok : walk 40832 16 part593 = true :=
  join (m := 40832) (d := 16) part587_ok part592_ok

def part594 : Tree := (.fork part582 part593)
theorem part594_ok : walk 8064 15 part594 = true :=
  join (m := 8064) (d := 15) part582_ok part593_ok

def part599 : Tree := (.fork part597 part598)
theorem part599_ok : walk 122752 17 part599 = true :=
  join (m := 122752) (d := 17) part597_ok part598_ok

def part600 : Tree := (.fork part596 part599)
theorem part600_ok : walk 57216 16 part600 = true :=
  join (m := 57216) (d := 16) part596_ok part599_ok

def part601 : Tree := (.fork part595 part600)
theorem part601_ok : walk 24448 15 part601 = true :=
  join (m := 24448) (d := 15) part595_ok part600_ok

def part602 : Tree := (.fork part594 part601)
theorem part602_ok : walk 8064 14 part602 = true :=
  join (m := 8064) (d := 14) part594_ok part601_ok

def part604 : Tree := (.fork part602 part603)
theorem part604_ok : walk 8064 13 part604 = true :=
  join (m := 8064) (d := 13) part602_ok part603_ok

def part605 : Tree := (.fork part575 part604)
theorem part605_ok : walk 3968 12 part605 = true :=
  join (m := 3968) (d := 12) part575_ok part604_ok

def part606 : Tree := (.fork part574 part605)
theorem part606_ok : walk 1920 11 part606 = true :=
  join (m := 1920) (d := 11) part574_ok part605_ok

def part607 : Tree := (.fork part573 part606)
theorem part607_ok : walk 896 10 part607 = true :=
  join (m := 896) (d := 10) part573_ok part606_ok

def part608 : Tree := (.fork part498 part607)
theorem part608_ok : walk 384 9 part608 = true :=
  join (m := 384) (d := 9) part498_ok part607_ok

def part609 : Tree := (.fork part497 part608)
theorem part609_ok : walk 128 8 part609 = true :=
  join (m := 128) (d := 8) part497_ok part608_ok

def part610 : Tree := (.fork part496 part609)
theorem part610_ok : walk 0 7 part610 = true :=
  join (m := 0) (d := 7) part496_ok part609_ok

def part619 : Tree := (.fork part617 part618)
theorem part619_ok : walk 119616 17 part619 = true :=
  join (m := 119616) (d := 17) part617_ok part618_ok

def part620 : Tree := (.fork part616 part619)
theorem part620_ok : walk 54080 16 part620 = true :=
  join (m := 54080) (d := 16) part616_ok part619_ok

def part621 : Tree := (.fork part615 part620)
theorem part621_ok : walk 21312 15 part621 = true :=
  join (m := 21312) (d := 15) part615_ok part620_ok

def part622 : Tree := (.fork part614 part621)
theorem part622_ok : walk 4928 14 part622 = true :=
  join (m := 4928) (d := 14) part614_ok part621_ok

def part625 : Tree := (.fork part623 part624)
theorem part625_ok : walk 13120 17 part625 = true :=
  join (m := 13120) (d := 17) part623_ok part624_ok

def part628 : Tree := (.fork part626 part627)
theorem part628_ok : walk 78656 18 part628 = true :=
  join (m := 78656) (d := 18) part626_ok part627_ok

def part630 : Tree := (.fork part628 part629)
theorem part630_ok : walk 78656 17 part630 = true :=
  join (m := 78656) (d := 17) part628_ok part629_ok

def part631 : Tree := (.fork part625 part630)
theorem part631_ok : walk 13120 16 part631 = true :=
  join (m := 13120) (d := 16) part625_ok part630_ok

def part635 : Tree := (.fork part633 part634)
theorem part635_ok : walk 176960 18 part635 = true :=
  join (m := 176960) (d := 18) part633_ok part634_ok

def part636 : Tree := (.fork part632 part635)
theorem part636_ok : walk 45888 17 part636 = true :=
  join (m := 45888) (d := 17) part632_ok part635_ok

def part639 : Tree := (.fork part637 part638)
theorem part639_ok : walk 111424 18 part639 = true :=
  join (m := 111424) (d := 18) part637_ok part638_ok

def part642 : Tree := (.fork part640 part641)
theorem part642_ok : walk 242496 18 part642 = true :=
  join (m := 242496) (d := 18) part640_ok part641_ok

def part643 : Tree := (.fork part639 part642)
theorem part643_ok : walk 111424 17 part643 = true :=
  join (m := 111424) (d := 17) part639_ok part642_ok

def part644 : Tree := (.fork part636 part643)
theorem part644_ok : walk 45888 16 part644 = true :=
  join (m := 45888) (d := 16) part636_ok part643_ok

def part645 : Tree := (.fork part631 part644)
theorem part645_ok : walk 13120 15 part645 = true :=
  join (m := 13120) (d := 15) part631_ok part644_ok

def part650 : Tree := (.fork part648 part649)
theorem part650_ok : walk 127808 18 part650 = true :=
  join (m := 127808) (d := 18) part648_ok part649_ok

def part652 : Tree := (.fork part650 part651)
theorem part652_ok : walk 127808 17 part652 = true :=
  join (m := 127808) (d := 17) part650_ok part651_ok

def part653 : Tree := (.fork part647 part652)
theorem part653_ok : walk 62272 16 part653 = true :=
  join (m := 62272) (d := 16) part647_ok part652_ok

def part654 : Tree := (.fork part646 part653)
theorem part654_ok : walk 29504 15 part654 = true :=
  join (m := 29504) (d := 15) part646_ok part653_ok

def part655 : Tree := (.fork part645 part654)
theorem part655_ok : walk 13120 14 part655 = true :=
  join (m := 13120) (d := 14) part645_ok part654_ok

def part656 : Tree := (.fork part622 part655)
theorem part656_ok : walk 4928 13 part656 = true :=
  join (m := 4928) (d := 13) part622_ok part655_ok

def part657 : Tree := (.fork part613 part656)
theorem part657_ok : walk 832 12 part657 = true :=
  join (m := 832) (d := 12) part613_ok part656_ok

def part662 : Tree := (.fork part660 part661)
theorem part662_ok : walk 43840 17 part662 = true :=
  join (m := 43840) (d := 17) part660_ok part661_ok

def part664 : Tree := (.fork part662 part663)
theorem part664_ok : walk 43840 16 part664 = true :=
  join (m := 43840) (d := 16) part662_ok part663_ok

def part665 : Tree := (.fork part659 part664)
theorem part665_ok : walk 11072 15 part665 = true :=
  join (m := 11072) (d := 15) part659_ok part664_ok

def part668 : Tree := (.fork part666 part667)
theorem part668_ok : walk 27456 18 part668 = true :=
  join (m := 27456) (d := 18) part666_ok part667_ok

def part671 : Tree := (.fork part669 part670)
theorem part671_ok : walk 158528 18 part671 = true :=
  join (m := 158528) (d := 18) part669_ok part670_ok

def part672 : Tree := (.fork part668 part671)
theorem part672_ok : walk 27456 17 part672 = true :=
  join (m := 27456) (d := 17) part668_ok part671_ok

def part675 : Tree := (.fork part673 part674)
theorem part675_ok : walk 92992 18 part675 = true :=
  join (m := 92992) (d := 18) part673_ok part674_ok

def part678 : Tree := (.fork part676 part677)
theorem part678_ok : walk 224064 18 part678 = true :=
  join (m := 224064) (d := 18) part676_ok part677_ok

def part679 : Tree := (.fork part675 part678)
theorem part679_ok : walk 92992 17 part679 = true :=
  join (m := 92992) (d := 17) part675_ok part678_ok

def part680 : Tree := (.fork part672 part679)
theorem part680_ok : walk 27456 16 part680 = true :=
  join (m := 27456) (d := 16) part672_ok part679_ok

def part683 : Tree := (.fork part681 part682)
theorem part683_ok : walk 60224 18 part683 = true :=
  join (m := 60224) (d := 18) part681_ok part682_ok

def part686 : Tree := (.fork part684 part685)
theorem part686_ok : walk 191296 18 part686 = true :=
  join (m := 191296) (d := 18) part684_ok part685_ok

def part687 : Tree := (.fork part683 part686)
theorem part687_ok : walk 60224 17 part687 = true :=
  join (m := 60224) (d := 17) part683_ok part686_ok

def part690 : Tree := (.fork part688 part689)
theorem part690_ok : walk 125760 18 part690 = true :=
  join (m := 125760) (d := 18) part688_ok part689_ok

def part693 : Tree := (.fork part691 part692)
theorem part693_ok : walk 256832 18 part693 = true :=
  join (m := 256832) (d := 18) part691_ok part692_ok

def part694 : Tree := (.fork part690 part693)
theorem part694_ok : walk 125760 17 part694 = true :=
  join (m := 125760) (d := 17) part690_ok part693_ok

def part695 : Tree := (.fork part687 part694)
theorem part695_ok : walk 60224 16 part695 = true :=
  join (m := 60224) (d := 16) part687_ok part694_ok

def part696 : Tree := (.fork part680 part695)
theorem part696_ok : walk 27456 15 part696 = true :=
  join (m := 27456) (d := 15) part680_ok part695_ok

def part697 : Tree := (.fork part665 part696)
theorem part697_ok : walk 11072 14 part697 = true :=
  join (m := 11072) (d := 14) part665_ok part696_ok

def part698 : Tree := (.fork part658 part697)
theorem part698_ok : walk 2880 13 part698 = true :=
  join (m := 2880) (d := 13) part658_ok part697_ok

def part703 : Tree := (.fork part701 part702)
theorem part703_ok : walk 31552 17 part703 = true :=
  join (m := 31552) (d := 17) part701_ok part702_ok

def part706 : Tree := (.fork part704 part705)
theorem part706_ok : walk 97088 17 part706 = true :=
  join (m := 97088) (d := 17) part704_ok part705_ok

def part707 : Tree := (.fork part703 part706)
theorem part707_ok : walk 31552 16 part707 = true :=
  join (m := 31552) (d := 16) part703_ok part706_ok

def part710 : Tree := (.fork part708 part709)
theorem part710_ok : walk 64320 17 part710 = true :=
  join (m := 64320) (d := 17) part708_ok part709_ok

def part713 : Tree := (.fork part711 part712)
theorem part713_ok : walk 129856 17 part713 = true :=
  join (m := 129856) (d := 17) part711_ok part712_ok

def part714 : Tree := (.fork part710 part713)
theorem part714_ok : walk 64320 16 part714 = true :=
  join (m := 64320) (d := 16) part710_ok part713_ok

def part715 : Tree := (.fork part707 part714)
theorem part715_ok : walk 31552 15 part715 = true :=
  join (m := 31552) (d := 15) part707_ok part714_ok

def part716 : Tree := (.fork part700 part715)
theorem part716_ok : walk 15168 14 part716 = true :=
  join (m := 15168) (d := 14) part700_ok part715_ok

def part717 : Tree := (.fork part699 part716)
theorem part717_ok : walk 6976 13 part717 = true :=
  join (m := 6976) (d := 13) part699_ok part716_ok

def part718 : Tree := (.fork part698 part717)
theorem part718_ok : walk 2880 12 part718 = true :=
  join (m := 2880) (d := 12) part698_ok part717_ok

def part719 : Tree := (.fork part657 part718)
theorem part719_ok : walk 832 11 part719 = true :=
  join (m := 832) (d := 11) part657_ok part718_ok

def part725 : Tree := (.fork part723 part724)
theorem part725_ok : walk 44864 17 part725 = true :=
  join (m := 44864) (d := 17) part723_ok part724_ok

def part728 : Tree := (.fork part726 part727)
theorem part728_ok : walk 110400 17 part728 = true :=
  join (m := 110400) (d := 17) part726_ok part727_ok

def part729 : Tree := (.fork part725 part728)
theorem part729_ok : walk 44864 16 part729 = true :=
  join (m := 44864) (d := 16) part725_ok part728_ok

def part730 : Tree := (.fork part722 part729)
theorem part730_ok : walk 12096 15 part730 = true :=
  join (m := 12096) (d := 15) part722_ok part729_ok

def part734 : Tree := (.fork part732 part733)
theorem part734_ok : walk 61248 18 part734 = true :=
  join (m := 61248) (d := 18) part732_ok part733_ok

def part736 : Tree := (.fork part734 part735)
theorem part736_ok : walk 61248 17 part736 = true :=
  join (m := 61248) (d := 17) part734_ok part735_ok

def part739 : Tree := (.fork part737 part738)
theorem part739_ok : walk 126784 18 part739 = true :=
  join (m := 126784) (d := 18) part737_ok part738_ok

def part741 : Tree := (.fork part739 part740)
theorem part741_ok : walk 126784 17 part741 = true :=
  join (m := 126784) (d := 17) part739_ok part740_ok

def part742 : Tree := (.fork part736 part741)
theorem part742_ok : walk 61248 16 part742 = true :=
  join (m := 61248) (d := 16) part736_ok part741_ok

def part743 : Tree := (.fork part731 part742)
theorem part743_ok : walk 28480 15 part743 = true :=
  join (m := 28480) (d := 15) part731_ok part742_ok

def part744 : Tree := (.fork part730 part743)
theorem part744_ok : walk 12096 14 part744 = true :=
  join (m := 12096) (d := 14) part730_ok part743_ok

def part745 : Tree := (.fork part721 part744)
theorem part745_ok : walk 3904 13 part745 = true :=
  join (m := 3904) (d := 13) part721_ok part744_ok

def part751 : Tree := (.fork part749 part750)
theorem part751_ok : walk 65344 17 part751 = true :=
  join (m := 65344) (d := 17) part749_ok part750_ok

def part754 : Tree := (.fork part752 part753)
theorem part754_ok : walk 130880 17 part754 = true :=
  join (m := 130880) (d := 17) part752_ok part753_ok

def part755 : Tree := (.fork part751 part754)
theorem part755_ok : walk 65344 16 part755 = true :=
  join (m := 65344) (d := 16) part751_ok part754_ok

def part756 : Tree := (.fork part748 part755)
theorem part756_ok : walk 32576 15 part756 = true :=
  join (m := 32576) (d := 15) part748_ok part755_ok

def part757 : Tree := (.fork part747 part756)
theorem part757_ok : walk 16192 14 part757 = true :=
  join (m := 16192) (d := 14) part747_ok part756_ok

def part758 : Tree := (.fork part746 part757)
theorem part758_ok : walk 8000 13 part758 = true :=
  join (m := 8000) (d := 13) part746_ok part757_ok

def part759 : Tree := (.fork part745 part758)
theorem part759_ok : walk 3904 12 part759 = true :=
  join (m := 3904) (d := 12) part745_ok part758_ok

def part760 : Tree := (.fork part720 part759)
theorem part760_ok : walk 1856 11 part760 = true :=
  join (m := 1856) (d := 11) part720_ok part759_ok

def part761 : Tree := (.fork part719 part760)
theorem part761_ok : walk 832 10 part761 = true :=
  join (m := 832) (d := 10) part719_ok part760_ok

def part762 : Tree := (.fork part612 part761)
theorem part762_ok : walk 320 9 part762 = true :=
  join (m := 320) (d := 9) part612_ok part761_ok

def part763 : Tree := (.fork part611 part762)
theorem part763_ok : walk 64 8 part763 = true :=
  join (m := 64) (d := 8) part611_ok part762_ok

def part769 : Tree := (.fork part767 part768)
theorem part769_ok : walk 45248 16 part769 = true :=
  join (m := 45248) (d := 16) part767_ok part768_ok

def part770 : Tree := (.fork part766 part769)
theorem part770_ok : walk 12480 15 part770 = true :=
  join (m := 12480) (d := 15) part766_ok part769_ok

def part775 : Tree := (.fork part773 part774)
theorem part775_ok : walk 127168 18 part775 = true :=
  join (m := 127168) (d := 18) part773_ok part774_ok

def part777 : Tree := (.fork part775 part776)
theorem part777_ok : walk 127168 17 part777 = true :=
  join (m := 127168) (d := 17) part775_ok part776_ok

def part778 : Tree := (.fork part772 part777)
theorem part778_ok : walk 61632 16 part778 = true :=
  join (m := 61632) (d := 16) part772_ok part777_ok

def part779 : Tree := (.fork part771 part778)
theorem part779_ok : walk 28864 15 part779 = true :=
  join (m := 28864) (d := 15) part771_ok part778_ok

def part780 : Tree := (.fork part770 part779)
theorem part780_ok : walk 12480 14 part780 = true :=
  join (m := 12480) (d := 14) part770_ok part779_ok

def part781 : Tree := (.fork part765 part780)
theorem part781_ok : walk 4288 13 part781 = true :=
  join (m := 4288) (d := 13) part765_ok part780_ok

def part782 : Tree := (.fork part764 part781)
theorem part782_ok : walk 192 12 part782 = true :=
  join (m := 192) (d := 12) part764_ok part781_ok

def part786 : Tree := (.fork part784 part785)
theorem part786_ok : walk 18624 17 part786 = true :=
  join (m := 18624) (d := 17) part784_ok part785_ok

def part788 : Tree := (.fork part786 part787)
theorem part788_ok : walk 18624 16 part788 = true :=
  join (m := 18624) (d := 16) part786_ok part787_ok

def part792 : Tree := (.fork part790 part791)
theorem part792_ok : walk 182464 18 part792 = true :=
  join (m := 182464) (d := 18) part790_ok part791_ok

def part793 : Tree := (.fork part789 part792)
theorem part793_ok : walk 51392 17 part793 = true :=
  join (m := 51392) (d := 17) part789_ok part792_ok

def part795 : Tree := (.fork part793 part794)
theorem part795_ok : walk 51392 16 part795 = true :=
  join (m := 51392) (d := 16) part793_ok part794_ok

def part796 : Tree := (.fork part788 part795)
theorem part796_ok : walk 18624 15 part796 = true :=
  join (m := 18624) (d := 15) part788_ok part795_ok

def part797 : Tree := (.fork part783 part796)
theorem part797_ok : walk 2240 14 part797 = true :=
  join (m := 2240) (d := 14) part783_ok part796_ok

def part801 : Tree := (.fork part799 part800)
theorem part801_ok : walk 26816 18 part801 = true :=
  join (m := 26816) (d := 18) part799_ok part800_ok

def part803 : Tree := (.fork part801 part802)
theorem part803_ok : walk 26816 17 part803 = true :=
  join (m := 26816) (d := 17) part801_ok part802_ok

def part805 : Tree := (.fork part803 part804)
theorem part805_ok : walk 26816 16 part805 = true :=
  join (m := 26816) (d := 16) part803_ok part804_ok

def part809 : Tree := (.fork part807 part808)
theorem part809_ok : walk 190656 18 part809 = true :=
  join (m := 190656) (d := 18) part807_ok part808_ok

def part810 : Tree := (.fork part806 part809)
theorem part810_ok : walk 59584 17 part810 = true :=
  join (m := 59584) (d := 17) part806_ok part809_ok

def part813 : Tree := (.fork part811 part812)
theorem part813_ok : walk 125120 18 part813 = true :=
  join (m := 125120) (d := 18) part811_ok part812_ok

def part816 : Tree := (.fork part814 part815)
theorem part816_ok : walk 256192 18 part816 = true :=
  join (m := 256192) (d := 18) part814_ok part815_ok

def part817 : Tree := (.fork part813 part816)
theorem part817_ok : walk 125120 17 part817 = true :=
  join (m := 125120) (d := 17) part813_ok part816_ok

def part818 : Tree := (.fork part810 part817)
theorem part818_ok : walk 59584 16 part818 = true :=
  join (m := 59584) (d := 16) part810_ok part817_ok

def part819 : Tree := (.fork part805 part818)
theorem part819_ok : walk 26816 15 part819 = true :=
  join (m := 26816) (d := 15) part805_ok part818_ok

def part820 : Tree := (.fork part798 part819)
theorem part820_ok : walk 10432 14 part820 = true :=
  join (m := 10432) (d := 14) part798_ok part819_ok

def part821 : Tree := (.fork part797 part820)
theorem part821_ok : walk 2240 13 part821 = true :=
  join (m := 2240) (d := 13) part797_ok part820_ok

def part826 : Tree := (.fork part824 part825)
theorem part826_ok : walk 30912 17 part826 = true :=
  join (m := 30912) (d := 17) part824_ok part825_ok

def part828 : Tree := (.fork part826 part827)
theorem part828_ok : walk 30912 16 part828 = true :=
  join (m := 30912) (d := 16) part826_ok part827_ok

def part832 : Tree := (.fork part830 part831)
theorem part832_ok : walk 194752 18 part832 = true :=
  join (m := 194752) (d := 18) part830_ok part831_ok

def part833 : Tree := (.fork part829 part832)
theorem part833_ok : walk 63680 17 part833 = true :=
  join (m := 63680) (d := 17) part829_ok part832_ok

def part835 : Tree := (.fork part833 part834)
theorem part835_ok : walk 63680 16 part835 = true :=
  join (m := 63680) (d := 16) part833_ok part834_ok

def part836 : Tree := (.fork part828 part835)
theorem part836_ok : walk 30912 15 part836 = true :=
  join (m := 30912) (d := 15) part828_ok part835_ok

def part837 : Tree := (.fork part823 part836)
theorem part837_ok : walk 14528 14 part837 = true :=
  join (m := 14528) (d := 14) part823_ok part836_ok

def part838 : Tree := (.fork part822 part837)
theorem part838_ok : walk 6336 13 part838 = true :=
  join (m := 6336) (d := 13) part822_ok part837_ok

def part839 : Tree := (.fork part821 part838)
theorem part839_ok : walk 2240 12 part839 = true :=
  join (m := 2240) (d := 12) part821_ok part838_ok

def part840 : Tree := (.fork part782 part839)
theorem part840_ok : walk 192 11 part840 = true :=
  join (m := 192) (d := 11) part782_ok part839_ok

def part846 : Tree := (.fork part844 part845)
theorem part846_ok : walk 52416 17 part846 = true :=
  join (m := 52416) (d := 17) part844_ok part845_ok

def part848 : Tree := (.fork part846 part847)
theorem part848_ok : walk 52416 16 part848 = true :=
  join (m := 52416) (d := 16) part846_ok part847_ok

def part849 : Tree := (.fork part843 part848)
theorem part849_ok : walk 19648 15 part849 = true :=
  join (m := 19648) (d := 15) part843_ok part848_ok

def part850 : Tree := (.fork part842 part849)
theorem part850_ok : walk 3264 14 part850 = true :=
  join (m := 3264) (d := 14) part842_ok part849_ok

def part855 : Tree := (.fork part853 part854)
theorem part855_ok : walk 60608 18 part855 = true :=
  join (m := 60608) (d := 18) part853_ok part854_ok

def part857 : Tree := (.fork part855 part856)
theorem part857_ok : walk 60608 17 part857 = true :=
  join (m := 60608) (d := 17) part855_ok part856_ok

def part859 : Tree := (.fork part857 part858)
theorem part859_ok : walk 60608 16 part859 = true :=
  join (m := 60608) (d := 16) part857_ok part858_ok

def part860 : Tree := (.fork part852 part859)
theorem part860_ok : walk 27840 15 part860 = true :=
  join (m := 27840) (d := 15) part852_ok part859_ok

def part861 : Tree := (.fork part851 part860)
theorem part861_ok : walk 11456 14 part861 = true :=
  join (m := 11456) (d := 14) part851_ok part860_ok

def part862 : Tree := (.fork part850 part861)
theorem part862_ok : walk 3264 13 part862 = true :=
  join (m := 3264) (d := 13) part850_ok part861_ok

def part868 : Tree := (.fork part866 part867)
theorem part868_ok : walk 64704 17 part868 = true :=
  join (m := 64704) (d := 17) part866_ok part867_ok

def part870 : Tree := (.fork part868 part869)
theorem part870_ok : walk 64704 16 part870 = true :=
  join (m := 64704) (d := 16) part868_ok part869_ok

def part871 : Tree := (.fork part865 part870)
theorem part871_ok : walk 31936 15 part871 = true :=
  join (m := 31936) (d := 15) part865_ok part870_ok

def part872 : Tree := (.fork part864 part871)
theorem part872_ok : walk 15552 14 part872 = true :=
  join (m := 15552) (d := 14) part864_ok part871_ok

def part873 : Tree := (.fork part863 part872)
theorem part873_ok : walk 7360 13 part873 = true :=
  join (m := 7360) (d := 13) part863_ok part872_ok

def part874 : Tree := (.fork part862 part873)
theorem part874_ok : walk 3264 12 part874 = true :=
  join (m := 3264) (d := 12) part862_ok part873_ok

def part875 : Tree := (.fork part841 part874)
theorem part875_ok : walk 1216 11 part875 = true :=
  join (m := 1216) (d := 11) part841_ok part874_ok

def part876 : Tree := (.fork part840 part875)
theorem part876_ok : walk 192 10 part876 = true :=
  join (m := 192) (d := 10) part840_ok part875_ok

def part882 : Tree := (.fork part880 part881)
theorem part882_ok : walk 45760 16 part882 = true :=
  join (m := 45760) (d := 16) part880_ok part881_ok

def part883 : Tree := (.fork part879 part882)
theorem part883_ok : walk 12992 15 part883 = true :=
  join (m := 12992) (d := 15) part879_ok part882_ok

def part887 : Tree := (.fork part885 part886)
theorem part887_ok : walk 94912 18 part887 = true :=
  join (m := 94912) (d := 18) part885_ok part886_ok

def part889 : Tree := (.fork part887 part888)
theorem part889_ok : walk 94912 17 part889 = true :=
  join (m := 94912) (d := 17) part887_ok part888_ok

def part890 : Tree := (.fork part884 part889)
theorem part890_ok : walk 29376 16 part890 = true :=
  join (m := 29376) (d := 16) part884_ok part889_ok

def part894 : Tree := (.fork part892 part893)
theorem part894_ok : walk 127680 18 part894 = true :=
  join (m := 127680) (d := 18) part892_ok part893_ok

def part897 : Tree := (.fork part895 part896)
theorem part897_ok : walk 258752 18 part897 = true :=
  join (m := 258752) (d := 18) part895_ok part896_ok

def part898 : Tree := (.fork part894 part897)
theorem part898_ok : walk 127680 17 part898 = true :=
  join (m := 127680) (d := 17) part894_ok part897_ok

def part899 : Tree := (.fork part891 part898)
theorem part899_ok : walk 62144 16 part899 = true :=
  join (m := 62144) (d := 16) part891_ok part898_ok

def part900 : Tree := (.fork part890 part899)
theorem part900_ok : walk 29376 15 part900 = true :=
  join (m := 29376) (d := 15) part890_ok part899_ok

def part901 : Tree := (.fork part883 part900)
theorem part901_ok : walk 12992 14 part901 = true :=
  join (m := 12992) (d := 14) part883_ok part900_ok

def part902 : Tree := (.fork part878 part901)
theorem part902_ok : walk 4800 13 part902 = true :=
  join (m := 4800) (d := 13) part878_ok part901_ok

def part903 : Tree := (.fork part877 part902)
theorem part903_ok : walk 704 12 part903 = true :=
  join (m := 704) (d := 12) part877_ok part902_ok

def part908 : Tree := (.fork part906 part907)
theorem part908_ok : walk 51904 17 part908 = true :=
  join (m := 51904) (d := 17) part906_ok part907_ok

def part910 : Tree := (.fork part908 part909)
theorem part910_ok : walk 51904 16 part910 = true :=
  join (m := 51904) (d := 16) part908_ok part909_ok

def part911 : Tree := (.fork part905 part910)
theorem part911_ok : walk 19136 15 part911 = true :=
  join (m := 19136) (d := 15) part905_ok part910_ok

def part912 : Tree := (.fork part904 part911)
theorem part912_ok : walk 2752 14 part912 = true :=
  join (m := 2752) (d := 14) part904_ok part911_ok

def part917 : Tree := (.fork part915 part916)
theorem part917_ok : walk 158400 18 part917 = true :=
  join (m := 158400) (d := 18) part915_ok part916_ok

def part918 : Tree := (.fork part914 part917)
theorem part918_ok : walk 27328 17 part918 = true :=
  join (m := 27328) (d := 17) part914_ok part917_ok

def part921 : Tree := (.fork part919 part920)
theorem part921_ok : walk 92864 18 part921 = true :=
  join (m := 92864) (d := 18) part919_ok part920_ok

def part924 : Tree := (.fork part922 part923)
theorem part924_ok : walk 223936 18 part924 = true :=
  join (m := 223936) (d := 18) part922_ok part923_ok

def part925 : Tree := (.fork part921 part924)
theorem part925_ok : walk 92864 17 part925 = true :=
  join (m := 92864) (d := 17) part921_ok part924_ok

def part926 : Tree := (.fork part918 part925)
theorem part926_ok : walk 27328 16 part926 = true :=
  join (m := 27328) (d := 16) part918_ok part925_ok

def part930 : Tree := (.fork part928 part929)
theorem part930_ok : walk 191168 18 part930 = true :=
  join (m := 191168) (d := 18) part928_ok part929_ok

def part931 : Tree := (.fork part927 part930)
theorem part931_ok : walk 60096 17 part931 = true :=
  join (m := 60096) (d := 17) part927_ok part930_ok

def part934 : Tree := (.fork part932 part933)
theorem part934_ok : walk 125632 18 part934 = true :=
  join (m := 125632) (d := 18) part932_ok part933_ok

def part937 : Tree := (.fork part935 part936)
theorem part937_ok : walk 256704 18 part937 = true :=
  join (m := 256704) (d := 18) part935_ok part936_ok

def part938 : Tree := (.fork part934 part937)
theorem part938_ok : walk 125632 17 part938 = true :=
  join (m := 125632) (d := 17) part934_ok part937_ok

def part939 : Tree := (.fork part931 part938)
theorem part939_ok : walk 60096 16 part939 = true :=
  join (m := 60096) (d := 16) part931_ok part938_ok

def part940 : Tree := (.fork part926 part939)
theorem part940_ok : walk 27328 15 part940 = true :=
  join (m := 27328) (d := 15) part926_ok part939_ok

def part941 : Tree := (.fork part913 part940)
theorem part941_ok : walk 10944 14 part941 = true :=
  join (m := 10944) (d := 14) part913_ok part940_ok

def part942 : Tree := (.fork part912 part941)
theorem part942_ok : walk 2752 13 part942 = true :=
  join (m := 2752) (d := 13) part912_ok part941_ok

def part948 : Tree := (.fork part946 part947)
theorem part948_ok : walk 162496 18 part948 = true :=
  join (m := 162496) (d := 18) part946_ok part947_ok

def part949 : Tree := (.fork part945 part948)
theorem part949_ok : walk 31424 17 part949 = true :=
  join (m := 31424) (d := 17) part945_ok part948_ok

def part951 : Tree := (.fork part949 part950)
theorem part951_ok : walk 31424 16 part951 = true :=
  join (m := 31424) (d := 16) part949_ok part950_ok

def part955 : Tree := (.fork part953 part954)
theorem part955_ok : walk 195264 18 part955 = true :=
  join (m := 195264) (d := 18) part953_ok part954_ok

def part956 : Tree := (.fork part952 part955)
theorem part956_ok : walk 64192 17 part956 = true :=
  join (m := 64192) (d := 17) part952_ok part955_ok

def part958 : Tree := (.fork part956 part957)
theorem part958_ok : walk 64192 16 part958 = true :=
  join (m := 64192) (d := 16) part956_ok part957_ok

def part959 : Tree := (.fork part951 part958)
theorem part959_ok : walk 31424 15 part959 = true :=
  join (m := 31424) (d := 15) part951_ok part958_ok

def part960 : Tree := (.fork part944 part959)
theorem part960_ok : walk 15040 14 part960 = true :=
  join (m := 15040) (d := 14) part944_ok part959_ok

def part961 : Tree := (.fork part943 part960)
theorem part961_ok : walk 6848 13 part961 = true :=
  join (m := 6848) (d := 13) part943_ok part960_ok

def part962 : Tree := (.fork part942 part961)
theorem part962_ok : walk 2752 12 part962 = true :=
  join (m := 2752) (d := 12) part942_ok part961_ok

def part963 : Tree := (.fork part903 part962)
theorem part963_ok : walk 704 11 part963 = true :=
  join (m := 704) (d := 11) part903_ok part962_ok

def part968 : Tree := (.fork part966 part967)
theorem part968_ok : walk 42688 17 part968 = true :=
  join (m := 42688) (d := 17) part966_ok part967_ok

def part971 : Tree := (.fork part969 part970)
theorem part971_ok : walk 108224 17 part971 = true :=
  join (m := 108224) (d := 17) part969_ok part970_ok

def part972 : Tree := (.fork part968 part971)
theorem part972_ok : walk 42688 16 part972 = true :=
  join (m := 42688) (d := 16) part968_ok part971_ok

def part973 : Tree := (.fork part965 part972)
theorem part973_ok : walk 9920 15 part973 = true :=
  join (m := 9920) (d := 15) part965_ok part972_ok

def part977 : Tree := (.fork part975 part976)
theorem part977_ok : walk 59072 17 part977 = true :=
  join (m := 59072) (d := 17) part975_ok part976_ok

def part980 : Tree := (.fork part978 part979)
theorem part980_ok : walk 124608 18 part980 = true :=
  join (m := 124608) (d := 18) part978_ok part979_ok

def part983 : Tree := (.fork part981 part982)
theorem part983_ok : walk 255680 18 part983 = true :=
  join (m := 255680) (d := 18) part981_ok part982_ok

def part984 : Tree := (.fork part980 part983)
theorem part984_ok : walk 124608 17 part984 = true :=
  join (m := 124608) (d := 17) part980_ok part983_ok

def part985 : Tree := (.fork part977 part984)
theorem part985_ok : walk 59072 16 part985 = true :=
  join (m := 59072) (d := 16) part977_ok part984_ok

def part986 : Tree := (.fork part974 part985)
theorem part986_ok : walk 26304 15 part986 = true :=
  join (m := 26304) (d := 15) part974_ok part985_ok

def part987 : Tree := (.fork part973 part986)
theorem part987_ok : walk 9920 14 part987 = true :=
  join (m := 9920) (d := 14) part973_ok part986_ok

def part988 : Tree := (.fork part964 part987)
theorem part988_ok : walk 1728 13 part988 = true :=
  join (m := 1728) (d := 13) part964_ok part987_ok

def part994 : Tree := (.fork part992 part993)
theorem part994_ok : walk 186048 18 part994 = true :=
  join (m := 186048) (d := 18) part992_ok part993_ok

def part995 : Tree := (.fork part991 part994)
theorem part995_ok : walk 54976 17 part995 = true :=
  join (m := 54976) (d := 17) part991_ok part994_ok

def part998 : Tree := (.fork part996 part997)
theorem part998_ok : walk 120512 18 part998 = true :=
  join (m := 120512) (d := 18) part996_ok part997_ok

def part1001 : Tree := (.fork part999 part1000)
theorem part1001_ok : walk 251584 18 part1001 = true :=
  join (m := 251584) (d := 18) part999_ok part1000_ok

def part1002 : Tree := (.fork part998 part1001)
theorem part1002_ok : walk 120512 17 part1002 = true :=
  join (m := 120512) (d := 17) part998_ok part1001_ok

def part1003 : Tree := (.fork part995 part1002)
theorem part1003_ok : walk 54976 16 part1003 = true :=
  join (m := 54976) (d := 16) part995_ok part1002_ok

def part1004 : Tree := (.fork part990 part1003)
theorem part1004_ok : walk 22208 15 part1004 = true :=
  join (m := 22208) (d := 15) part990_ok part1003_ok

def part1005 : Tree := (.fork part989 part1004)
theorem part1005_ok : walk 5824 14 part1005 = true :=
  join (m := 5824) (d := 14) part989_ok part1004_ok

def part1008 : Tree := (.fork part1006 part1007)
theorem part1008_ok : walk 14016 17 part1008 = true :=
  join (m := 14016) (d := 17) part1006_ok part1007_ok

def part1010 : Tree := (.fork part1008 part1009)
theorem part1010_ok : walk 14016 16 part1010 = true :=
  join (m := 14016) (d := 16) part1008_ok part1009_ok

def part1014 : Tree := (.fork part1012 part1013)
theorem part1014_ok : walk 177856 18 part1014 = true :=
  join (m := 177856) (d := 18) part1012_ok part1013_ok

def part1015 : Tree := (.fork part1011 part1014)
theorem part1015_ok : walk 46784 17 part1015 = true :=
  join (m := 46784) (d := 17) part1011_ok part1014_ok

def part1017 : Tree := (.fork part1015 part1016)
theorem part1017_ok : walk 46784 16 part1017 = true :=
  join (m := 46784) (d := 16) part1015_ok part1016_ok

def part1018 : Tree := (.fork part1010 part1017)
theorem part1018_ok : walk 14016 15 part1018 = true :=
  join (m := 14016) (d := 15) part1010_ok part1017_ok

def part1022 : Tree := (.fork part1020 part1021)
theorem part1022_ok : walk 161472 18 part1022 = true :=
  join (m := 161472) (d := 18) part1020_ok part1021_ok

def part1023 : Tree := (.fork part1019 part1022)
theorem part1023_ok : walk 30400 17 part1023 = true :=
  join (m := 30400) (d := 17) part1019_ok part1022_ok

def part1026 : Tree := (.fork part1024 part1025)
theorem part1026_ok : walk 95936 18 part1026 = true :=
  join (m := 95936) (d := 18) part1024_ok part1025_ok

def part1029 : Tree := (.fork part1027 part1028)
theorem part1029_ok : walk 227008 18 part1029 = true :=
  join (m := 227008) (d := 18) part1027_ok part1028_ok

def part1030 : Tree := (.fork part1026 part1029)
theorem part1030_ok : walk 95936 17 part1030 = true :=
  join (m := 95936) (d := 17) part1026_ok part1029_ok

def part1031 : Tree := (.fork part1023 part1030)
theorem part1031_ok : walk 30400 16 part1031 = true :=
  join (m := 30400) (d := 16) part1023_ok part1030_ok

def part1035 : Tree := (.fork part1033 part1034)
theorem part1035_ok : walk 194240 18 part1035 = true :=
  join (m := 194240) (d := 18) part1033_ok part1034_ok

def part1036 : Tree := (.fork part1032 part1035)
theorem part1036_ok : walk 63168 17 part1036 = true :=
  join (m := 63168) (d := 17) part1032_ok part1035_ok

def part1039 : Tree := (.fork part1037 part1038)
theorem part1039_ok : walk 128704 18 part1039 = true :=
  join (m := 128704) (d := 18) part1037_ok part1038_ok

def part1042 : Tree := (.fork part1040 part1041)
theorem part1042_ok : walk 259776 18 part1042 = true :=
  join (m := 259776) (d := 18) part1040_ok part1041_ok

def part1043 : Tree := (.fork part1039 part1042)
theorem part1043_ok : walk 128704 17 part1043 = true :=
  join (m := 128704) (d := 17) part1039_ok part1042_ok

def part1044 : Tree := (.fork part1036 part1043)
theorem part1044_ok : walk 63168 16 part1044 = true :=
  join (m := 63168) (d := 16) part1036_ok part1043_ok

def part1045 : Tree := (.fork part1031 part1044)
theorem part1045_ok : walk 30400 15 part1045 = true :=
  join (m := 30400) (d := 15) part1031_ok part1044_ok

def part1046 : Tree := (.fork part1018 part1045)
theorem part1046_ok : walk 14016 14 part1046 = true :=
  join (m := 14016) (d := 14) part1018_ok part1045_ok

def part1047 : Tree := (.fork part1005 part1046)
theorem part1047_ok : walk 5824 13 part1047 = true :=
  join (m := 5824) (d := 13) part1005_ok part1046_ok

def part1048 : Tree := (.fork part988 part1047)
theorem part1048_ok : walk 1728 12 part1048 = true :=
  join (m := 1728) (d := 12) part988_ok part1047_ok

def part1052 : Tree := (.fork part1050 part1051)
theorem part1052_ok : walk 20160 17 part1052 = true :=
  join (m := 20160) (d := 17) part1050_ok part1051_ok

def part1054 : Tree := (.fork part1052 part1053)
theorem part1054_ok : walk 20160 16 part1054 = true :=
  join (m := 20160) (d := 16) part1052_ok part1053_ok

def part1058 : Tree := (.fork part1056 part1057)
theorem part1058_ok : walk 184000 18 part1058 = true :=
  join (m := 184000) (d := 18) part1056_ok part1057_ok

def part1059 : Tree := (.fork part1055 part1058)
theorem part1059_ok : walk 52928 17 part1059 = true :=
  join (m := 52928) (d := 17) part1055_ok part1058_ok

def part1061 : Tree := (.fork part1059 part1060)
theorem part1061_ok : walk 52928 16 part1061 = true :=
  join (m := 52928) (d := 16) part1059_ok part1060_ok

def part1062 : Tree := (.fork part1054 part1061)
theorem part1062_ok : walk 20160 15 part1062 = true :=
  join (m := 20160) (d := 15) part1054_ok part1061_ok

def part1063 : Tree := (.fork part1049 part1062)
theorem part1063_ok : walk 3776 14 part1063 = true :=
  join (m := 3776) (d := 14) part1049_ok part1062_ok

def part1067 : Tree := (.fork part1065 part1066)
theorem part1067_ok : walk 28352 18 part1067 = true :=
  join (m := 28352) (d := 18) part1065_ok part1066_ok

def part1070 : Tree := (.fork part1068 part1069)
theorem part1070_ok : walk 159424 18 part1070 = true :=
  join (m := 159424) (d := 18) part1068_ok part1069_ok

def part1071 : Tree := (.fork part1067 part1070)
theorem part1071_ok : walk 28352 17 part1071 = true :=
  join (m := 28352) (d := 17) part1067_ok part1070_ok

def part1074 : Tree := (.fork part1072 part1073)
theorem part1074_ok : walk 93888 18 part1074 = true :=
  join (m := 93888) (d := 18) part1072_ok part1073_ok

def part1077 : Tree := (.fork part1075 part1076)
theorem part1077_ok : walk 224960 18 part1077 = true :=
  join (m := 224960) (d := 18) part1075_ok part1076_ok

def part1078 : Tree := (.fork part1074 part1077)
theorem part1078_ok : walk 93888 17 part1078 = true :=
  join (m := 93888) (d := 17) part1074_ok part1077_ok

def part1079 : Tree := (.fork part1071 part1078)
theorem part1079_ok : walk 28352 16 part1079 = true :=
  join (m := 28352) (d := 16) part1071_ok part1078_ok

def part1082 : Tree := (.fork part1080 part1081)
theorem part1082_ok : walk 61120 18 part1082 = true :=
  join (m := 61120) (d := 18) part1080_ok part1081_ok

def part1085 : Tree := (.fork part1083 part1084)
theorem part1085_ok : walk 192192 18 part1085 = true :=
  join (m := 192192) (d := 18) part1083_ok part1084_ok

def part1086 : Tree := (.fork part1082 part1085)
theorem part1086_ok : walk 61120 17 part1086 = true :=
  join (m := 61120) (d := 17) part1082_ok part1085_ok

def part1089 : Tree := (.fork part1087 part1088)
theorem part1089_ok : walk 126656 18 part1089 = true :=
  join (m := 126656) (d := 18) part1087_ok part1088_ok

def part1092 : Tree := (.fork part1090 part1091)
theorem part1092_ok : walk 257728 18 part1092 = true :=
  join (m := 257728) (d := 18) part1090_ok part1091_ok

def part1093 : Tree := (.fork part1089 part1092)
theorem part1093_ok : walk 126656 17 part1093 = true :=
  join (m := 126656) (d := 17) part1089_ok part1092_ok

def part1094 : Tree := (.fork part1086 part1093)
theorem part1094_ok : walk 61120 16 part1094 = true :=
  join (m := 61120) (d := 16) part1086_ok part1093_ok

def part1095 : Tree := (.fork part1079 part1094)
theorem part1095_ok : walk 28352 15 part1095 = true :=
  join (m := 28352) (d := 15) part1079_ok part1094_ok

def part1096 : Tree := (.fork part1064 part1095)
theorem part1096_ok : walk 11968 14 part1096 = true :=
  join (m := 11968) (d := 14) part1064_ok part1095_ok

def part1097 : Tree := (.fork part1063 part1096)
theorem part1097_ok : walk 3776 13 part1097 = true :=
  join (m := 3776) (d := 13) part1063_ok part1096_ok

def part1103 : Tree := (.fork part1101 part1102)
theorem part1103_ok : walk 163520 18 part1103 = true :=
  join (m := 163520) (d := 18) part1101_ok part1102_ok

def part1104 : Tree := (.fork part1100 part1103)
theorem part1104_ok : walk 32448 17 part1104 = true :=
  join (m := 32448) (d := 17) part1100_ok part1103_ok

def part1106 : Tree := (.fork part1104 part1105)
theorem part1106_ok : walk 32448 16 part1106 = true :=
  join (m := 32448) (d := 16) part1104_ok part1105_ok

def part1110 : Tree := (.fork part1108 part1109)
theorem part1110_ok : walk 196288 18 part1110 = true :=
  join (m := 196288) (d := 18) part1108_ok part1109_ok

def part1111 : Tree := (.fork part1107 part1110)
theorem part1111_ok : walk 65216 17 part1111 = true :=
  join (m := 65216) (d := 17) part1107_ok part1110_ok

def part1113 : Tree := (.fork part1111 part1112)
theorem part1113_ok : walk 65216 16 part1113 = true :=
  join (m := 65216) (d := 16) part1111_ok part1112_ok

def part1114 : Tree := (.fork part1106 part1113)
theorem part1114_ok : walk 32448 15 part1114 = true :=
  join (m := 32448) (d := 15) part1106_ok part1113_ok

def part1115 : Tree := (.fork part1099 part1114)
theorem part1115_ok : walk 16064 14 part1115 = true :=
  join (m := 16064) (d := 14) part1099_ok part1114_ok

def part1116 : Tree := (.fork part1098 part1115)
theorem part1116_ok : walk 7872 13 part1116 = true :=
  join (m := 7872) (d := 13) part1098_ok part1115_ok

def part1117 : Tree := (.fork part1097 part1116)
theorem part1117_ok : walk 3776 12 part1117 = true :=
  join (m := 3776) (d := 12) part1097_ok part1116_ok

def part1118 : Tree := (.fork part1048 part1117)
theorem part1118_ok : walk 1728 11 part1118 = true :=
  join (m := 1728) (d := 11) part1048_ok part1117_ok

def part1119 : Tree := (.fork part963 part1118)
theorem part1119_ok : walk 704 10 part1119 = true :=
  join (m := 704) (d := 10) part963_ok part1118_ok

def part1120 : Tree := (.fork part876 part1119)
theorem part1120_ok : walk 192 9 part1120 = true :=
  join (m := 192) (d := 9) part876_ok part1119_ok

def part1129 : Tree := (.fork part1127 part1128)
theorem part1129_ok : walk 127936 18 part1129 = true :=
  join (m := 127936) (d := 18) part1127_ok part1128_ok

def part1131 : Tree := (.fork part1129 part1130)
theorem part1131_ok : walk 127936 17 part1131 = true :=
  join (m := 127936) (d := 17) part1129_ok part1130_ok

def part1132 : Tree := (.fork part1126 part1131)
theorem part1132_ok : walk 62400 16 part1132 = true :=
  join (m := 62400) (d := 16) part1126_ok part1131_ok

def part1133 : Tree := (.fork part1125 part1132)
theorem part1133_ok : walk 29632 15 part1133 = true :=
  join (m := 29632) (d := 15) part1125_ok part1132_ok

def part1134 : Tree := (.fork part1124 part1133)
theorem part1134_ok : walk 13248 14 part1134 = true :=
  join (m := 13248) (d := 14) part1124_ok part1133_ok

def part1135 : Tree := (.fork part1123 part1134)
theorem part1135_ok : walk 5056 13 part1135 = true :=
  join (m := 5056) (d := 13) part1123_ok part1134_ok

def part1136 : Tree := (.fork part1122 part1135)
theorem part1136_ok : walk 960 12 part1136 = true :=
  join (m := 960) (d := 12) part1122_ok part1135_ok

def part1143 : Tree := (.fork part1141 part1142)
theorem part1143_ok : walk 191424 18 part1143 = true :=
  join (m := 191424) (d := 18) part1141_ok part1142_ok

def part1144 : Tree := (.fork part1140 part1143)
theorem part1144_ok : walk 60352 17 part1144 = true :=
  join (m := 60352) (d := 17) part1140_ok part1143_ok

def part1148 : Tree := (.fork part1146 part1147)
theorem part1148_ok : walk 256960 18 part1148 = true :=
  join (m := 256960) (d := 18) part1146_ok part1147_ok

def part1149 : Tree := (.fork part1145 part1148)
theorem part1149_ok : walk 125888 17 part1149 = true :=
  join (m := 125888) (d := 17) part1145_ok part1148_ok

def part1150 : Tree := (.fork part1144 part1149)
theorem part1150_ok : walk 60352 16 part1150 = true :=
  join (m := 60352) (d := 16) part1144_ok part1149_ok

def part1151 : Tree := (.fork part1139 part1150)
theorem part1151_ok : walk 27584 15 part1151 = true :=
  join (m := 27584) (d := 15) part1139_ok part1150_ok

def part1152 : Tree := (.fork part1138 part1151)
theorem part1152_ok : walk 11200 14 part1152 = true :=
  join (m := 11200) (d := 14) part1138_ok part1151_ok

def part1153 : Tree := (.fork part1137 part1152)
theorem part1153_ok : walk 3008 13 part1153 = true :=
  join (m := 3008) (d := 13) part1137_ok part1152_ok

def part1158 : Tree := (.fork part1156 part1157)
theorem part1158_ok : walk 56256 17 part1158 = true :=
  join (m := 56256) (d := 17) part1156_ok part1157_ok

def part1161 : Tree := (.fork part1159 part1160)
theorem part1161_ok : walk 121792 17 part1161 = true :=
  join (m := 121792) (d := 17) part1159_ok part1160_ok

def part1162 : Tree := (.fork part1158 part1161)
theorem part1162_ok : walk 56256 16 part1162 = true :=
  join (m := 56256) (d := 16) part1158_ok part1161_ok

def part1163 : Tree := (.fork part1155 part1162)
theorem part1163_ok : walk 23488 15 part1163 = true :=
  join (m := 23488) (d := 15) part1155_ok part1162_ok

def part1164 : Tree := (.fork part1154 part1163)
theorem part1164_ok : walk 7104 14 part1164 = true :=
  join (m := 7104) (d := 14) part1154_ok part1163_ok

def part1169 : Tree := (.fork part1167 part1168)
theorem part1169_ok : walk 179136 18 part1169 = true :=
  join (m := 179136) (d := 18) part1167_ok part1168_ok

def part1170 : Tree := (.fork part1166 part1169)
theorem part1170_ok : walk 48064 17 part1170 = true :=
  join (m := 48064) (d := 17) part1166_ok part1169_ok

def part1172 : Tree := (.fork part1170 part1171)
theorem part1172_ok : walk 48064 16 part1172 = true :=
  join (m := 48064) (d := 16) part1170_ok part1171_ok

def part1173 : Tree := (.fork part1165 part1172)
theorem part1173_ok : walk 15296 15 part1173 = true :=
  join (m := 15296) (d := 15) part1165_ok part1172_ok

def part1177 : Tree := (.fork part1175 part1176)
theorem part1177_ok : walk 162752 18 part1177 = true :=
  join (m := 162752) (d := 18) part1175_ok part1176_ok

def part1178 : Tree := (.fork part1174 part1177)
theorem part1178_ok : walk 31680 17 part1178 = true :=
  join (m := 31680) (d := 17) part1174_ok part1177_ok

def part1181 : Tree := (.fork part1179 part1180)
theorem part1181_ok : walk 97216 18 part1181 = true :=
  join (m := 97216) (d := 18) part1179_ok part1180_ok

def part1184 : Tree := (.fork part1182 part1183)
theorem part1184_ok : walk 228288 18 part1184 = true :=
  join (m := 228288) (d := 18) part1182_ok part1183_ok

def part1185 : Tree := (.fork part1181 part1184)
theorem part1185_ok : walk 97216 17 part1185 = true :=
  join (m := 97216) (d := 17) part1181_ok part1184_ok

def part1186 : Tree := (.fork part1178 part1185)
theorem part1186_ok : walk 31680 16 part1186 = true :=
  join (m := 31680) (d := 16) part1178_ok part1185_ok

def part1190 : Tree := (.fork part1188 part1189)
theorem part1190_ok : walk 195520 18 part1190 = true :=
  join (m := 195520) (d := 18) part1188_ok part1189_ok

def part1191 : Tree := (.fork part1187 part1190)
theorem part1191_ok : walk 64448 17 part1191 = true :=
  join (m := 64448) (d := 17) part1187_ok part1190_ok

def part1194 : Tree := (.fork part1192 part1193)
theorem part1194_ok : walk 129984 18 part1194 = true :=
  join (m := 129984) (d := 18) part1192_ok part1193_ok

def part1197 : Tree := (.fork part1195 part1196)
theorem part1197_ok : walk 261056 18 part1197 = true :=
  join (m := 261056) (d := 18) part1195_ok part1196_ok

def part1198 : Tree := (.fork part1194 part1197)
theorem part1198_ok : walk 129984 17 part1198 = true :=
  join (m := 129984) (d := 17) part1194_ok part1197_ok

def part1199 : Tree := (.fork part1191 part1198)
theorem part1199_ok : walk 64448 16 part1199 = true :=
  join (m := 64448) (d := 16) part1191_ok part1198_ok

def part1200 : Tree := (.fork part1186 part1199)
theorem part1200_ok : walk 31680 15 part1200 = true :=
  join (m := 31680) (d := 15) part1186_ok part1199_ok

def part1201 : Tree := (.fork part1173 part1200)
theorem part1201_ok : walk 15296 14 part1201 = true :=
  join (m := 15296) (d := 14) part1173_ok part1200_ok

def part1202 : Tree := (.fork part1164 part1201)
theorem part1202_ok : walk 7104 13 part1202 = true :=
  join (m := 7104) (d := 13) part1164_ok part1201_ok

def part1203 : Tree := (.fork part1153 part1202)
theorem part1203_ok : walk 3008 12 part1203 = true :=
  join (m := 3008) (d := 12) part1153_ok part1202_ok

def part1204 : Tree := (.fork part1136 part1203)
theorem part1204_ok : walk 960 11 part1204 = true :=
  join (m := 960) (d := 11) part1136_ok part1203_ok

def part1210 : Tree := (.fork part1208 part1209)
theorem part1210_ok : walk 53184 18 part1210 = true :=
  join (m := 53184) (d := 18) part1208_ok part1209_ok

def part1212 : Tree := (.fork part1210 part1211)
theorem part1212_ok : walk 53184 17 part1212 = true :=
  join (m := 53184) (d := 17) part1210_ok part1211_ok

def part1215 : Tree := (.fork part1213 part1214)
theorem part1215_ok : walk 118720 18 part1215 = true :=
  join (m := 118720) (d := 18) part1213_ok part1214_ok

def part1217 : Tree := (.fork part1215 part1216)
theorem part1217_ok : walk 118720 17 part1217 = true :=
  join (m := 118720) (d := 17) part1215_ok part1216_ok

def part1218 : Tree := (.fork part1212 part1217)
theorem part1218_ok : walk 53184 16 part1218 = true :=
  join (m := 53184) (d := 16) part1212_ok part1217_ok

def part1219 : Tree := (.fork part1207 part1218)
theorem part1219_ok : walk 20416 15 part1219 = true :=
  join (m := 20416) (d := 15) part1207_ok part1218_ok

def part1220 : Tree := (.fork part1206 part1219)
theorem part1220_ok : walk 4032 14 part1220 = true :=
  join (m := 4032) (d := 14) part1206_ok part1219_ok

def part1224 : Tree := (.fork part1222 part1223)
theorem part1224_ok : walk 44992 18 part1224 = true :=
  join (m := 44992) (d := 18) part1222_ok part1223_ok

def part1227 : Tree := (.fork part1225 part1226)
theorem part1227_ok : walk 176064 18 part1227 = true :=
  join (m := 176064) (d := 18) part1225_ok part1226_ok

def part1228 : Tree := (.fork part1224 part1227)
theorem part1228_ok : walk 44992 17 part1228 = true :=
  join (m := 44992) (d := 17) part1224_ok part1227_ok

def part1231 : Tree := (.fork part1229 part1230)
theorem part1231_ok : walk 110528 18 part1231 = true :=
  join (m := 110528) (d := 18) part1229_ok part1230_ok

def part1234 : Tree := (.fork part1232 part1233)
theorem part1234_ok : walk 241600 18 part1234 = true :=
  join (m := 241600) (d := 18) part1232_ok part1233_ok

def part1235 : Tree := (.fork part1231 part1234)
theorem part1235_ok : walk 110528 17 part1235 = true :=
  join (m := 110528) (d := 17) part1231_ok part1234_ok

def part1236 : Tree := (.fork part1228 part1235)
theorem part1236_ok : walk 44992 16 part1236 = true :=
  join (m := 44992) (d := 16) part1228_ok part1235_ok

def part1237 : Tree := (.fork part1221 part1236)
theorem part1237_ok : walk 12224 15 part1237 = true :=
  join (m := 12224) (d := 15) part1221_ok part1236_ok

def part1241 : Tree := (.fork part1239 part1240)
theorem part1241_ok : walk 61376 18 part1241 = true :=
  join (m := 61376) (d := 18) part1239_ok part1240_ok

def part1243 : Tree := (.fork part1241 part1242)
theorem part1243_ok : walk 61376 17 part1243 = true :=
  join (m := 61376) (d := 17) part1241_ok part1242_ok

def part1246 : Tree := (.fork part1244 part1245)
theorem part1246_ok : walk 126912 18 part1246 = true :=
  join (m := 126912) (d := 18) part1244_ok part1245_ok

def part1248 : Tree := (.fork part1246 part1247)
theorem part1248_ok : walk 126912 17 part1248 = true :=
  join (m := 126912) (d := 17) part1246_ok part1247_ok

def part1249 : Tree := (.fork part1243 part1248)
theorem part1249_ok : walk 61376 16 part1249 = true :=
  join (m := 61376) (d := 16) part1243_ok part1248_ok

def part1250 : Tree := (.fork part1238 part1249)
theorem part1250_ok : walk 28608 15 part1250 = true :=
  join (m := 28608) (d := 15) part1238_ok part1249_ok

def part1251 : Tree := (.fork part1237 part1250)
theorem part1251_ok : walk 12224 14 part1251 = true :=
  join (m := 12224) (d := 14) part1237_ok part1250_ok

def part1252 : Tree := (.fork part1220 part1251)
theorem part1252_ok : walk 4032 13 part1252 = true :=
  join (m := 4032) (d := 13) part1220_ok part1251_ok

def part1257 : Tree := (.fork part1255 part1256)
theorem part1257_ok : walk 57280 18 part1257 = true :=
  join (m := 57280) (d := 18) part1255_ok part1256_ok

def part1259 : Tree := (.fork part1257 part1258)
theorem part1259_ok : walk 57280 17 part1259 = true :=
  join (m := 57280) (d := 17) part1257_ok part1258_ok

def part1262 : Tree := (.fork part1260 part1261)
theorem part1262_ok : walk 122816 18 part1262 = true :=
  join (m := 122816) (d := 18) part1260_ok part1261_ok

def part1264 : Tree := (.fork part1262 part1263)
theorem part1264_ok : walk 122816 17 part1264 = true :=
  join (m := 122816) (d := 17) part1262_ok part1263_ok

def part1265 : Tree := (.fork part1259 part1264)
theorem part1265_ok : walk 57280 16 part1265 = true :=
  join (m := 57280) (d := 16) part1259_ok part1264_ok

def part1266 : Tree := (.fork part1254 part1265)
theorem part1266_ok : walk 24512 15 part1266 = true :=
  join (m := 24512) (d := 15) part1254_ok part1265_ok

def part1267 : Tree := (.fork part1253 part1266)
theorem part1267_ok : walk 8128 14 part1267 = true :=
  join (m := 8128) (d := 14) part1253_ok part1266_ok

def part1270 : Tree := (.fork part1268 part1269)
theorem part1270_ok : walk 16320 18 part1270 = true :=
  join (m := 16320) (d := 18) part1268_ok part1269_ok

def part1272 : Tree := (.fork part1270 part1271)
theorem part1272_ok : walk 16320 17 part1272 = true :=
  join (m := 16320) (d := 17) part1270_ok part1271_ok

def part1274 : Tree := (.fork part1272 part1273)
theorem part1274_ok : walk 16320 16 part1274 = true :=
  join (m := 16320) (d := 16) part1272_ok part1273_ok

def part1277 : Tree := (.fork part1275 part1276)
theorem part1277_ok : walk 49088 18 part1277 = true :=
  join (m := 49088) (d := 18) part1275_ok part1276_ok

def part1280 : Tree := (.fork part1278 part1279)
theorem part1280_ok : walk 180160 18 part1280 = true :=
  join (m := 180160) (d := 18) part1278_ok part1279_ok

def part1281 : Tree := (.fork part1277 part1280)
theorem part1281_ok : walk 49088 17 part1281 = true :=
  join (m := 49088) (d := 17) part1277_ok part1280_ok

def part1284 : Tree := (.fork part1282 part1283)
theorem part1284_ok : walk 114624 18 part1284 = true :=
  join (m := 114624) (d := 18) part1282_ok part1283_ok

def part1287 : Tree := (.fork part1285 part1286)
theorem part1287_ok : walk 245696 18 part1287 = true :=
  join (m := 245696) (d := 18) part1285_ok part1286_ok

def part1288 : Tree := (.fork part1284 part1287)
theorem part1288_ok : walk 114624 17 part1288 = true :=
  join (m := 114624) (d := 17) part1284_ok part1287_ok

def part1289 : Tree := (.fork part1281 part1288)
theorem part1289_ok : walk 49088 16 part1289 = true :=
  join (m := 49088) (d := 16) part1281_ok part1288_ok

def part1290 : Tree := (.fork part1274 part1289)
theorem part1290_ok : walk 16320 15 part1290 = true :=
  join (m := 16320) (d := 15) part1274_ok part1289_ok

def part1294 : Tree := (.fork part1292 part1293)
theorem part1294_ok : walk 65472 18 part1294 = true :=
  join (m := 65472) (d := 18) part1292_ok part1293_ok

def part1296 : Tree := (.fork part1294 part1295)
theorem part1296_ok : walk 65472 17 part1296 = true :=
  join (m := 65472) (d := 17) part1294_ok part1295_ok

def part1299 : Tree := (.fork part1297 part1298)
theorem part1299_ok : walk 131008 18 part1299 = true :=
  join (m := 131008) (d := 18) part1297_ok part1298_ok

def part1301 : Tree := (.fork part1299 part1300)
theorem part1301_ok : walk 131008 17 part1301 = true :=
  join (m := 131008) (d := 17) part1299_ok part1300_ok

def part1302 : Tree := (.fork part1296 part1301)
theorem part1302_ok : walk 65472 16 part1302 = true :=
  join (m := 65472) (d := 16) part1296_ok part1301_ok

def part1303 : Tree := (.fork part1291 part1302)
theorem part1303_ok : walk 32704 15 part1303 = true :=
  join (m := 32704) (d := 15) part1291_ok part1302_ok

def part1304 : Tree := (.fork part1290 part1303)
theorem part1304_ok : walk 16320 14 part1304 = true :=
  join (m := 16320) (d := 14) part1290_ok part1303_ok

def part1305 : Tree := (.fork part1267 part1304)
theorem part1305_ok : walk 8128 13 part1305 = true :=
  join (m := 8128) (d := 13) part1267_ok part1304_ok

def part1306 : Tree := (.fork part1252 part1305)
theorem part1306_ok : walk 4032 12 part1306 = true :=
  join (m := 4032) (d := 12) part1252_ok part1305_ok

def part1307 : Tree := (.fork part1205 part1306)
theorem part1307_ok : walk 1984 11 part1307 = true :=
  join (m := 1984) (d := 11) part1205_ok part1306_ok

def part1308 : Tree := (.fork part1204 part1307)
theorem part1308_ok : walk 960 10 part1308 = true :=
  join (m := 960) (d := 10) part1204_ok part1307_ok

def part1309 : Tree := (.fork part1121 part1308)
theorem part1309_ok : walk 448 9 part1309 = true :=
  join (m := 448) (d := 9) part1121_ok part1308_ok

def part1310 : Tree := (.fork part1120 part1309)
theorem part1310_ok : walk 192 8 part1310 = true :=
  join (m := 192) (d := 8) part1120_ok part1309_ok

def part1311 : Tree := (.fork part763 part1310)
theorem part1311_ok : walk 64 7 part1311 = true :=
  join (m := 64) (d := 7) part763_ok part1310_ok

def part1312 : Tree := (.fork part610 part1311)
theorem part1312_ok : walk 0 6 part1312 = true :=
  join (m := 0) (d := 6) part610_ok part1311_ok

def part1322 : Tree := (.fork part1320 part1321)
theorem part1322_ok : walk 31200 17 part1322 = true :=
  join (m := 31200) (d := 17) part1320_ok part1321_ok

def part1324 : Tree := (.fork part1322 part1323)
theorem part1324_ok : walk 31200 16 part1324 = true :=
  join (m := 31200) (d := 16) part1322_ok part1323_ok

def part1327 : Tree := (.fork part1325 part1326)
theorem part1327_ok : walk 63968 17 part1327 = true :=
  join (m := 63968) (d := 17) part1325_ok part1326_ok

def part1329 : Tree := (.fork part1327 part1328)
theorem part1329_ok : walk 63968 16 part1329 = true :=
  join (m := 63968) (d := 16) part1327_ok part1328_ok

def part1330 : Tree := (.fork part1324 part1329)
theorem part1330_ok : walk 31200 15 part1330 = true :=
  join (m := 31200) (d := 15) part1324_ok part1329_ok

def part1331 : Tree := (.fork part1319 part1330)
theorem part1331_ok : walk 14816 14 part1331 = true :=
  join (m := 14816) (d := 14) part1319_ok part1330_ok

def part1332 : Tree := (.fork part1318 part1331)
theorem part1332_ok : walk 6624 13 part1332 = true :=
  join (m := 6624) (d := 13) part1318_ok part1331_ok

def part1333 : Tree := (.fork part1317 part1332)
theorem part1333_ok : walk 2528 12 part1333 = true :=
  join (m := 2528) (d := 12) part1317_ok part1332_ok

def part1334 : Tree := (.fork part1316 part1333)
theorem part1334_ok : walk 480 11 part1334 = true :=
  join (m := 480) (d := 11) part1316_ok part1333_ok

def part1340 : Tree := (.fork part1338 part1339)
theorem part1340_ok : walk 46560 17 part1340 = true :=
  join (m := 46560) (d := 17) part1338_ok part1339_ok

def part1342 : Tree := (.fork part1340 part1341)
theorem part1342_ok : walk 46560 16 part1342 = true :=
  join (m := 46560) (d := 16) part1340_ok part1341_ok

def part1343 : Tree := (.fork part1337 part1342)
theorem part1343_ok : walk 13792 15 part1343 = true :=
  join (m := 13792) (d := 15) part1337_ok part1342_ok

def part1347 : Tree := (.fork part1345 part1346)
theorem part1347_ok : walk 62944 18 part1347 = true :=
  join (m := 62944) (d := 18) part1345_ok part1346_ok

def part1349 : Tree := (.fork part1347 part1348)
theorem part1349_ok : walk 62944 17 part1349 = true :=
  join (m := 62944) (d := 17) part1347_ok part1348_ok

def part1351 : Tree := (.fork part1349 part1350)
theorem part1351_ok : walk 62944 16 part1351 = true :=
  join (m := 62944) (d := 16) part1349_ok part1350_ok

def part1352 : Tree := (.fork part1344 part1351)
theorem part1352_ok : walk 30176 15 part1352 = true :=
  join (m := 30176) (d := 15) part1344_ok part1351_ok

def part1353 : Tree := (.fork part1343 part1352)
theorem part1353_ok : walk 13792 14 part1353 = true :=
  join (m := 13792) (d := 14) part1343_ok part1352_ok

def part1354 : Tree := (.fork part1336 part1353)
theorem part1354_ok : walk 5600 13 part1354 = true :=
  join (m := 5600) (d := 13) part1336_ok part1353_ok

def part1355 : Tree := (.fork part1335 part1354)
theorem part1355_ok : walk 1504 12 part1355 = true :=
  join (m := 1504) (d := 12) part1335_ok part1354_ok

def part1362 : Tree := (.fork part1360 part1361)
theorem part1362_ok : walk 64992 17 part1362 = true :=
  join (m := 64992) (d := 17) part1360_ok part1361_ok

def part1364 : Tree := (.fork part1362 part1363)
theorem part1364_ok : walk 64992 16 part1364 = true :=
  join (m := 64992) (d := 16) part1362_ok part1363_ok

def part1365 : Tree := (.fork part1359 part1364)
theorem part1365_ok : walk 32224 15 part1365 = true :=
  join (m := 32224) (d := 15) part1359_ok part1364_ok

def part1366 : Tree := (.fork part1358 part1365)
theorem part1366_ok : walk 15840 14 part1366 = true :=
  join (m := 15840) (d := 14) part1358_ok part1365_ok

def part1367 : Tree := (.fork part1357 part1366)
theorem part1367_ok : walk 7648 13 part1367 = true :=
  join (m := 7648) (d := 13) part1357_ok part1366_ok

def part1368 : Tree := (.fork part1356 part1367)
theorem part1368_ok : walk 3552 12 part1368 = true :=
  join (m := 3552) (d := 12) part1356_ok part1367_ok

def part1369 : Tree := (.fork part1355 part1368)
theorem part1369_ok : walk 1504 11 part1369 = true :=
  join (m := 1504) (d := 11) part1355_ok part1368_ok

def part1370 : Tree := (.fork part1334 part1369)
theorem part1370_ok : walk 480 10 part1370 = true :=
  join (m := 480) (d := 10) part1334_ok part1369_ok

def part1378 : Tree := (.fork part1376 part1377)
theorem part1378_ok : walk 64480 17 part1378 = true :=
  join (m := 64480) (d := 17) part1376_ok part1377_ok

def part1380 : Tree := (.fork part1378 part1379)
theorem part1380_ok : walk 64480 16 part1380 = true :=
  join (m := 64480) (d := 16) part1378_ok part1379_ok

def part1381 : Tree := (.fork part1375 part1380)
theorem part1381_ok : walk 31712 15 part1381 = true :=
  join (m := 31712) (d := 15) part1375_ok part1380_ok

def part1382 : Tree := (.fork part1374 part1381)
theorem part1382_ok : walk 15328 14 part1382 = true :=
  join (m := 15328) (d := 14) part1374_ok part1381_ok

def part1383 : Tree := (.fork part1373 part1382)
theorem part1383_ok : walk 7136 13 part1383 = true :=
  join (m := 7136) (d := 13) part1373_ok part1382_ok

def part1384 : Tree := (.fork part1372 part1383)
theorem part1384_ok : walk 3040 12 part1384 = true :=
  join (m := 3040) (d := 12) part1372_ok part1383_ok

def part1385 : Tree := (.fork part1371 part1384)
theorem part1385_ok : walk 992 11 part1385 = true :=
  join (m := 992) (d := 11) part1371_ok part1384_ok

def part1392 : Tree := (.fork part1390 part1391)
theorem part1392_ok : walk 63456 18 part1392 = true :=
  join (m := 63456) (d := 18) part1390_ok part1391_ok

def part1394 : Tree := (.fork part1392 part1393)
theorem part1394_ok : walk 63456 17 part1394 = true :=
  join (m := 63456) (d := 17) part1392_ok part1393_ok

def part1397 : Tree := (.fork part1395 part1396)
theorem part1397_ok : walk 128992 18 part1397 = true :=
  join (m := 128992) (d := 18) part1395_ok part1396_ok

def part1399 : Tree := (.fork part1397 part1398)
theorem part1399_ok : walk 128992 17 part1399 = true :=
  join (m := 128992) (d := 17) part1397_ok part1398_ok

def part1400 : Tree := (.fork part1394 part1399)
theorem part1400_ok : walk 63456 16 part1400 = true :=
  join (m := 63456) (d := 16) part1394_ok part1399_ok

def part1401 : Tree := (.fork part1389 part1400)
theorem part1401_ok : walk 30688 15 part1401 = true :=
  join (m := 30688) (d := 15) part1389_ok part1400_ok

def part1402 : Tree := (.fork part1388 part1401)
theorem part1402_ok : walk 14304 14 part1402 = true :=
  join (m := 14304) (d := 14) part1388_ok part1401_ok

def part1403 : Tree := (.fork part1387 part1402)
theorem part1403_ok : walk 6112 13 part1403 = true :=
  join (m := 6112) (d := 13) part1387_ok part1402_ok

def part1404 : Tree := (.fork part1386 part1403)
theorem part1404_ok : walk 2016 12 part1404 = true :=
  join (m := 2016) (d := 12) part1386_ok part1403_ok

def part1410 : Tree := (.fork part1408 part1409)
theorem part1410_ok : walk 32736 17 part1410 = true :=
  join (m := 32736) (d := 17) part1408_ok part1409_ok

def part1412 : Tree := (.fork part1410 part1411)
theorem part1412_ok : walk 32736 16 part1412 = true :=
  join (m := 32736) (d := 16) part1410_ok part1411_ok

def part1415 : Tree := (.fork part1413 part1414)
theorem part1415_ok : walk 65504 17 part1415 = true :=
  join (m := 65504) (d := 17) part1413_ok part1414_ok

def part1417 : Tree := (.fork part1415 part1416)
theorem part1417_ok : walk 65504 16 part1417 = true :=
  join (m := 65504) (d := 16) part1415_ok part1416_ok

def part1418 : Tree := (.fork part1412 part1417)
theorem part1418_ok : walk 32736 15 part1418 = true :=
  join (m := 32736) (d := 15) part1412_ok part1417_ok

def part1419 : Tree := (.fork part1407 part1418)
theorem part1419_ok : walk 16352 14 part1419 = true :=
  join (m := 16352) (d := 14) part1407_ok part1418_ok

def part1420 : Tree := (.fork part1406 part1419)
theorem part1420_ok : walk 8160 13 part1420 = true :=
  join (m := 8160) (d := 13) part1406_ok part1419_ok

def part1421 : Tree := (.fork part1405 part1420)
theorem part1421_ok : walk 4064 12 part1421 = true :=
  join (m := 4064) (d := 12) part1405_ok part1420_ok

def part1422 : Tree := (.fork part1404 part1421)
theorem part1422_ok : walk 2016 11 part1422 = true :=
  join (m := 2016) (d := 11) part1404_ok part1421_ok

def part1423 : Tree := (.fork part1385 part1422)
theorem part1423_ok : walk 992 10 part1423 = true :=
  join (m := 992) (d := 10) part1385_ok part1422_ok

def part1424 : Tree := (.fork part1370 part1423)
theorem part1424_ok : walk 480 9 part1424 = true :=
  join (m := 480) (d := 9) part1370_ok part1423_ok

def part1425 : Tree := (.fork part1315 part1424)
theorem part1425_ok : walk 224 8 part1425 = true :=
  join (m := 224) (d := 8) part1315_ok part1424_ok

def part1426 : Tree := (.fork part1314 part1425)
theorem part1426_ok : walk 96 7 part1426 = true :=
  join (m := 96) (d := 7) part1314_ok part1425_ok

def part1427 : Tree := (.fork part1313 part1426)
theorem part1427_ok : walk 32 6 part1427 = true :=
  join (m := 32) (d := 6) part1313_ok part1426_ok

def part1428 : Tree := (.fork part1312 part1427)
theorem part1428_ok : walk 0 5 part1428 = true :=
  join (m := 0) (d := 5) part1312_ok part1427_ok

def part1442 : Tree := (.fork part1440 part1441)
theorem part1442_ok : walk 65520 17 part1442 = true :=
  join (m := 65520) (d := 17) part1440_ok part1441_ok

def part1444 : Tree := (.fork part1442 part1443)
theorem part1444_ok : walk 65520 16 part1444 = true :=
  join (m := 65520) (d := 16) part1442_ok part1443_ok

def part1445 : Tree := (.fork part1439 part1444)
theorem part1445_ok : walk 32752 15 part1445 = true :=
  join (m := 32752) (d := 15) part1439_ok part1444_ok

def part1446 : Tree := (.fork part1438 part1445)
theorem part1446_ok : walk 16368 14 part1446 = true :=
  join (m := 16368) (d := 14) part1438_ok part1445_ok

def part1447 : Tree := (.fork part1437 part1446)
theorem part1447_ok : walk 8176 13 part1447 = true :=
  join (m := 8176) (d := 13) part1437_ok part1446_ok

def part1448 : Tree := (.fork part1436 part1447)
theorem part1448_ok : walk 4080 12 part1448 = true :=
  join (m := 4080) (d := 12) part1436_ok part1447_ok

def part1449 : Tree := (.fork part1435 part1448)
theorem part1449_ok : walk 2032 11 part1449 = true :=
  join (m := 2032) (d := 11) part1435_ok part1448_ok

def part1450 : Tree := (.fork part1434 part1449)
theorem part1450_ok : walk 1008 10 part1450 = true :=
  join (m := 1008) (d := 10) part1434_ok part1449_ok

def part1451 : Tree := (.fork part1433 part1450)
theorem part1451_ok : walk 496 9 part1451 = true :=
  join (m := 496) (d := 9) part1433_ok part1450_ok

def part1452 : Tree := (.fork part1432 part1451)
theorem part1452_ok : walk 240 8 part1452 = true :=
  join (m := 240) (d := 8) part1432_ok part1451_ok

def part1453 : Tree := (.fork part1431 part1452)
theorem part1453_ok : walk 112 7 part1453 = true :=
  join (m := 112) (d := 7) part1431_ok part1452_ok

def part1454 : Tree := (.fork part1430 part1453)
theorem part1454_ok : walk 48 6 part1454 = true :=
  join (m := 48) (d := 6) part1430_ok part1453_ok

def part1455 : Tree := (.fork part1429 part1454)
theorem part1455_ok : walk 16 5 part1455 = true :=
  join (m := 16) (d := 5) part1429_ok part1454_ok

def part1456 : Tree := (.fork part1428 part1455)
theorem part1456_ok : walk 0 4 part1456 = true :=
  join (m := 0) (d := 4) part1428_ok part1455_ok

def part1466 : Tree := (.fork part1464 part1465)
theorem part1466_ok : walk 119624 17 part1466 = true :=
  join (m := 119624) (d := 17) part1464_ok part1465_ok

def part1467 : Tree := (.fork part1463 part1466)
theorem part1467_ok : walk 54088 16 part1467 = true :=
  join (m := 54088) (d := 16) part1463_ok part1466_ok

def part1468 : Tree := (.fork part1462 part1467)
theorem part1468_ok : walk 21320 15 part1468 = true :=
  join (m := 21320) (d := 15) part1462_ok part1467_ok

def part1469 : Tree := (.fork part1461 part1468)
theorem part1469_ok : walk 4936 14 part1469 = true :=
  join (m := 4936) (d := 14) part1461_ok part1468_ok

def part1473 : Tree := (.fork part1471 part1472)
theorem part1473_ok : walk 78664 18 part1473 = true :=
  join (m := 78664) (d := 18) part1471_ok part1472_ok

def part1475 : Tree := (.fork part1473 part1474)
theorem part1475_ok : walk 78664 17 part1475 = true :=
  join (m := 78664) (d := 17) part1473_ok part1474_ok

def part1476 : Tree := (.fork part1470 part1475)
theorem part1476_ok : walk 13128 16 part1476 = true :=
  join (m := 13128) (d := 16) part1470_ok part1475_ok

def part1481 : Tree := (.fork part1479 part1480)
theorem part1481_ok : walk 242504 18 part1481 = true :=
  join (m := 242504) (d := 18) part1479_ok part1480_ok

def part1482 : Tree := (.fork part1478 part1481)
theorem part1482_ok : walk 111432 17 part1482 = true :=
  join (m := 111432) (d := 17) part1478_ok part1481_ok

def part1483 : Tree := (.fork part1477 part1482)
theorem part1483_ok : walk 45896 16 part1483 = true :=
  join (m := 45896) (d := 16) part1477_ok part1482_ok

def part1484 : Tree := (.fork part1476 part1483)
theorem part1484_ok : walk 13128 15 part1484 = true :=
  join (m := 13128) (d := 15) part1476_ok part1483_ok

def part1486 : Tree := (.fork part1484 part1485)
theorem part1486_ok : walk 13128 14 part1486 = true :=
  join (m := 13128) (d := 14) part1484_ok part1485_ok

def part1487 : Tree := (.fork part1469 part1486)
theorem part1487_ok : walk 4936 13 part1487 = true :=
  join (m := 4936) (d := 13) part1469_ok part1486_ok

def part1488 : Tree := (.fork part1460 part1487)
theorem part1488_ok : walk 840 12 part1488 = true :=
  join (m := 840) (d := 12) part1460_ok part1487_ok

def part1493 : Tree := (.fork part1491 part1492)
theorem part1493_ok : walk 76616 17 part1493 = true :=
  join (m := 76616) (d := 17) part1491_ok part1492_ok

def part1494 : Tree := (.fork part1490 part1493)
theorem part1494_ok : walk 11080 16 part1494 = true :=
  join (m := 11080) (d := 16) part1490_ok part1493_ok

def part1498 : Tree := (.fork part1496 part1497)
theorem part1498_ok : walk 109384 17 part1498 = true :=
  join (m := 109384) (d := 17) part1496_ok part1497_ok

def part1499 : Tree := (.fork part1495 part1498)
theorem part1499_ok : walk 43848 16 part1499 = true :=
  join (m := 43848) (d := 16) part1495_ok part1498_ok

def part1500 : Tree := (.fork part1494 part1499)
theorem part1500_ok : walk 11080 15 part1500 = true :=
  join (m := 11080) (d := 15) part1494_ok part1499_ok

def part1505 : Tree := (.fork part1503 part1504)
theorem part1505_ok : walk 224072 18 part1505 = true :=
  join (m := 224072) (d := 18) part1503_ok part1504_ok

def part1506 : Tree := (.fork part1502 part1505)
theorem part1506_ok : walk 93000 17 part1506 = true :=
  join (m := 93000) (d := 17) part1502_ok part1505_ok

def part1507 : Tree := (.fork part1501 part1506)
theorem part1507_ok : walk 27464 16 part1507 = true :=
  join (m := 27464) (d := 16) part1501_ok part1506_ok

def part1509 : Tree := (.fork part1507 part1508)
theorem part1509_ok : walk 27464 15 part1509 = true :=
  join (m := 27464) (d := 15) part1507_ok part1508_ok

def part1510 : Tree := (.fork part1500 part1509)
theorem part1510_ok : walk 11080 14 part1510 = true :=
  join (m := 11080) (d := 14) part1500_ok part1509_ok

def part1511 : Tree := (.fork part1489 part1510)
theorem part1511_ok : walk 2888 13 part1511 = true :=
  join (m := 2888) (d := 13) part1489_ok part1510_ok

def part1516 : Tree := (.fork part1514 part1515)
theorem part1516_ok : walk 31560 15 part1516 = true :=
  join (m := 31560) (d := 15) part1514_ok part1515_ok

def part1517 : Tree := (.fork part1513 part1516)
theorem part1517_ok : walk 15176 14 part1517 = true :=
  join (m := 15176) (d := 14) part1513_ok part1516_ok

def part1518 : Tree := (.fork part1512 part1517)
theorem part1518_ok : walk 6984 13 part1518 = true :=
  join (m := 6984) (d := 13) part1512_ok part1517_ok

def part1519 : Tree := (.fork part1511 part1518)
theorem part1519_ok : walk 2888 12 part1519 = true :=
  join (m := 2888) (d := 12) part1511_ok part1518_ok

def part1520 : Tree := (.fork part1488 part1519)
theorem part1520_ok : walk 840 11 part1520 = true :=
  join (m := 840) (d := 11) part1488_ok part1519_ok

def part1526 : Tree := (.fork part1524 part1525)
theorem part1526_ok : walk 77640 17 part1526 = true :=
  join (m := 77640) (d := 17) part1524_ok part1525_ok

def part1527 : Tree := (.fork part1523 part1526)
theorem part1527_ok : walk 12104 16 part1527 = true :=
  join (m := 12104) (d := 16) part1523_ok part1526_ok

def part1531 : Tree := (.fork part1529 part1530)
theorem part1531_ok : walk 110408 17 part1531 = true :=
  join (m := 110408) (d := 17) part1529_ok part1530_ok

def part1532 : Tree := (.fork part1528 part1531)
theorem part1532_ok : walk 44872 16 part1532 = true :=
  join (m := 44872) (d := 16) part1528_ok part1531_ok

def part1533 : Tree := (.fork part1527 part1532)
theorem part1533_ok : walk 12104 15 part1533 = true :=
  join (m := 12104) (d := 15) part1527_ok part1532_ok

def part1535 : Tree := (.fork part1533 part1534)
theorem part1535_ok : walk 12104 14 part1535 = true :=
  join (m := 12104) (d := 14) part1533_ok part1534_ok

def part1536 : Tree := (.fork part1522 part1535)
theorem part1536_ok : walk 3912 13 part1536 = true :=
  join (m := 3912) (d := 13) part1522_ok part1535_ok

def part1538 : Tree := (.fork part1536 part1537)
theorem part1538_ok : walk 3912 12 part1538 = true :=
  join (m := 3912) (d := 12) part1536_ok part1537_ok

def part1539 : Tree := (.fork part1521 part1538)
theorem part1539_ok : walk 1864 11 part1539 = true :=
  join (m := 1864) (d := 11) part1521_ok part1538_ok

def part1540 : Tree := (.fork part1520 part1539)
theorem part1540_ok : walk 840 10 part1540 = true :=
  join (m := 840) (d := 10) part1520_ok part1539_ok

def part1541 : Tree := (.fork part1459 part1540)
theorem part1541_ok : walk 328 9 part1541 = true :=
  join (m := 328) (d := 9) part1459_ok part1540_ok

def part1542 : Tree := (.fork part1458 part1541)
theorem part1542_ok : walk 72 8 part1542 = true :=
  join (m := 72) (d := 8) part1458_ok part1541_ok

def part1550 : Tree := (.fork part1548 part1549)
theorem part1550_ok : walk 241864 18 part1550 = true :=
  join (m := 241864) (d := 18) part1548_ok part1549_ok

def part1551 : Tree := (.fork part1547 part1550)
theorem part1551_ok : walk 110792 17 part1551 = true :=
  join (m := 110792) (d := 17) part1547_ok part1550_ok

def part1552 : Tree := (.fork part1546 part1551)
theorem part1552_ok : walk 45256 16 part1552 = true :=
  join (m := 45256) (d := 16) part1546_ok part1551_ok

def part1553 : Tree := (.fork part1545 part1552)
theorem part1553_ok : walk 12488 15 part1553 = true :=
  join (m := 12488) (d := 15) part1545_ok part1552_ok

def part1555 : Tree := (.fork part1553 part1554)
theorem part1555_ok : walk 12488 14 part1555 = true :=
  join (m := 12488) (d := 14) part1553_ok part1554_ok

def part1556 : Tree := (.fork part1544 part1555)
theorem part1556_ok : walk 4296 13 part1556 = true :=
  join (m := 4296) (d := 13) part1544_ok part1555_ok

def part1557 : Tree := (.fork part1543 part1556)
theorem part1557_ok : walk 200 12 part1557 = true :=
  join (m := 200) (d := 12) part1543_ok part1556_ok

def part1562 : Tree := (.fork part1560 part1561)
theorem part1562_ok : walk 84168 17 part1562 = true :=
  join (m := 84168) (d := 17) part1560_ok part1561_ok

def part1563 : Tree := (.fork part1559 part1562)
theorem part1563_ok : walk 18632 16 part1563 = true :=
  join (m := 18632) (d := 16) part1559_ok part1562_ok

def part1568 : Tree := (.fork part1566 part1567)
theorem part1568_ok : walk 248008 18 part1568 = true :=
  join (m := 248008) (d := 18) part1566_ok part1567_ok

def part1569 : Tree := (.fork part1565 part1568)
theorem part1569_ok : walk 116936 17 part1569 = true :=
  join (m := 116936) (d := 17) part1565_ok part1568_ok

def part1570 : Tree := (.fork part1564 part1569)
theorem part1570_ok : walk 51400 16 part1570 = true :=
  join (m := 51400) (d := 16) part1564_ok part1569_ok

def part1571 : Tree := (.fork part1563 part1570)
theorem part1571_ok : walk 18632 15 part1571 = true :=
  join (m := 18632) (d := 15) part1563_ok part1570_ok

def part1572 : Tree := (.fork part1558 part1571)
theorem part1572_ok : walk 2248 14 part1572 = true :=
  join (m := 2248) (d := 14) part1558_ok part1571_ok

def part1578 : Tree := (.fork part1576 part1577)
theorem part1578_ok : walk 239816 18 part1578 = true :=
  join (m := 239816) (d := 18) part1576_ok part1577_ok

def part1579 : Tree := (.fork part1575 part1578)
theorem part1579_ok : walk 108744 17 part1579 = true :=
  join (m := 108744) (d := 17) part1575_ok part1578_ok

def part1580 : Tree := (.fork part1574 part1579)
theorem part1580_ok : walk 43208 16 part1580 = true :=
  join (m := 43208) (d := 16) part1574_ok part1579_ok

def part1581 : Tree := (.fork part1573 part1580)
theorem part1581_ok : walk 10440 15 part1581 = true :=
  join (m := 10440) (d := 15) part1573_ok part1580_ok

def part1584 : Tree := (.fork part1582 part1583)
theorem part1584_ok : walk 26824 15 part1584 = true :=
  join (m := 26824) (d := 15) part1582_ok part1583_ok

def part1585 : Tree := (.fork part1581 part1584)
theorem part1585_ok : walk 10440 14 part1585 = true :=
  join (m := 10440) (d := 14) part1581_ok part1584_ok

def part1586 : Tree := (.fork part1572 part1585)
theorem part1586_ok : walk 2248 13 part1586 = true :=
  join (m := 2248) (d := 13) part1572_ok part1585_ok

def part1591 : Tree := (.fork part1589 part1590)
theorem part1591_ok : walk 88264 17 part1591 = true :=
  join (m := 88264) (d := 17) part1589_ok part1590_ok

def part1592 : Tree := (.fork part1588 part1591)
theorem part1592_ok : walk 22728 16 part1592 = true :=
  join (m := 22728) (d := 16) part1588_ok part1591_ok

def part1597 : Tree := (.fork part1595 part1596)
theorem part1597_ok : walk 252104 18 part1597 = true :=
  join (m := 252104) (d := 18) part1595_ok part1596_ok

def part1598 : Tree := (.fork part1594 part1597)
theorem part1598_ok : walk 121032 17 part1598 = true :=
  join (m := 121032) (d := 17) part1594_ok part1597_ok

def part1599 : Tree := (.fork part1593 part1598)
theorem part1599_ok : walk 55496 16 part1599 = true :=
  join (m := 55496) (d := 16) part1593_ok part1598_ok

def part1600 : Tree := (.fork part1592 part1599)
theorem part1600_ok : walk 22728 15 part1600 = true :=
  join (m := 22728) (d := 15) part1592_ok part1599_ok

def part1601 : Tree := (.fork part1587 part1600)
theorem part1601_ok : walk 6344 14 part1601 = true :=
  join (m := 6344) (d := 14) part1587_ok part1600_ok

def part1607 : Tree := (.fork part1605 part1606)
theorem part1607_ok : walk 243912 18 part1607 = true :=
  join (m := 243912) (d := 18) part1605_ok part1606_ok

def part1608 : Tree := (.fork part1604 part1607)
theorem part1608_ok : walk 112840 17 part1608 = true :=
  join (m := 112840) (d := 17) part1604_ok part1607_ok

def part1609 : Tree := (.fork part1603 part1608)
theorem part1609_ok : walk 47304 16 part1609 = true :=
  join (m := 47304) (d := 16) part1603_ok part1608_ok

def part1610 : Tree := (.fork part1602 part1609)
theorem part1610_ok : walk 14536 15 part1610 = true :=
  join (m := 14536) (d := 15) part1602_ok part1609_ok

def part1613 : Tree := (.fork part1611 part1612)
theorem part1613_ok : walk 30920 15 part1613 = true :=
  join (m := 30920) (d := 15) part1611_ok part1612_ok

def part1614 : Tree := (.fork part1610 part1613)
theorem part1614_ok : walk 14536 14 part1614 = true :=
  join (m := 14536) (d := 14) part1610_ok part1613_ok

def part1615 : Tree := (.fork part1601 part1614)
theorem part1615_ok : walk 6344 13 part1615 = true :=
  join (m := 6344) (d := 13) part1601_ok part1614_ok

def part1616 : Tree := (.fork part1586 part1615)
theorem part1616_ok : walk 2248 12 part1616 = true :=
  join (m := 2248) (d := 12) part1586_ok part1615_ok

def part1617 : Tree := (.fork part1557 part1616)
theorem part1617_ok : walk 200 11 part1617 = true :=
  join (m := 200) (d := 11) part1557_ok part1616_ok

def part1621 : Tree := (.fork part1619 part1620)
theorem part1621_ok : walk 3272 16 part1621 = true :=
  join (m := 3272) (d := 16) part1619_ok part1620_ok

def part1625 : Tree := (.fork part1623 part1624)
theorem part1625_ok : walk 167112 18 part1625 = true :=
  join (m := 167112) (d := 18) part1623_ok part1624_ok

def part1626 : Tree := (.fork part1622 part1625)
theorem part1626_ok : walk 36040 17 part1626 = true :=
  join (m := 36040) (d := 17) part1622_ok part1625_ok

def part1630 : Tree := (.fork part1628 part1629)
theorem part1630_ok : walk 232648 18 part1630 = true :=
  join (m := 232648) (d := 18) part1628_ok part1629_ok

def part1631 : Tree := (.fork part1627 part1630)
theorem part1631_ok : walk 101576 17 part1631 = true :=
  join (m := 101576) (d := 17) part1627_ok part1630_ok

def part1632 : Tree := (.fork part1626 part1631)
theorem part1632_ok : walk 36040 16 part1632 = true :=
  join (m := 36040) (d := 16) part1626_ok part1631_ok

def part1633 : Tree := (.fork part1621 part1632)
theorem part1633_ok : walk 3272 15 part1633 = true :=
  join (m := 3272) (d := 15) part1621_ok part1632_ok

def part1638 : Tree := (.fork part1636 part1637)
theorem part1638_ok : walk 117960 18 part1638 = true :=
  join (m := 117960) (d := 18) part1636_ok part1637_ok

def part1640 : Tree := (.fork part1638 part1639)
theorem part1640_ok : walk 117960 17 part1640 = true :=
  join (m := 117960) (d := 17) part1638_ok part1639_ok

def part1641 : Tree := (.fork part1635 part1640)
theorem part1641_ok : walk 52424 16 part1641 = true :=
  join (m := 52424) (d := 16) part1635_ok part1640_ok

def part1642 : Tree := (.fork part1634 part1641)
theorem part1642_ok : walk 19656 15 part1642 = true :=
  join (m := 19656) (d := 15) part1634_ok part1641_ok

def part1643 : Tree := (.fork part1633 part1642)
theorem part1643_ok : walk 3272 14 part1643 = true :=
  join (m := 3272) (d := 14) part1633_ok part1642_ok

def part1647 : Tree := (.fork part1645 part1646)
theorem part1647_ok : walk 77000 17 part1647 = true :=
  join (m := 77000) (d := 17) part1645_ok part1646_ok

def part1648 : Tree := (.fork part1644 part1647)
theorem part1648_ok : walk 11464 16 part1648 = true :=
  join (m := 11464) (d := 16) part1644_ok part1647_ok

def part1653 : Tree := (.fork part1651 part1652)
theorem part1653_ok : walk 240840 18 part1653 = true :=
  join (m := 240840) (d := 18) part1651_ok part1652_ok

def part1654 : Tree := (.fork part1650 part1653)
theorem part1654_ok : walk 109768 17 part1654 = true :=
  join (m := 109768) (d := 17) part1650_ok part1653_ok

def part1655 : Tree := (.fork part1649 part1654)
theorem part1655_ok : walk 44232 16 part1655 = true :=
  join (m := 44232) (d := 16) part1649_ok part1654_ok

def part1656 : Tree := (.fork part1648 part1655)
theorem part1656_ok : walk 11464 15 part1656 = true :=
  join (m := 11464) (d := 15) part1648_ok part1655_ok

def part1658 : Tree := (.fork part1656 part1657)
theorem part1658_ok : walk 11464 14 part1658 = true :=
  join (m := 11464) (d := 14) part1656_ok part1657_ok

def part1659 : Tree := (.fork part1643 part1658)
theorem part1659_ok : walk 3272 13 part1659 = true :=
  join (m := 3272) (d := 13) part1643_ok part1658_ok

def part1663 : Tree := (.fork part1661 part1662)
theorem part1663_ok : walk 72904 17 part1663 = true :=
  join (m := 72904) (d := 17) part1661_ok part1662_ok

def part1664 : Tree := (.fork part1660 part1663)
theorem part1664_ok : walk 7368 16 part1664 = true :=
  join (m := 7368) (d := 16) part1660_ok part1663_ok

def part1668 : Tree := (.fork part1666 part1667)
theorem part1668_ok : walk 171208 18 part1668 = true :=
  join (m := 171208) (d := 18) part1666_ok part1667_ok

def part1669 : Tree := (.fork part1665 part1668)
theorem part1669_ok : walk 40136 17 part1669 = true :=
  join (m := 40136) (d := 17) part1665_ok part1668_ok

def part1673 : Tree := (.fork part1671 part1672)
theorem part1673_ok : walk 236744 18 part1673 = true :=
  join (m := 236744) (d := 18) part1671_ok part1672_ok

def part1674 : Tree := (.fork part1670 part1673)
theorem part1674_ok : walk 105672 17 part1674 = true :=
  join (m := 105672) (d := 17) part1670_ok part1673_ok

def part1675 : Tree := (.fork part1669 part1674)
theorem part1675_ok : walk 40136 16 part1675 = true :=
  join (m := 40136) (d := 16) part1669_ok part1674_ok

def part1676 : Tree := (.fork part1664 part1675)
theorem part1676_ok : walk 7368 15 part1676 = true :=
  join (m := 7368) (d := 15) part1664_ok part1675_ok

def part1681 : Tree := (.fork part1679 part1680)
theorem part1681_ok : walk 122056 18 part1681 = true :=
  join (m := 122056) (d := 18) part1679_ok part1680_ok

def part1683 : Tree := (.fork part1681 part1682)
theorem part1683_ok : walk 122056 17 part1683 = true :=
  join (m := 122056) (d := 17) part1681_ok part1682_ok

def part1684 : Tree := (.fork part1678 part1683)
theorem part1684_ok : walk 56520 16 part1684 = true :=
  join (m := 56520) (d := 16) part1678_ok part1683_ok

def part1685 : Tree := (.fork part1677 part1684)
theorem part1685_ok : walk 23752 15 part1685 = true :=
  join (m := 23752) (d := 15) part1677_ok part1684_ok

def part1686 : Tree := (.fork part1676 part1685)
theorem part1686_ok : walk 7368 14 part1686 = true :=
  join (m := 7368) (d := 14) part1676_ok part1685_ok

def part1690 : Tree := (.fork part1688 part1689)
theorem part1690_ok : walk 81096 17 part1690 = true :=
  join (m := 81096) (d := 17) part1688_ok part1689_ok

def part1691 : Tree := (.fork part1687 part1690)
theorem part1691_ok : walk 15560 16 part1691 = true :=
  join (m := 15560) (d := 16) part1687_ok part1690_ok

def part1696 : Tree := (.fork part1694 part1695)
theorem part1696_ok : walk 244936 18 part1696 = true :=
  join (m := 244936) (d := 18) part1694_ok part1695_ok

def part1697 : Tree := (.fork part1693 part1696)
theorem part1697_ok : walk 113864 17 part1697 = true :=
  join (m := 113864) (d := 17) part1693_ok part1696_ok

def part1698 : Tree := (.fork part1692 part1697)
theorem part1698_ok : walk 48328 16 part1698 = true :=
  join (m := 48328) (d := 16) part1692_ok part1697_ok

def part1699 : Tree := (.fork part1691 part1698)
theorem part1699_ok : walk 15560 15 part1699 = true :=
  join (m := 15560) (d := 15) part1691_ok part1698_ok

def part1701 : Tree := (.fork part1699 part1700)
theorem part1701_ok : walk 15560 14 part1701 = true :=
  join (m := 15560) (d := 14) part1699_ok part1700_ok

def part1702 : Tree := (.fork part1686 part1701)
theorem part1702_ok : walk 7368 13 part1702 = true :=
  join (m := 7368) (d := 13) part1686_ok part1701_ok

def part1703 : Tree := (.fork part1659 part1702)
theorem part1703_ok : walk 3272 12 part1703 = true :=
  join (m := 3272) (d := 12) part1659_ok part1702_ok

def part1704 : Tree := (.fork part1618 part1703)
theorem part1704_ok : walk 1224 11 part1704 = true :=
  join (m := 1224) (d := 11) part1618_ok part1703_ok

def part1705 : Tree := (.fork part1617 part1704)
theorem part1705_ok : walk 200 10 part1705 = true :=
  join (m := 200) (d := 10) part1617_ok part1704_ok

def part1713 : Tree := (.fork part1711 part1712)
theorem part1713_ok : walk 242376 18 part1713 = true :=
  join (m := 242376) (d := 18) part1711_ok part1712_ok

def part1714 : Tree := (.fork part1710 part1713)
theorem part1714_ok : walk 111304 17 part1714 = true :=
  join (m := 111304) (d := 17) part1710_ok part1713_ok

def part1715 : Tree := (.fork part1709 part1714)
theorem part1715_ok : walk 45768 16 part1715 = true :=
  join (m := 45768) (d := 16) part1709_ok part1714_ok

def part1716 : Tree := (.fork part1708 part1715)
theorem part1716_ok : walk 13000 15 part1716 = true :=
  join (m := 13000) (d := 15) part1708_ok part1715_ok

def part1719 : Tree := (.fork part1717 part1718)
theorem part1719_ok : walk 29384 15 part1719 = true :=
  join (m := 29384) (d := 15) part1717_ok part1718_ok

def part1720 : Tree := (.fork part1716 part1719)
theorem part1720_ok : walk 13000 14 part1720 = true :=
  join (m := 13000) (d := 14) part1716_ok part1719_ok

def part1721 : Tree := (.fork part1707 part1720)
theorem part1721_ok : walk 4808 13 part1721 = true :=
  join (m := 4808) (d := 13) part1707_ok part1720_ok

def part1722 : Tree := (.fork part1706 part1721)
theorem part1722_ok : walk 712 12 part1722 = true :=
  join (m := 712) (d := 12) part1706_ok part1721_ok

def part1728 : Tree := (.fork part1726 part1727)
theorem part1728_ok : walk 117448 17 part1728 = true :=
  join (m := 117448) (d := 17) part1726_ok part1727_ok

def part1729 : Tree := (.fork part1725 part1728)
theorem part1729_ok : walk 51912 16 part1729 = true :=
  join (m := 51912) (d := 16) part1725_ok part1728_ok

def part1730 : Tree := (.fork part1724 part1729)
theorem part1730_ok : walk 19144 15 part1730 = true :=
  join (m := 19144) (d := 15) part1724_ok part1729_ok

def part1731 : Tree := (.fork part1723 part1730)
theorem part1731_ok : walk 2760 14 part1731 = true :=
  join (m := 2760) (d := 14) part1723_ok part1730_ok

def part1737 : Tree := (.fork part1735 part1736)
theorem part1737_ok : walk 240328 18 part1737 = true :=
  join (m := 240328) (d := 18) part1735_ok part1736_ok

def part1738 : Tree := (.fork part1734 part1737)
theorem part1738_ok : walk 109256 17 part1738 = true :=
  join (m := 109256) (d := 17) part1734_ok part1737_ok

def part1739 : Tree := (.fork part1733 part1738)
theorem part1739_ok : walk 43720 16 part1739 = true :=
  join (m := 43720) (d := 16) part1733_ok part1738_ok

def part1740 : Tree := (.fork part1732 part1739)
theorem part1740_ok : walk 10952 15 part1740 = true :=
  join (m := 10952) (d := 15) part1732_ok part1739_ok

def part1745 : Tree := (.fork part1743 part1744)
theorem part1745_ok : walk 223944 18 part1745 = true :=
  join (m := 223944) (d := 18) part1743_ok part1744_ok

def part1746 : Tree := (.fork part1742 part1745)
theorem part1746_ok : walk 92872 17 part1746 = true :=
  join (m := 92872) (d := 17) part1742_ok part1745_ok

def part1747 : Tree := (.fork part1741 part1746)
theorem part1747_ok : walk 27336 16 part1747 = true :=
  join (m := 27336) (d := 16) part1741_ok part1746_ok

def part1749 : Tree := (.fork part1747 part1748)
theorem part1749_ok : walk 27336 15 part1749 = true :=
  join (m := 27336) (d := 15) part1747_ok part1748_ok

def part1750 : Tree := (.fork part1740 part1749)
theorem part1750_ok : walk 10952 14 part1750 = true :=
  join (m := 10952) (d := 14) part1740_ok part1749_ok

def part1751 : Tree := (.fork part1731 part1750)
theorem part1751_ok : walk 2760 13 part1751 = true :=
  join (m := 2760) (d := 13) part1731_ok part1750_ok

def part1757 : Tree := (.fork part1755 part1756)
theorem part1757_ok : walk 219848 18 part1757 = true :=
  join (m := 219848) (d := 18) part1755_ok part1756_ok

def part1758 : Tree := (.fork part1754 part1757)
theorem part1758_ok : walk 88776 17 part1758 = true :=
  join (m := 88776) (d := 17) part1754_ok part1757_ok

def part1759 : Tree := (.fork part1753 part1758)
theorem part1759_ok : walk 23240 16 part1759 = true :=
  join (m := 23240) (d := 16) part1753_ok part1758_ok

def part1764 : Tree := (.fork part1762 part1763)
theorem part1764_ok : walk 252616 18 part1764 = true :=
  join (m := 252616) (d := 18) part1762_ok part1763_ok

def part1765 : Tree := (.fork part1761 part1764)
theorem part1765_ok : walk 121544 17 part1765 = true :=
  join (m := 121544) (d := 17) part1761_ok part1764_ok

def part1766 : Tree := (.fork part1760 part1765)
theorem part1766_ok : walk 56008 16 part1766 = true :=
  join (m := 56008) (d := 16) part1760_ok part1765_ok

def part1767 : Tree := (.fork part1759 part1766)
theorem part1767_ok : walk 23240 15 part1767 = true :=
  join (m := 23240) (d := 15) part1759_ok part1766_ok

def part1768 : Tree := (.fork part1752 part1767)
theorem part1768_ok : walk 6856 14 part1768 = true :=
  join (m := 6856) (d := 14) part1752_ok part1767_ok

def part1773 : Tree := (.fork part1771 part1772)
theorem part1773_ok : walk 211656 18 part1773 = true :=
  join (m := 211656) (d := 18) part1771_ok part1772_ok

def part1774 : Tree := (.fork part1770 part1773)
theorem part1774_ok : walk 80584 17 part1774 = true :=
  join (m := 80584) (d := 17) part1770_ok part1773_ok

def part1775 : Tree := (.fork part1769 part1774)
theorem part1775_ok : walk 15048 16 part1775 = true :=
  join (m := 15048) (d := 16) part1769_ok part1774_ok

def part1780 : Tree := (.fork part1778 part1779)
theorem part1780_ok : walk 244424 18 part1780 = true :=
  join (m := 244424) (d := 18) part1778_ok part1779_ok

def part1781 : Tree := (.fork part1777 part1780)
theorem part1781_ok : walk 113352 17 part1781 = true :=
  join (m := 113352) (d := 17) part1777_ok part1780_ok

def part1782 : Tree := (.fork part1776 part1781)
theorem part1782_ok : walk 47816 16 part1782 = true :=
  join (m := 47816) (d := 16) part1776_ok part1781_ok

def part1783 : Tree := (.fork part1775 part1782)
theorem part1783_ok : walk 15048 15 part1783 = true :=
  join (m := 15048) (d := 15) part1775_ok part1782_ok

def part1788 : Tree := (.fork part1786 part1787)
theorem part1788_ok : walk 228040 18 part1788 = true :=
  join (m := 228040) (d := 18) part1786_ok part1787_ok

def part1789 : Tree := (.fork part1785 part1788)
theorem part1789_ok : walk 96968 17 part1789 = true :=
  join (m := 96968) (d := 17) part1785_ok part1788_ok

def part1790 : Tree := (.fork part1784 part1789)
theorem part1790_ok : walk 31432 16 part1790 = true :=
  join (m := 31432) (d := 16) part1784_ok part1789_ok

def part1792 : Tree := (.fork part1790 part1791)
theorem part1792_ok : walk 31432 15 part1792 = true :=
  join (m := 31432) (d := 15) part1790_ok part1791_ok

def part1793 : Tree := (.fork part1783 part1792)
theorem part1793_ok : walk 15048 14 part1793 = true :=
  join (m := 15048) (d := 14) part1783_ok part1792_ok

def part1794 : Tree := (.fork part1768 part1793)
theorem part1794_ok : walk 6856 13 part1794 = true :=
  join (m := 6856) (d := 13) part1768_ok part1793_ok

def part1795 : Tree := (.fork part1751 part1794)
theorem part1795_ok : walk 2760 12 part1795 = true :=
  join (m := 2760) (d := 12) part1751_ok part1794_ok

def part1796 : Tree := (.fork part1722 part1795)
theorem part1796_ok : walk 712 11 part1796 = true :=
  join (m := 712) (d := 11) part1722_ok part1795_ok

def part1800 : Tree := (.fork part1798 part1799)
theorem part1800_ok : walk 9928 14 part1800 = true :=
  join (m := 9928) (d := 14) part1798_ok part1799_ok

def part1801 : Tree := (.fork part1797 part1800)
theorem part1801_ok : walk 1736 13 part1801 = true :=
  join (m := 1736) (d := 13) part1797_ok part1800_ok

def part1806 : Tree := (.fork part1804 part1805)
theorem part1806_ok : walk 104136 17 part1806 = true :=
  join (m := 104136) (d := 17) part1804_ok part1805_ok

def part1807 : Tree := (.fork part1803 part1806)
theorem part1807_ok : walk 38600 16 part1807 = true :=
  join (m := 38600) (d := 16) part1803_ok part1806_ok

def part1808 : Tree := (.fork part1802 part1807)
theorem part1808_ok : walk 5832 15 part1808 = true :=
  join (m := 5832) (d := 15) part1802_ok part1807_ok

def part1813 : Tree := (.fork part1811 part1812)
theorem part1813_ok : walk 120520 18 part1813 = true :=
  join (m := 120520) (d := 18) part1811_ok part1812_ok

def part1816 : Tree := (.fork part1814 part1815)
theorem part1816_ok : walk 251592 18 part1816 = true :=
  join (m := 251592) (d := 18) part1814_ok part1815_ok

def part1817 : Tree := (.fork part1813 part1816)
theorem part1817_ok : walk 120520 17 part1817 = true :=
  join (m := 120520) (d := 17) part1813_ok part1816_ok

def part1818 : Tree := (.fork part1810 part1817)
theorem part1818_ok : walk 54984 16 part1818 = true :=
  join (m := 54984) (d := 16) part1810_ok part1817_ok

def part1819 : Tree := (.fork part1809 part1818)
theorem part1819_ok : walk 22216 15 part1819 = true :=
  join (m := 22216) (d := 15) part1809_ok part1818_ok

def part1820 : Tree := (.fork part1808 part1819)
theorem part1820_ok : walk 5832 14 part1820 = true :=
  join (m := 5832) (d := 14) part1808_ok part1819_ok

def part1825 : Tree := (.fork part1823 part1824)
theorem part1825_ok : walk 210632 18 part1825 = true :=
  join (m := 210632) (d := 18) part1823_ok part1824_ok

def part1826 : Tree := (.fork part1822 part1825)
theorem part1826_ok : walk 79560 17 part1826 = true :=
  join (m := 79560) (d := 17) part1822_ok part1825_ok

def part1827 : Tree := (.fork part1821 part1826)
theorem part1827_ok : walk 14024 16 part1827 = true :=
  join (m := 14024) (d := 16) part1821_ok part1826_ok

def part1832 : Tree := (.fork part1830 part1831)
theorem part1832_ok : walk 243400 18 part1832 = true :=
  join (m := 243400) (d := 18) part1830_ok part1831_ok

def part1833 : Tree := (.fork part1829 part1832)
theorem part1833_ok : walk 112328 17 part1833 = true :=
  join (m := 112328) (d := 17) part1829_ok part1832_ok

def part1834 : Tree := (.fork part1828 part1833)
theorem part1834_ok : walk 46792 16 part1834 = true :=
  join (m := 46792) (d := 16) part1828_ok part1833_ok

def part1835 : Tree := (.fork part1827 part1834)
theorem part1835_ok : walk 14024 15 part1835 = true :=
  join (m := 14024) (d := 15) part1827_ok part1834_ok

def part1840 : Tree := (.fork part1838 part1839)
theorem part1840_ok : walk 227016 18 part1840 = true :=
  join (m := 227016) (d := 18) part1838_ok part1839_ok

def part1841 : Tree := (.fork part1837 part1840)
theorem part1841_ok : walk 95944 17 part1841 = true :=
  join (m := 95944) (d := 17) part1837_ok part1840_ok

def part1842 : Tree := (.fork part1836 part1841)
theorem part1842_ok : walk 30408 16 part1842 = true :=
  join (m := 30408) (d := 16) part1836_ok part1841_ok

def part1844 : Tree := (.fork part1842 part1843)
theorem part1844_ok : walk 30408 15 part1844 = true :=
  join (m := 30408) (d := 15) part1842_ok part1843_ok

def part1845 : Tree := (.fork part1835 part1844)
theorem part1845_ok : walk 14024 14 part1845 = true :=
  join (m := 14024) (d := 14) part1835_ok part1844_ok

def part1846 : Tree := (.fork part1820 part1845)
theorem part1846_ok : walk 5832 13 part1846 = true :=
  join (m := 5832) (d := 13) part1820_ok part1845_ok

def part1847 : Tree := (.fork part1801 part1846)
theorem part1847_ok : walk 1736 12 part1847 = true :=
  join (m := 1736) (d := 12) part1801_ok part1846_ok

def part1853 : Tree := (.fork part1851 part1852)
theorem part1853_ok : walk 233160 18 part1853 = true :=
  join (m := 233160) (d := 18) part1851_ok part1852_ok

def part1854 : Tree := (.fork part1850 part1853)
theorem part1854_ok : walk 102088 17 part1854 = true :=
  join (m := 102088) (d := 17) part1850_ok part1853_ok

def part1855 : Tree := (.fork part1849 part1854)
theorem part1855_ok : walk 36552 16 part1855 = true :=
  join (m := 36552) (d := 16) part1849_ok part1854_ok

def part1856 : Tree := (.fork part1848 part1855)
theorem part1856_ok : walk 3784 15 part1856 = true :=
  join (m := 3784) (d := 15) part1848_ok part1855_ok

def part1860 : Tree := (.fork part1858 part1859)
theorem part1860_ok : walk 85704 18 part1860 = true :=
  join (m := 85704) (d := 18) part1858_ok part1859_ok

def part1863 : Tree := (.fork part1861 part1862)
theorem part1863_ok : walk 216776 18 part1863 = true :=
  join (m := 216776) (d := 18) part1861_ok part1862_ok

def part1864 : Tree := (.fork part1860 part1863)
theorem part1864_ok : walk 85704 17 part1864 = true :=
  join (m := 85704) (d := 17) part1860_ok part1863_ok

def part1865 : Tree := (.fork part1857 part1864)
theorem part1865_ok : walk 20168 16 part1865 = true :=
  join (m := 20168) (d := 16) part1857_ok part1864_ok

def part1869 : Tree := (.fork part1867 part1868)
theorem part1869_ok : walk 118472 18 part1869 = true :=
  join (m := 118472) (d := 18) part1867_ok part1868_ok

def part1872 : Tree := (.fork part1870 part1871)
theorem part1872_ok : walk 249544 18 part1872 = true :=
  join (m := 249544) (d := 18) part1870_ok part1871_ok

def part1873 : Tree := (.fork part1869 part1872)
theorem part1873_ok : walk 118472 17 part1873 = true :=
  join (m := 118472) (d := 17) part1869_ok part1872_ok

def part1874 : Tree := (.fork part1866 part1873)
theorem part1874_ok : walk 52936 16 part1874 = true :=
  join (m := 52936) (d := 16) part1866_ok part1873_ok

def part1875 : Tree := (.fork part1865 part1874)
theorem part1875_ok : walk 20168 15 part1875 = true :=
  join (m := 20168) (d := 15) part1865_ok part1874_ok

def part1876 : Tree := (.fork part1856 part1875)
theorem part1876_ok : walk 3784 14 part1876 = true :=
  join (m := 3784) (d := 14) part1856_ok part1875_ok

def part1881 : Tree := (.fork part1879 part1880)
theorem part1881_ok : walk 208584 18 part1881 = true :=
  join (m := 208584) (d := 18) part1879_ok part1880_ok

def part1882 : Tree := (.fork part1878 part1881)
theorem part1882_ok : walk 77512 17 part1882 = true :=
  join (m := 77512) (d := 17) part1878_ok part1881_ok

def part1883 : Tree := (.fork part1877 part1882)
theorem part1883_ok : walk 11976 16 part1883 = true :=
  join (m := 11976) (d := 16) part1877_ok part1882_ok

def part1888 : Tree := (.fork part1886 part1887)
theorem part1888_ok : walk 241352 18 part1888 = true :=
  join (m := 241352) (d := 18) part1886_ok part1887_ok

def part1889 : Tree := (.fork part1885 part1888)
theorem part1889_ok : walk 110280 17 part1889 = true :=
  join (m := 110280) (d := 17) part1885_ok part1888_ok

def part1890 : Tree := (.fork part1884 part1889)
theorem part1890_ok : walk 44744 16 part1890 = true :=
  join (m := 44744) (d := 16) part1884_ok part1889_ok

def part1891 : Tree := (.fork part1883 part1890)
theorem part1891_ok : walk 11976 15 part1891 = true :=
  join (m := 11976) (d := 15) part1883_ok part1890_ok

def part1896 : Tree := (.fork part1894 part1895)
theorem part1896_ok : walk 224968 18 part1896 = true :=
  join (m := 224968) (d := 18) part1894_ok part1895_ok

def part1897 : Tree := (.fork part1893 part1896)
theorem part1897_ok : walk 93896 17 part1897 = true :=
  join (m := 93896) (d := 17) part1893_ok part1896_ok

def part1898 : Tree := (.fork part1892 part1897)
theorem part1898_ok : walk 28360 16 part1898 = true :=
  join (m := 28360) (d := 16) part1892_ok part1897_ok

def part1900 : Tree := (.fork part1898 part1899)
theorem part1900_ok : walk 28360 15 part1900 = true :=
  join (m := 28360) (d := 15) part1898_ok part1899_ok

def part1901 : Tree := (.fork part1891 part1900)
theorem part1901_ok : walk 11976 14 part1901 = true :=
  join (m := 11976) (d := 14) part1891_ok part1900_ok

def part1902 : Tree := (.fork part1876 part1901)
theorem part1902_ok : walk 3784 13 part1902 = true :=
  join (m := 3784) (d := 13) part1876_ok part1901_ok

def part1906 : Tree := (.fork part1904 part1905)
theorem part1906_ok : walk 73416 17 part1906 = true :=
  join (m := 73416) (d := 17) part1904_ok part1905_ok

def part1907 : Tree := (.fork part1903 part1906)
theorem part1907_ok : walk 7880 16 part1907 = true :=
  join (m := 7880) (d := 16) part1903_ok part1906_ok

def part1912 : Tree := (.fork part1910 part1911)
theorem part1912_ok : walk 237256 18 part1912 = true :=
  join (m := 237256) (d := 18) part1910_ok part1911_ok

def part1913 : Tree := (.fork part1909 part1912)
theorem part1913_ok : walk 106184 17 part1913 = true :=
  join (m := 106184) (d := 17) part1909_ok part1912_ok

def part1914 : Tree := (.fork part1908 part1913)
theorem part1914_ok : walk 40648 16 part1914 = true :=
  join (m := 40648) (d := 16) part1908_ok part1913_ok

def part1915 : Tree := (.fork part1907 part1914)
theorem part1915_ok : walk 7880 15 part1915 = true :=
  join (m := 7880) (d := 15) part1907_ok part1914_ok

def part1919 : Tree := (.fork part1917 part1918)
theorem part1919_ok : walk 89800 18 part1919 = true :=
  join (m := 89800) (d := 18) part1917_ok part1918_ok

def part1922 : Tree := (.fork part1920 part1921)
theorem part1922_ok : walk 220872 18 part1922 = true :=
  join (m := 220872) (d := 18) part1920_ok part1921_ok

def part1923 : Tree := (.fork part1919 part1922)
theorem part1923_ok : walk 89800 17 part1923 = true :=
  join (m := 89800) (d := 17) part1919_ok part1922_ok

def part1924 : Tree := (.fork part1916 part1923)
theorem part1924_ok : walk 24264 16 part1924 = true :=
  join (m := 24264) (d := 16) part1916_ok part1923_ok

def part1928 : Tree := (.fork part1926 part1927)
theorem part1928_ok : walk 122568 18 part1928 = true :=
  join (m := 122568) (d := 18) part1926_ok part1927_ok

def part1931 : Tree := (.fork part1929 part1930)
theorem part1931_ok : walk 253640 18 part1931 = true :=
  join (m := 253640) (d := 18) part1929_ok part1930_ok

def part1932 : Tree := (.fork part1928 part1931)
theorem part1932_ok : walk 122568 17 part1932 = true :=
  join (m := 122568) (d := 17) part1928_ok part1931_ok

def part1933 : Tree := (.fork part1925 part1932)
theorem part1933_ok : walk 57032 16 part1933 = true :=
  join (m := 57032) (d := 16) part1925_ok part1932_ok

def part1934 : Tree := (.fork part1924 part1933)
theorem part1934_ok : walk 24264 15 part1934 = true :=
  join (m := 24264) (d := 15) part1924_ok part1933_ok

def part1935 : Tree := (.fork part1915 part1934)
theorem part1935_ok : walk 7880 14 part1935 = true :=
  join (m := 7880) (d := 14) part1915_ok part1934_ok

def part1940 : Tree := (.fork part1938 part1939)
theorem part1940_ok : walk 212680 18 part1940 = true :=
  join (m := 212680) (d := 18) part1938_ok part1939_ok

def part1941 : Tree := (.fork part1937 part1940)
theorem part1941_ok : walk 81608 17 part1941 = true :=
  join (m := 81608) (d := 17) part1937_ok part1940_ok

def part1942 : Tree := (.fork part1936 part1941)
theorem part1942_ok : walk 16072 16 part1942 = true :=
  join (m := 16072) (d := 16) part1936_ok part1941_ok

def part1947 : Tree := (.fork part1945 part1946)
theorem part1947_ok : walk 245448 18 part1947 = true :=
  join (m := 245448) (d := 18) part1945_ok part1946_ok

def part1948 : Tree := (.fork part1944 part1947)
theorem part1948_ok : walk 114376 17 part1948 = true :=
  join (m := 114376) (d := 17) part1944_ok part1947_ok

def part1949 : Tree := (.fork part1943 part1948)
theorem part1949_ok : walk 48840 16 part1949 = true :=
  join (m := 48840) (d := 16) part1943_ok part1948_ok

def part1950 : Tree := (.fork part1942 part1949)
theorem part1950_ok : walk 16072 15 part1950 = true :=
  join (m := 16072) (d := 15) part1942_ok part1949_ok

def part1955 : Tree := (.fork part1953 part1954)
theorem part1955_ok : walk 229064 18 part1955 = true :=
  join (m := 229064) (d := 18) part1953_ok part1954_ok

def part1956 : Tree := (.fork part1952 part1955)
theorem part1956_ok : walk 97992 17 part1956 = true :=
  join (m := 97992) (d := 17) part1952_ok part1955_ok

def part1957 : Tree := (.fork part1951 part1956)
theorem part1957_ok : walk 32456 16 part1957 = true :=
  join (m := 32456) (d := 16) part1951_ok part1956_ok

def part1959 : Tree := (.fork part1957 part1958)
theorem part1959_ok : walk 32456 15 part1959 = true :=
  join (m := 32456) (d := 15) part1957_ok part1958_ok

def part1960 : Tree := (.fork part1950 part1959)
theorem part1960_ok : walk 16072 14 part1960 = true :=
  join (m := 16072) (d := 14) part1950_ok part1959_ok

def part1961 : Tree := (.fork part1935 part1960)
theorem part1961_ok : walk 7880 13 part1961 = true :=
  join (m := 7880) (d := 13) part1935_ok part1960_ok

def part1962 : Tree := (.fork part1902 part1961)
theorem part1962_ok : walk 3784 12 part1962 = true :=
  join (m := 3784) (d := 12) part1902_ok part1961_ok

def part1963 : Tree := (.fork part1847 part1962)
theorem part1963_ok : walk 1736 11 part1963 = true :=
  join (m := 1736) (d := 11) part1847_ok part1962_ok

def part1964 : Tree := (.fork part1796 part1963)
theorem part1964_ok : walk 712 10 part1964 = true :=
  join (m := 712) (d := 10) part1796_ok part1963_ok

def part1965 : Tree := (.fork part1705 part1964)
theorem part1965_ok : walk 200 9 part1965 = true :=
  join (m := 200) (d := 9) part1705_ok part1964_ok

def part1974 : Tree := (.fork part1972 part1973)
theorem part1974_ok : walk 224200 18 part1974 = true :=
  join (m := 224200) (d := 18) part1972_ok part1973_ok

def part1975 : Tree := (.fork part1971 part1974)
theorem part1975_ok : walk 93128 17 part1975 = true :=
  join (m := 93128) (d := 17) part1971_ok part1974_ok

def part1976 : Tree := (.fork part1970 part1975)
theorem part1976_ok : walk 27592 16 part1976 = true :=
  join (m := 27592) (d := 16) part1970_ok part1975_ok

def part1978 : Tree := (.fork part1976 part1977)
theorem part1978_ok : walk 27592 15 part1978 = true :=
  join (m := 27592) (d := 15) part1976_ok part1977_ok

def part1979 : Tree := (.fork part1969 part1978)
theorem part1979_ok : walk 11208 14 part1979 = true :=
  join (m := 11208) (d := 14) part1969_ok part1978_ok

def part1980 : Tree := (.fork part1968 part1979)
theorem part1980_ok : walk 3016 13 part1980 = true :=
  join (m := 3016) (d := 13) part1968_ok part1979_ok

def part1986 : Tree := (.fork part1984 part1985)
theorem part1986_ok : walk 121800 17 part1986 = true :=
  join (m := 121800) (d := 17) part1984_ok part1985_ok

def part1987 : Tree := (.fork part1983 part1986)
theorem part1987_ok : walk 56264 16 part1987 = true :=
  join (m := 56264) (d := 16) part1983_ok part1986_ok

def part1988 : Tree := (.fork part1982 part1987)
theorem part1988_ok : walk 23496 15 part1988 = true :=
  join (m := 23496) (d := 15) part1982_ok part1987_ok

def part1989 : Tree := (.fork part1981 part1988)
theorem part1989_ok : walk 7112 14 part1989 = true :=
  join (m := 7112) (d := 14) part1981_ok part1988_ok

def part1994 : Tree := (.fork part1992 part1993)
theorem part1994_ok : walk 211912 18 part1994 = true :=
  join (m := 211912) (d := 18) part1992_ok part1993_ok

def part1995 : Tree := (.fork part1991 part1994)
theorem part1995_ok : walk 80840 17 part1995 = true :=
  join (m := 80840) (d := 17) part1991_ok part1994_ok

def part1996 : Tree := (.fork part1990 part1995)
theorem part1996_ok : walk 15304 16 part1996 = true :=
  join (m := 15304) (d := 16) part1990_ok part1995_ok

def part2001 : Tree := (.fork part1999 part2000)
theorem part2001_ok : walk 244680 18 part2001 = true :=
  join (m := 244680) (d := 18) part1999_ok part2000_ok

def part2002 : Tree := (.fork part1998 part2001)
theorem part2002_ok : walk 113608 17 part2002 = true :=
  join (m := 113608) (d := 17) part1998_ok part2001_ok

def part2003 : Tree := (.fork part1997 part2002)
theorem part2003_ok : walk 48072 16 part2003 = true :=
  join (m := 48072) (d := 16) part1997_ok part2002_ok

def part2004 : Tree := (.fork part1996 part2003)
theorem part2004_ok : walk 15304 15 part2004 = true :=
  join (m := 15304) (d := 15) part1996_ok part2003_ok

def part2009 : Tree := (.fork part2007 part2008)
theorem part2009_ok : walk 228296 18 part2009 = true :=
  join (m := 228296) (d := 18) part2007_ok part2008_ok

def part2010 : Tree := (.fork part2006 part2009)
theorem part2010_ok : walk 97224 17 part2010 = true :=
  join (m := 97224) (d := 17) part2006_ok part2009_ok

def part2011 : Tree := (.fork part2005 part2010)
theorem part2011_ok : walk 31688 16 part2011 = true :=
  join (m := 31688) (d := 16) part2005_ok part2010_ok

def part2013 : Tree := (.fork part2011 part2012)
theorem part2013_ok : walk 31688 15 part2013 = true :=
  join (m := 31688) (d := 15) part2011_ok part2012_ok

def part2014 : Tree := (.fork part2004 part2013)
theorem part2014_ok : walk 15304 14 part2014 = true :=
  join (m := 15304) (d := 14) part2004_ok part2013_ok

def part2015 : Tree := (.fork part1989 part2014)
theorem part2015_ok : walk 7112 13 part2015 = true :=
  join (m := 7112) (d := 13) part1989_ok part2014_ok

def part2016 : Tree := (.fork part1980 part2015)
theorem part2016_ok : walk 3016 12 part2016 = true :=
  join (m := 3016) (d := 12) part1980_ok part2015_ok

def part2017 : Tree := (.fork part1967 part2016)
theorem part2017_ok : walk 968 11 part2017 = true :=
  join (m := 968) (d := 11) part1967_ok part2016_ok

def part2023 : Tree := (.fork part2021 part2022)
theorem part2023_ok : walk 167880 18 part2023 = true :=
  join (m := 167880) (d := 18) part2021_ok part2022_ok

def part2024 : Tree := (.fork part2020 part2023)
theorem part2024_ok : walk 36808 17 part2024 = true :=
  join (m := 36808) (d := 17) part2020_ok part2023_ok

def part2027 : Tree := (.fork part2025 part2026)
theorem part2027_ok : walk 102344 18 part2027 = true :=
  join (m := 102344) (d := 18) part2025_ok part2026_ok

def part2030 : Tree := (.fork part2028 part2029)
theorem part2030_ok : walk 233416 18 part2030 = true :=
  join (m := 233416) (d := 18) part2028_ok part2029_ok

def part2031 : Tree := (.fork part2027 part2030)
theorem part2031_ok : walk 102344 17 part2031 = true :=
  join (m := 102344) (d := 17) part2027_ok part2030_ok

def part2032 : Tree := (.fork part2024 part2031)
theorem part2032_ok : walk 36808 16 part2032 = true :=
  join (m := 36808) (d := 16) part2024_ok part2031_ok

def part2033 : Tree := (.fork part2019 part2032)
theorem part2033_ok : walk 4040 15 part2033 = true :=
  join (m := 4040) (d := 15) part2019_ok part2032_ok

def part2038 : Tree := (.fork part2036 part2037)
theorem part2038_ok : walk 118728 18 part2038 = true :=
  join (m := 118728) (d := 18) part2036_ok part2037_ok

def part2040 : Tree := (.fork part2038 part2039)
theorem part2040_ok : walk 118728 17 part2040 = true :=
  join (m := 118728) (d := 17) part2038_ok part2039_ok

def part2041 : Tree := (.fork part2035 part2040)
theorem part2041_ok : walk 53192 16 part2041 = true :=
  join (m := 53192) (d := 16) part2035_ok part2040_ok

def part2042 : Tree := (.fork part2034 part2041)
theorem part2042_ok : walk 20424 15 part2042 = true :=
  join (m := 20424) (d := 15) part2034_ok part2041_ok

def part2043 : Tree := (.fork part2033 part2042)
theorem part2043_ok : walk 4040 14 part2043 = true :=
  join (m := 4040) (d := 14) part2033_ok part2042_ok

def part2047 : Tree := (.fork part2045 part2046)
theorem part2047_ok : walk 77768 17 part2047 = true :=
  join (m := 77768) (d := 17) part2045_ok part2046_ok

def part2048 : Tree := (.fork part2044 part2047)
theorem part2048_ok : walk 12232 16 part2048 = true :=
  join (m := 12232) (d := 16) part2044_ok part2047_ok

def part2053 : Tree := (.fork part2051 part2052)
theorem part2053_ok : walk 241608 18 part2053 = true :=
  join (m := 241608) (d := 18) part2051_ok part2052_ok

def part2054 : Tree := (.fork part2050 part2053)
theorem part2054_ok : walk 110536 17 part2054 = true :=
  join (m := 110536) (d := 17) part2050_ok part2053_ok

def part2055 : Tree := (.fork part2049 part2054)
theorem part2055_ok : walk 45000 16 part2055 = true :=
  join (m := 45000) (d := 16) part2049_ok part2054_ok

def part2056 : Tree := (.fork part2048 part2055)
theorem part2056_ok : walk 12232 15 part2056 = true :=
  join (m := 12232) (d := 15) part2048_ok part2055_ok

def part2058 : Tree := (.fork part2056 part2057)
theorem part2058_ok : walk 12232 14 part2058 = true :=
  join (m := 12232) (d := 14) part2056_ok part2057_ok

def part2059 : Tree := (.fork part2043 part2058)
theorem part2059_ok : walk 4040 13 part2059 = true :=
  join (m := 4040) (d := 13) part2043_ok part2058_ok

def part2064 : Tree := (.fork part2062 part2063)
theorem part2064_ok : walk 171976 18 part2064 = true :=
  join (m := 171976) (d := 18) part2062_ok part2063_ok

def part2065 : Tree := (.fork part2061 part2064)
theorem part2065_ok : walk 40904 17 part2065 = true :=
  join (m := 40904) (d := 17) part2061_ok part2064_ok

def part2068 : Tree := (.fork part2066 part2067)
theorem part2068_ok : walk 106440 18 part2068 = true :=
  join (m := 106440) (d := 18) part2066_ok part2067_ok

def part2071 : Tree := (.fork part2069 part2070)
theorem part2071_ok : walk 237512 18 part2071 = true :=
  join (m := 237512) (d := 18) part2069_ok part2070_ok

def part2072 : Tree := (.fork part2068 part2071)
theorem part2072_ok : walk 106440 17 part2072 = true :=
  join (m := 106440) (d := 17) part2068_ok part2071_ok

def part2073 : Tree := (.fork part2065 part2072)
theorem part2073_ok : walk 40904 16 part2073 = true :=
  join (m := 40904) (d := 16) part2065_ok part2072_ok

def part2074 : Tree := (.fork part2060 part2073)
theorem part2074_ok : walk 8136 15 part2074 = true :=
  join (m := 8136) (d := 15) part2060_ok part2073_ok

def part2079 : Tree := (.fork part2077 part2078)
theorem part2079_ok : walk 122824 18 part2079 = true :=
  join (m := 122824) (d := 18) part2077_ok part2078_ok

def part2081 : Tree := (.fork part2079 part2080)
theorem part2081_ok : walk 122824 17 part2081 = true :=
  join (m := 122824) (d := 17) part2079_ok part2080_ok

def part2082 : Tree := (.fork part2076 part2081)
theorem part2082_ok : walk 57288 16 part2082 = true :=
  join (m := 57288) (d := 16) part2076_ok part2081_ok

def part2083 : Tree := (.fork part2075 part2082)
theorem part2083_ok : walk 24520 15 part2083 = true :=
  join (m := 24520) (d := 15) part2075_ok part2082_ok

def part2084 : Tree := (.fork part2074 part2083)
theorem part2084_ok : walk 8136 14 part2084 = true :=
  join (m := 8136) (d := 14) part2074_ok part2083_ok

def part2088 : Tree := (.fork part2086 part2087)
theorem part2088_ok : walk 81864 18 part2088 = true :=
  join (m := 81864) (d := 18) part2086_ok part2087_ok

def part2090 : Tree := (.fork part2088 part2089)
theorem part2090_ok : walk 81864 17 part2090 = true :=
  join (m := 81864) (d := 17) part2088_ok part2089_ok

def part2091 : Tree := (.fork part2085 part2090)
theorem part2091_ok : walk 16328 16 part2091 = true :=
  join (m := 16328) (d := 16) part2085_ok part2090_ok

def part2096 : Tree := (.fork part2094 part2095)
theorem part2096_ok : walk 245704 18 part2096 = true :=
  join (m := 245704) (d := 18) part2094_ok part2095_ok

def part2097 : Tree := (.fork part2093 part2096)
theorem part2097_ok : walk 114632 17 part2097 = true :=
  join (m := 114632) (d := 17) part2093_ok part2096_ok

def part2098 : Tree := (.fork part2092 part2097)
theorem part2098_ok : walk 49096 16 part2098 = true :=
  join (m := 49096) (d := 16) part2092_ok part2097_ok

def part2099 : Tree := (.fork part2091 part2098)
theorem part2099_ok : walk 16328 15 part2099 = true :=
  join (m := 16328) (d := 15) part2091_ok part2098_ok

def part2101 : Tree := (.fork part2099 part2100)
theorem part2101_ok : walk 16328 14 part2101 = true :=
  join (m := 16328) (d := 14) part2099_ok part2100_ok

def part2102 : Tree := (.fork part2084 part2101)
theorem part2102_ok : walk 8136 13 part2102 = true :=
  join (m := 8136) (d := 13) part2084_ok part2101_ok

def part2103 : Tree := (.fork part2059 part2102)
theorem part2103_ok : walk 4040 12 part2103 = true :=
  join (m := 4040) (d := 12) part2059_ok part2102_ok

def part2104 : Tree := (.fork part2018 part2103)
theorem part2104_ok : walk 1992 11 part2104 = true :=
  join (m := 1992) (d := 11) part2018_ok part2103_ok

def part2105 : Tree := (.fork part2017 part2104)
theorem part2105_ok : walk 968 10 part2105 = true :=
  join (m := 968) (d := 10) part2017_ok part2104_ok

def part2106 : Tree := (.fork part1966 part2105)
theorem part2106_ok : walk 456 9 part2106 = true :=
  join (m := 456) (d := 9) part1966_ok part2105_ok

def part2107 : Tree := (.fork part1965 part2106)
theorem part2107_ok : walk 200 8 part2107 = true :=
  join (m := 200) (d := 8) part1965_ok part2106_ok

def part2108 : Tree := (.fork part1542 part2107)
theorem part2108_ok : walk 72 7 part2108 = true :=
  join (m := 72) (d := 7) part1542_ok part2107_ok

def part2109 : Tree := (.fork part1457 part2108)
theorem part2109_ok : walk 8 6 part2109 = true :=
  join (m := 8) (d := 6) part1457_ok part2108_ok

def part2117 : Tree := (.fork part2115 part2116)
theorem part2117_ok : walk 14760 16 part2117 = true :=
  join (m := 14760) (d := 16) part2115_ok part2116_ok

def part2122 : Tree := (.fork part2120 part2121)
theorem part2122_ok : walk 244136 18 part2122 = true :=
  join (m := 244136) (d := 18) part2120_ok part2121_ok

def part2123 : Tree := (.fork part2119 part2122)
theorem part2123_ok : walk 113064 17 part2123 = true :=
  join (m := 113064) (d := 17) part2119_ok part2122_ok

def part2124 : Tree := (.fork part2118 part2123)
theorem part2124_ok : walk 47528 16 part2124 = true :=
  join (m := 47528) (d := 16) part2118_ok part2123_ok

def part2125 : Tree := (.fork part2117 part2124)
theorem part2125_ok : walk 14760 15 part2125 = true :=
  join (m := 14760) (d := 15) part2117_ok part2124_ok

def part2128 : Tree := (.fork part2126 part2127)
theorem part2128_ok : walk 31144 15 part2128 = true :=
  join (m := 31144) (d := 15) part2126_ok part2127_ok

def part2129 : Tree := (.fork part2125 part2128)
theorem part2129_ok : walk 14760 14 part2129 = true :=
  join (m := 14760) (d := 14) part2125_ok part2128_ok

def part2130 : Tree := (.fork part2114 part2129)
theorem part2130_ok : walk 6568 13 part2130 = true :=
  join (m := 6568) (d := 13) part2114_ok part2129_ok

def part2131 : Tree := (.fork part2113 part2130)
theorem part2131_ok : walk 2472 12 part2131 = true :=
  join (m := 2472) (d := 12) part2113_ok part2130_ok

def part2132 : Tree := (.fork part2112 part2131)
theorem part2132_ok : walk 424 11 part2132 = true :=
  join (m := 424) (d := 11) part2112_ok part2131_ok

def part2137 : Tree := (.fork part2135 part2136)
theorem part2137_ok : walk 42408 16 part2137 = true :=
  join (m := 42408) (d := 16) part2135_ok part2136_ok

def part2138 : Tree := (.fork part2134 part2137)
theorem part2138_ok : walk 9640 15 part2138 = true :=
  join (m := 9640) (d := 15) part2134_ok part2137_ok

def part2140 : Tree := (.fork part2138 part2139)
theorem part2140_ok : walk 9640 14 part2140 = true :=
  join (m := 9640) (d := 14) part2138_ok part2139_ok

def part2141 : Tree := (.fork part2133 part2140)
theorem part2141_ok : walk 1448 13 part2141 = true :=
  join (m := 1448) (d := 13) part2133_ok part2140_ok

def part2146 : Tree := (.fork part2144 part2145)
theorem part2146_ok : walk 79272 17 part2146 = true :=
  join (m := 79272) (d := 17) part2144_ok part2145_ok

def part2147 : Tree := (.fork part2143 part2146)
theorem part2147_ok : walk 13736 16 part2147 = true :=
  join (m := 13736) (d := 16) part2143_ok part2146_ok

def part2151 : Tree := (.fork part2149 part2150)
theorem part2151_ok : walk 177576 18 part2151 = true :=
  join (m := 177576) (d := 18) part2149_ok part2150_ok

def part2152 : Tree := (.fork part2148 part2151)
theorem part2152_ok : walk 46504 17 part2152 = true :=
  join (m := 46504) (d := 17) part2148_ok part2151_ok

def part2156 : Tree := (.fork part2154 part2155)
theorem part2156_ok : walk 243112 18 part2156 = true :=
  join (m := 243112) (d := 18) part2154_ok part2155_ok

def part2157 : Tree := (.fork part2153 part2156)
theorem part2157_ok : walk 112040 17 part2157 = true :=
  join (m := 112040) (d := 17) part2153_ok part2156_ok

def part2158 : Tree := (.fork part2152 part2157)
theorem part2158_ok : walk 46504 16 part2158 = true :=
  join (m := 46504) (d := 16) part2152_ok part2157_ok

def part2159 : Tree := (.fork part2147 part2158)
theorem part2159_ok : walk 13736 15 part2159 = true :=
  join (m := 13736) (d := 15) part2147_ok part2158_ok

def part2163 : Tree := (.fork part2161 part2162)
theorem part2163_ok : walk 95656 17 part2163 = true :=
  join (m := 95656) (d := 17) part2161_ok part2162_ok

def part2164 : Tree := (.fork part2160 part2163)
theorem part2164_ok : walk 30120 16 part2164 = true :=
  join (m := 30120) (d := 16) part2160_ok part2163_ok

def part2168 : Tree := (.fork part2166 part2167)
theorem part2168_ok : walk 193960 18 part2168 = true :=
  join (m := 193960) (d := 18) part2166_ok part2167_ok

def part2169 : Tree := (.fork part2165 part2168)
theorem part2169_ok : walk 62888 17 part2169 = true :=
  join (m := 62888) (d := 17) part2165_ok part2168_ok

def part2173 : Tree := (.fork part2171 part2172)
theorem part2173_ok : walk 259496 18 part2173 = true :=
  join (m := 259496) (d := 18) part2171_ok part2172_ok

def part2174 : Tree := (.fork part2170 part2173)
theorem part2174_ok : walk 128424 17 part2174 = true :=
  join (m := 128424) (d := 17) part2170_ok part2173_ok

def part2175 : Tree := (.fork part2169 part2174)
theorem part2175_ok : walk 62888 16 part2175 = true :=
  join (m := 62888) (d := 16) part2169_ok part2174_ok

def part2176 : Tree := (.fork part2164 part2175)
theorem part2176_ok : walk 30120 15 part2176 = true :=
  join (m := 30120) (d := 15) part2164_ok part2175_ok

def part2177 : Tree := (.fork part2159 part2176)
theorem part2177_ok : walk 13736 14 part2177 = true :=
  join (m := 13736) (d := 14) part2159_ok part2176_ok

def part2178 : Tree := (.fork part2142 part2177)
theorem part2178_ok : walk 5544 13 part2178 = true :=
  join (m := 5544) (d := 13) part2142_ok part2177_ok

def part2179 : Tree := (.fork part2141 part2178)
theorem part2179_ok : walk 1448 12 part2179 = true :=
  join (m := 1448) (d := 12) part2141_ok part2178_ok

def part2186 : Tree := (.fork part2184 part2185)
theorem part2186_ok : walk 236968 18 part2186 = true :=
  join (m := 236968) (d := 18) part2184_ok part2185_ok

def part2187 : Tree := (.fork part2183 part2186)
theorem part2187_ok : walk 105896 17 part2187 = true :=
  join (m := 105896) (d := 17) part2183_ok part2186_ok

def part2188 : Tree := (.fork part2182 part2187)
theorem part2188_ok : walk 40360 16 part2188 = true :=
  join (m := 40360) (d := 16) part2182_ok part2187_ok

def part2189 : Tree := (.fork part2181 part2188)
theorem part2189_ok : walk 7592 15 part2189 = true :=
  join (m := 7592) (d := 15) part2181_ok part2188_ok

def part2193 : Tree := (.fork part2191 part2192)
theorem part2193_ok : walk 89512 17 part2193 = true :=
  join (m := 89512) (d := 17) part2191_ok part2192_ok

def part2194 : Tree := (.fork part2190 part2193)
theorem part2194_ok : walk 23976 16 part2194 = true :=
  join (m := 23976) (d := 16) part2190_ok part2193_ok

def part2198 : Tree := (.fork part2196 part2197)
theorem part2198_ok : walk 187816 18 part2198 = true :=
  join (m := 187816) (d := 18) part2196_ok part2197_ok

def part2199 : Tree := (.fork part2195 part2198)
theorem part2199_ok : walk 56744 17 part2199 = true :=
  join (m := 56744) (d := 17) part2195_ok part2198_ok

def part2203 : Tree := (.fork part2201 part2202)
theorem part2203_ok : walk 253352 18 part2203 = true :=
  join (m := 253352) (d := 18) part2201_ok part2202_ok

def part2204 : Tree := (.fork part2200 part2203)
theorem part2204_ok : walk 122280 17 part2204 = true :=
  join (m := 122280) (d := 17) part2200_ok part2203_ok

def part2205 : Tree := (.fork part2199 part2204)
theorem part2205_ok : walk 56744 16 part2205 = true :=
  join (m := 56744) (d := 16) part2199_ok part2204_ok

def part2206 : Tree := (.fork part2194 part2205)
theorem part2206_ok : walk 23976 15 part2206 = true :=
  join (m := 23976) (d := 15) part2194_ok part2205_ok

def part2207 : Tree := (.fork part2189 part2206)
theorem part2207_ok : walk 7592 14 part2207 = true :=
  join (m := 7592) (d := 14) part2189_ok part2206_ok

def part2210 : Tree := (.fork part2208 part2209)
theorem part2210_ok : walk 15784 16 part2210 = true :=
  join (m := 15784) (d := 16) part2208_ok part2209_ok

def part2215 : Tree := (.fork part2213 part2214)
theorem part2215_ok : walk 245160 18 part2215 = true :=
  join (m := 245160) (d := 18) part2213_ok part2214_ok

def part2216 : Tree := (.fork part2212 part2215)
theorem part2216_ok : walk 114088 17 part2216 = true :=
  join (m := 114088) (d := 17) part2212_ok part2215_ok

def part2217 : Tree := (.fork part2211 part2216)
theorem part2217_ok : walk 48552 16 part2217 = true :=
  join (m := 48552) (d := 16) part2211_ok part2216_ok

def part2218 : Tree := (.fork part2210 part2217)
theorem part2218_ok : walk 15784 15 part2218 = true :=
  join (m := 15784) (d := 15) part2210_ok part2217_ok

def part2221 : Tree := (.fork part2219 part2220)
theorem part2221_ok : walk 32168 15 part2221 = true :=
  join (m := 32168) (d := 15) part2219_ok part2220_ok

def part2222 : Tree := (.fork part2218 part2221)
theorem part2222_ok : walk 15784 14 part2222 = true :=
  join (m := 15784) (d := 14) part2218_ok part2221_ok

def part2223 : Tree := (.fork part2207 part2222)
theorem part2223_ok : walk 7592 13 part2223 = true :=
  join (m := 7592) (d := 13) part2207_ok part2222_ok

def part2224 : Tree := (.fork part2180 part2223)
theorem part2224_ok : walk 3496 12 part2224 = true :=
  join (m := 3496) (d := 12) part2180_ok part2223_ok

def part2225 : Tree := (.fork part2179 part2224)
theorem part2225_ok : walk 1448 11 part2225 = true :=
  join (m := 1448) (d := 11) part2179_ok part2224_ok

def part2226 : Tree := (.fork part2132 part2225)
theorem part2226_ok : walk 424 10 part2226 = true :=
  join (m := 424) (d := 10) part2132_ok part2225_ok

def part2233 : Tree := (.fork part2231 part2232)
theorem part2233_ok : walk 48040 16 part2233 = true :=
  join (m := 48040) (d := 16) part2231_ok part2232_ok

def part2234 : Tree := (.fork part2230 part2233)
theorem part2234_ok : walk 15272 15 part2234 = true :=
  join (m := 15272) (d := 15) part2230_ok part2233_ok

def part2239 : Tree := (.fork part2237 part2238)
theorem part2239_ok : walk 228264 18 part2239 = true :=
  join (m := 228264) (d := 18) part2237_ok part2238_ok

def part2240 : Tree := (.fork part2236 part2239)
theorem part2240_ok : walk 97192 17 part2240 = true :=
  join (m := 97192) (d := 17) part2236_ok part2239_ok

def part2241 : Tree := (.fork part2235 part2240)
theorem part2241_ok : walk 31656 16 part2241 = true :=
  join (m := 31656) (d := 16) part2235_ok part2240_ok

def part2243 : Tree := (.fork part2241 part2242)
theorem part2243_ok : walk 31656 15 part2243 = true :=
  join (m := 31656) (d := 15) part2241_ok part2242_ok

def part2244 : Tree := (.fork part2234 part2243)
theorem part2244_ok : walk 15272 14 part2244 = true :=
  join (m := 15272) (d := 14) part2234_ok part2243_ok

def part2245 : Tree := (.fork part2229 part2244)
theorem part2245_ok : walk 7080 13 part2245 = true :=
  join (m := 7080) (d := 13) part2229_ok part2244_ok

def part2246 : Tree := (.fork part2228 part2245)
theorem part2246_ok : walk 2984 12 part2246 = true :=
  join (m := 2984) (d := 12) part2228_ok part2245_ok

def part2247 : Tree := (.fork part2227 part2246)
theorem part2247_ok : walk 936 11 part2247 = true :=
  join (m := 936) (d := 11) part2227_ok part2246_ok

def part2254 : Tree := (.fork part2252 part2253)
theorem part2254_ok : walk 178088 18 part2254 = true :=
  join (m := 178088) (d := 18) part2252_ok part2253_ok

def part2255 : Tree := (.fork part2251 part2254)
theorem part2255_ok : walk 47016 17 part2255 = true :=
  join (m := 47016) (d := 17) part2251_ok part2254_ok

def part2259 : Tree := (.fork part2257 part2258)
theorem part2259_ok : walk 243624 18 part2259 = true :=
  join (m := 243624) (d := 18) part2257_ok part2258_ok

def part2260 : Tree := (.fork part2256 part2259)
theorem part2260_ok : walk 112552 17 part2260 = true :=
  join (m := 112552) (d := 17) part2256_ok part2259_ok

def part2261 : Tree := (.fork part2255 part2260)
theorem part2261_ok : walk 47016 16 part2261 = true :=
  join (m := 47016) (d := 16) part2255_ok part2260_ok

def part2262 : Tree := (.fork part2250 part2261)
theorem part2262_ok : walk 14248 15 part2262 = true :=
  join (m := 14248) (d := 15) part2250_ok part2261_ok

def part2267 : Tree := (.fork part2265 part2266)
theorem part2267_ok : walk 227240 18 part2267 = true :=
  join (m := 227240) (d := 18) part2265_ok part2266_ok

def part2268 : Tree := (.fork part2264 part2267)
theorem part2268_ok : walk 96168 17 part2268 = true :=
  join (m := 96168) (d := 17) part2264_ok part2267_ok

def part2269 : Tree := (.fork part2263 part2268)
theorem part2269_ok : walk 30632 16 part2269 = true :=
  join (m := 30632) (d := 16) part2263_ok part2268_ok

def part2273 : Tree := (.fork part2271 part2272)
theorem part2273_ok : walk 194472 18 part2273 = true :=
  join (m := 194472) (d := 18) part2271_ok part2272_ok

def part2274 : Tree := (.fork part2270 part2273)
theorem part2274_ok : walk 63400 17 part2274 = true :=
  join (m := 63400) (d := 17) part2270_ok part2273_ok

def part2278 : Tree := (.fork part2276 part2277)
theorem part2278_ok : walk 260008 18 part2278 = true :=
  join (m := 260008) (d := 18) part2276_ok part2277_ok

def part2279 : Tree := (.fork part2275 part2278)
theorem part2279_ok : walk 128936 17 part2279 = true :=
  join (m := 128936) (d := 17) part2275_ok part2278_ok

def part2280 : Tree := (.fork part2274 part2279)
theorem part2280_ok : walk 63400 16 part2280 = true :=
  join (m := 63400) (d := 16) part2274_ok part2279_ok

def part2281 : Tree := (.fork part2269 part2280)
theorem part2281_ok : walk 30632 15 part2281 = true :=
  join (m := 30632) (d := 15) part2269_ok part2280_ok

def part2282 : Tree := (.fork part2262 part2281)
theorem part2282_ok : walk 14248 14 part2282 = true :=
  join (m := 14248) (d := 14) part2262_ok part2281_ok

def part2283 : Tree := (.fork part2249 part2282)
theorem part2283_ok : walk 6056 13 part2283 = true :=
  join (m := 6056) (d := 13) part2249_ok part2282_ok

def part2284 : Tree := (.fork part2248 part2283)
theorem part2284_ok : walk 1960 12 part2284 = true :=
  join (m := 1960) (d := 12) part2248_ok part2283_ok

def part2290 : Tree := (.fork part2288 part2289)
theorem part2290_ok : walk 90024 18 part2290 = true :=
  join (m := 90024) (d := 18) part2288_ok part2289_ok

def part2292 : Tree := (.fork part2290 part2291)
theorem part2292_ok : walk 90024 17 part2292 = true :=
  join (m := 90024) (d := 17) part2290_ok part2291_ok

def part2293 : Tree := (.fork part2287 part2292)
theorem part2293_ok : walk 24488 16 part2293 = true :=
  join (m := 24488) (d := 16) part2287_ok part2292_ok

def part2297 : Tree := (.fork part2295 part2296)
theorem part2297_ok : walk 188328 18 part2297 = true :=
  join (m := 188328) (d := 18) part2295_ok part2296_ok

def part2298 : Tree := (.fork part2294 part2297)
theorem part2298_ok : walk 57256 17 part2298 = true :=
  join (m := 57256) (d := 17) part2294_ok part2297_ok

def part2302 : Tree := (.fork part2300 part2301)
theorem part2302_ok : walk 253864 18 part2302 = true :=
  join (m := 253864) (d := 18) part2300_ok part2301_ok

def part2303 : Tree := (.fork part2299 part2302)
theorem part2303_ok : walk 122792 17 part2303 = true :=
  join (m := 122792) (d := 17) part2299_ok part2302_ok

def part2304 : Tree := (.fork part2298 part2303)
theorem part2304_ok : walk 57256 16 part2304 = true :=
  join (m := 57256) (d := 16) part2298_ok part2303_ok

def part2305 : Tree := (.fork part2293 part2304)
theorem part2305_ok : walk 24488 15 part2305 = true :=
  join (m := 24488) (d := 15) part2293_ok part2304_ok

def part2306 : Tree := (.fork part2286 part2305)
theorem part2306_ok : walk 8104 14 part2306 = true :=
  join (m := 8104) (d := 14) part2286_ok part2305_ok

def part2310 : Tree := (.fork part2308 part2309)
theorem part2310_ok : walk 147368 18 part2310 = true :=
  join (m := 147368) (d := 18) part2308_ok part2309_ok

def part2311 : Tree := (.fork part2307 part2310)
theorem part2311_ok : walk 16296 17 part2311 = true :=
  join (m := 16296) (d := 17) part2307_ok part2310_ok

def part2315 : Tree := (.fork part2313 part2314)
theorem part2315_ok : walk 212904 18 part2315 = true :=
  join (m := 212904) (d := 18) part2313_ok part2314_ok

def part2316 : Tree := (.fork part2312 part2315)
theorem part2316_ok : walk 81832 17 part2316 = true :=
  join (m := 81832) (d := 17) part2312_ok part2315_ok

def part2317 : Tree := (.fork part2311 part2316)
theorem part2317_ok : walk 16296 16 part2317 = true :=
  join (m := 16296) (d := 16) part2311_ok part2316_ok

def part2322 : Tree := (.fork part2320 part2321)
theorem part2322_ok : walk 245672 18 part2322 = true :=
  join (m := 245672) (d := 18) part2320_ok part2321_ok

def part2323 : Tree := (.fork part2319 part2322)
theorem part2323_ok : walk 114600 17 part2323 = true :=
  join (m := 114600) (d := 17) part2319_ok part2322_ok

def part2324 : Tree := (.fork part2318 part2323)
theorem part2324_ok : walk 49064 16 part2324 = true :=
  join (m := 49064) (d := 16) part2318_ok part2323_ok

def part2325 : Tree := (.fork part2317 part2324)
theorem part2325_ok : walk 16296 15 part2325 = true :=
  join (m := 16296) (d := 15) part2317_ok part2324_ok

def part2330 : Tree := (.fork part2328 part2329)
theorem part2330_ok : walk 229288 18 part2330 = true :=
  join (m := 229288) (d := 18) part2328_ok part2329_ok

def part2331 : Tree := (.fork part2327 part2330)
theorem part2331_ok : walk 98216 17 part2331 = true :=
  join (m := 98216) (d := 17) part2327_ok part2330_ok

def part2332 : Tree := (.fork part2326 part2331)
theorem part2332_ok : walk 32680 16 part2332 = true :=
  join (m := 32680) (d := 16) part2326_ok part2331_ok

def part2334 : Tree := (.fork part2332 part2333)
theorem part2334_ok : walk 32680 15 part2334 = true :=
  join (m := 32680) (d := 15) part2332_ok part2333_ok

def part2335 : Tree := (.fork part2325 part2334)
theorem part2335_ok : walk 16296 14 part2335 = true :=
  join (m := 16296) (d := 14) part2325_ok part2334_ok

def part2336 : Tree := (.fork part2306 part2335)
theorem part2336_ok : walk 8104 13 part2336 = true :=
  join (m := 8104) (d := 13) part2306_ok part2335_ok

def part2337 : Tree := (.fork part2285 part2336)
theorem part2337_ok : walk 4008 12 part2337 = true :=
  join (m := 4008) (d := 12) part2285_ok part2336_ok

def part2338 : Tree := (.fork part2284 part2337)
theorem part2338_ok : walk 1960 11 part2338 = true :=
  join (m := 1960) (d := 11) part2284_ok part2337_ok

def part2339 : Tree := (.fork part2247 part2338)
theorem part2339_ok : walk 936 10 part2339 = true :=
  join (m := 936) (d := 10) part2247_ok part2338_ok

def part2340 : Tree := (.fork part2226 part2339)
theorem part2340_ok : walk 424 9 part2340 = true :=
  join (m := 424) (d := 9) part2226_ok part2339_ok

def part2341 : Tree := (.fork part2111 part2340)
theorem part2341_ok : walk 168 8 part2341 = true :=
  join (m := 168) (d := 8) part2111_ok part2340_ok

def part2342 : Tree := (.fork part2110 part2341)
theorem part2342_ok : walk 40 7 part2342 = true :=
  join (m := 40) (d := 7) part2110_ok part2341_ok

def part2352 : Tree := (.fork part2350 part2351)
theorem part2352_ok : walk 96744 17 part2352 = true :=
  join (m := 96744) (d := 17) part2350_ok part2351_ok

def part2353 : Tree := (.fork part2349 part2352)
theorem part2353_ok : walk 31208 16 part2353 = true :=
  join (m := 31208) (d := 16) part2349_ok part2352_ok

def part2357 : Tree := (.fork part2355 part2356)
theorem part2357_ok : walk 129512 17 part2357 = true :=
  join (m := 129512) (d := 17) part2355_ok part2356_ok

def part2358 : Tree := (.fork part2354 part2357)
theorem part2358_ok : walk 63976 16 part2358 = true :=
  join (m := 63976) (d := 16) part2354_ok part2357_ok

def part2359 : Tree := (.fork part2353 part2358)
theorem part2359_ok : walk 31208 15 part2359 = true :=
  join (m := 31208) (d := 15) part2353_ok part2358_ok

def part2360 : Tree := (.fork part2348 part2359)
theorem part2360_ok : walk 14824 14 part2360 = true :=
  join (m := 14824) (d := 14) part2348_ok part2359_ok

def part2361 : Tree := (.fork part2347 part2360)
theorem part2361_ok : walk 6632 13 part2361 = true :=
  join (m := 6632) (d := 13) part2347_ok part2360_ok

def part2362 : Tree := (.fork part2346 part2361)
theorem part2362_ok : walk 2536 12 part2362 = true :=
  join (m := 2536) (d := 12) part2346_ok part2361_ok

def part2363 : Tree := (.fork part2345 part2362)
theorem part2363_ok : walk 488 11 part2363 = true :=
  join (m := 488) (d := 11) part2345_ok part2362_ok

def part2370 : Tree := (.fork part2368 part2369)
theorem part2370_ok : walk 112104 17 part2370 = true :=
  join (m := 112104) (d := 17) part2368_ok part2369_ok

def part2371 : Tree := (.fork part2367 part2370)
theorem part2371_ok : walk 46568 16 part2371 = true :=
  join (m := 46568) (d := 16) part2367_ok part2370_ok

def part2372 : Tree := (.fork part2366 part2371)
theorem part2372_ok : walk 13800 15 part2372 = true :=
  join (m := 13800) (d := 15) part2366_ok part2371_ok

def part2376 : Tree := (.fork part2374 part2375)
theorem part2376_ok : walk 62952 17 part2376 = true :=
  join (m := 62952) (d := 17) part2374_ok part2375_ok

def part2379 : Tree := (.fork part2377 part2378)
theorem part2379_ok : walk 128488 18 part2379 = true :=
  join (m := 128488) (d := 18) part2377_ok part2378_ok

def part2382 : Tree := (.fork part2380 part2381)
theorem part2382_ok : walk 259560 18 part2382 = true :=
  join (m := 259560) (d := 18) part2380_ok part2381_ok

def part2383 : Tree := (.fork part2379 part2382)
theorem part2383_ok : walk 128488 17 part2383 = true :=
  join (m := 128488) (d := 17) part2379_ok part2382_ok

def part2384 : Tree := (.fork part2376 part2383)
theorem part2384_ok : walk 62952 16 part2384 = true :=
  join (m := 62952) (d := 16) part2376_ok part2383_ok

def part2385 : Tree := (.fork part2373 part2384)
theorem part2385_ok : walk 30184 15 part2385 = true :=
  join (m := 30184) (d := 15) part2373_ok part2384_ok

def part2386 : Tree := (.fork part2372 part2385)
theorem part2386_ok : walk 13800 14 part2386 = true :=
  join (m := 13800) (d := 14) part2372_ok part2385_ok

def part2387 : Tree := (.fork part2365 part2386)
theorem part2387_ok : walk 5608 13 part2387 = true :=
  join (m := 5608) (d := 13) part2365_ok part2386_ok

def part2388 : Tree := (.fork part2364 part2387)
theorem part2388_ok : walk 1512 12 part2388 = true :=
  join (m := 1512) (d := 12) part2364_ok part2387_ok

def part2392 : Tree := (.fork part2390 part2391)
theorem part2392_ok : walk 11752 16 part2392 = true :=
  join (m := 11752) (d := 16) part2390_ok part2391_ok

def part2395 : Tree := (.fork part2393 part2394)
theorem part2395_ok : walk 44520 17 part2395 = true :=
  join (m := 44520) (d := 17) part2393_ok part2394_ok

def part2398 : Tree := (.fork part2396 part2397)
theorem part2398_ok : walk 110056 17 part2398 = true :=
  join (m := 110056) (d := 17) part2396_ok part2397_ok

def part2399 : Tree := (.fork part2395 part2398)
theorem part2399_ok : walk 44520 16 part2399 = true :=
  join (m := 44520) (d := 16) part2395_ok part2398_ok

def part2400 : Tree := (.fork part2392 part2399)
theorem part2400_ok : walk 11752 15 part2400 = true :=
  join (m := 11752) (d := 15) part2392_ok part2399_ok

def part2403 : Tree := (.fork part2401 part2402)
theorem part2403_ok : walk 28136 17 part2403 = true :=
  join (m := 28136) (d := 17) part2401_ok part2402_ok

def part2406 : Tree := (.fork part2404 part2405)
theorem part2406_ok : walk 93672 17 part2406 = true :=
  join (m := 93672) (d := 17) part2404_ok part2405_ok

def part2407 : Tree := (.fork part2403 part2406)
theorem part2407_ok : walk 28136 16 part2407 = true :=
  join (m := 28136) (d := 16) part2403_ok part2406_ok

def part2411 : Tree := (.fork part2409 part2410)
theorem part2411_ok : walk 191976 18 part2411 = true :=
  join (m := 191976) (d := 18) part2409_ok part2410_ok

def part2412 : Tree := (.fork part2408 part2411)
theorem part2412_ok : walk 60904 17 part2412 = true :=
  join (m := 60904) (d := 17) part2408_ok part2411_ok

def part2416 : Tree := (.fork part2414 part2415)
theorem part2416_ok : walk 257512 18 part2416 = true :=
  join (m := 257512) (d := 18) part2414_ok part2415_ok

def part2417 : Tree := (.fork part2413 part2416)
theorem part2417_ok : walk 126440 17 part2417 = true :=
  join (m := 126440) (d := 17) part2413_ok part2416_ok

def part2418 : Tree := (.fork part2412 part2417)
theorem part2418_ok : walk 60904 16 part2418 = true :=
  join (m := 60904) (d := 16) part2412_ok part2417_ok

def part2419 : Tree := (.fork part2407 part2418)
theorem part2419_ok : walk 28136 15 part2419 = true :=
  join (m := 28136) (d := 15) part2407_ok part2418_ok

def part2420 : Tree := (.fork part2400 part2419)
theorem part2420_ok : walk 11752 14 part2420 = true :=
  join (m := 11752) (d := 14) part2400_ok part2419_ok

def part2421 : Tree := (.fork part2389 part2420)
theorem part2421_ok : walk 3560 13 part2421 = true :=
  join (m := 3560) (d := 13) part2389_ok part2420_ok

def part2426 : Tree := (.fork part2424 part2425)
theorem part2426_ok : walk 32232 17 part2426 = true :=
  join (m := 32232) (d := 17) part2424_ok part2425_ok

def part2429 : Tree := (.fork part2427 part2428)
theorem part2429_ok : walk 97768 17 part2429 = true :=
  join (m := 97768) (d := 17) part2427_ok part2428_ok

def part2430 : Tree := (.fork part2426 part2429)
theorem part2430_ok : walk 32232 16 part2430 = true :=
  join (m := 32232) (d := 16) part2426_ok part2429_ok

def part2433 : Tree := (.fork part2431 part2432)
theorem part2433_ok : walk 65000 17 part2433 = true :=
  join (m := 65000) (d := 17) part2431_ok part2432_ok

def part2436 : Tree := (.fork part2434 part2435)
theorem part2436_ok : walk 130536 17 part2436 = true :=
  join (m := 130536) (d := 17) part2434_ok part2435_ok

def part2437 : Tree := (.fork part2433 part2436)
theorem part2437_ok : walk 65000 16 part2437 = true :=
  join (m := 65000) (d := 16) part2433_ok part2436_ok

def part2438 : Tree := (.fork part2430 part2437)
theorem part2438_ok : walk 32232 15 part2438 = true :=
  join (m := 32232) (d := 15) part2430_ok part2437_ok

def part2439 : Tree := (.fork part2423 part2438)
theorem part2439_ok : walk 15848 14 part2439 = true :=
  join (m := 15848) (d := 14) part2423_ok part2438_ok

def part2440 : Tree := (.fork part2422 part2439)
theorem part2440_ok : walk 7656 13 part2440 = true :=
  join (m := 7656) (d := 13) part2422_ok part2439_ok

def part2441 : Tree := (.fork part2421 part2440)
theorem part2441_ok : walk 3560 12 part2441 = true :=
  join (m := 3560) (d := 12) part2421_ok part2440_ok

def part2442 : Tree := (.fork part2388 part2441)
theorem part2442_ok : walk 1512 11 part2442 = true :=
  join (m := 1512) (d := 11) part2388_ok part2441_ok

def part2443 : Tree := (.fork part2363 part2442)
theorem part2443_ok : walk 488 10 part2443 = true :=
  join (m := 488) (d := 10) part2363_ok part2442_ok

def part2452 : Tree := (.fork part2450 part2451)
theorem part2452_ok : walk 130024 17 part2452 = true :=
  join (m := 130024) (d := 17) part2450_ok part2451_ok

def part2453 : Tree := (.fork part2449 part2452)
theorem part2453_ok : walk 64488 16 part2453 = true :=
  join (m := 64488) (d := 16) part2449_ok part2452_ok

def part2454 : Tree := (.fork part2448 part2453)
theorem part2454_ok : walk 31720 15 part2454 = true :=
  join (m := 31720) (d := 15) part2448_ok part2453_ok

def part2455 : Tree := (.fork part2447 part2454)
theorem part2455_ok : walk 15336 14 part2455 = true :=
  join (m := 15336) (d := 14) part2447_ok part2454_ok

def part2456 : Tree := (.fork part2446 part2455)
theorem part2456_ok : walk 7144 13 part2456 = true :=
  join (m := 7144) (d := 13) part2446_ok part2455_ok

def part2457 : Tree := (.fork part2445 part2456)
theorem part2457_ok : walk 3048 12 part2457 = true :=
  join (m := 3048) (d := 12) part2445_ok part2456_ok

def part2458 : Tree := (.fork part2444 part2457)
theorem part2458_ok : walk 1000 11 part2458 = true :=
  join (m := 1000) (d := 11) part2444_ok part2457_ok

def part2466 : Tree := (.fork part2464 part2465)
theorem part2466_ok : walk 129000 18 part2466 = true :=
  join (m := 129000) (d := 18) part2464_ok part2465_ok

def part2468 : Tree := (.fork part2466 part2467)
theorem part2468_ok : walk 129000 17 part2468 = true :=
  join (m := 129000) (d := 17) part2466_ok part2467_ok

def part2469 : Tree := (.fork part2463 part2468)
theorem part2469_ok : walk 63464 16 part2469 = true :=
  join (m := 63464) (d := 16) part2463_ok part2468_ok

def part2470 : Tree := (.fork part2462 part2469)
theorem part2470_ok : walk 30696 15 part2470 = true :=
  join (m := 30696) (d := 15) part2462_ok part2469_ok

def part2471 : Tree := (.fork part2461 part2470)
theorem part2471_ok : walk 14312 14 part2471 = true :=
  join (m := 14312) (d := 14) part2461_ok part2470_ok

def part2472 : Tree := (.fork part2460 part2471)
theorem part2472_ok : walk 6120 13 part2472 = true :=
  join (m := 6120) (d := 13) part2460_ok part2471_ok

def part2473 : Tree := (.fork part2459 part2472)
theorem part2473_ok : walk 2024 12 part2473 = true :=
  join (m := 2024) (d := 12) part2459_ok part2472_ok

def part2477 : Tree := (.fork part2475 part2476)
theorem part2477_ok : walk 12264 16 part2477 = true :=
  join (m := 12264) (d := 16) part2475_ok part2476_ok

def part2480 : Tree := (.fork part2478 part2479)
theorem part2480_ok : walk 45032 17 part2480 = true :=
  join (m := 45032) (d := 17) part2478_ok part2479_ok

def part2483 : Tree := (.fork part2481 part2482)
theorem part2483_ok : walk 110568 17 part2483 = true :=
  join (m := 110568) (d := 17) part2481_ok part2482_ok

def part2484 : Tree := (.fork part2480 part2483)
theorem part2484_ok : walk 45032 16 part2484 = true :=
  join (m := 45032) (d := 16) part2480_ok part2483_ok

def part2485 : Tree := (.fork part2477 part2484)
theorem part2485_ok : walk 12264 15 part2485 = true :=
  join (m := 12264) (d := 15) part2477_ok part2484_ok

def part2488 : Tree := (.fork part2486 part2487)
theorem part2488_ok : walk 28648 17 part2488 = true :=
  join (m := 28648) (d := 17) part2486_ok part2487_ok

def part2492 : Tree := (.fork part2490 part2491)
theorem part2492_ok : walk 225256 18 part2492 = true :=
  join (m := 225256) (d := 18) part2490_ok part2491_ok

def part2493 : Tree := (.fork part2489 part2492)
theorem part2493_ok : walk 94184 17 part2493 = true :=
  join (m := 94184) (d := 17) part2489_ok part2492_ok

def part2494 : Tree := (.fork part2488 part2493)
theorem part2494_ok : walk 28648 16 part2494 = true :=
  join (m := 28648) (d := 16) part2488_ok part2493_ok

def part2498 : Tree := (.fork part2496 part2497)
theorem part2498_ok : walk 192488 18 part2498 = true :=
  join (m := 192488) (d := 18) part2496_ok part2497_ok

def part2499 : Tree := (.fork part2495 part2498)
theorem part2499_ok : walk 61416 17 part2499 = true :=
  join (m := 61416) (d := 17) part2495_ok part2498_ok

def part2503 : Tree := (.fork part2501 part2502)
theorem part2503_ok : walk 258024 18 part2503 = true :=
  join (m := 258024) (d := 18) part2501_ok part2502_ok

def part2504 : Tree := (.fork part2500 part2503)
theorem part2504_ok : walk 126952 17 part2504 = true :=
  join (m := 126952) (d := 17) part2500_ok part2503_ok

def part2505 : Tree := (.fork part2499 part2504)
theorem part2505_ok : walk 61416 16 part2505 = true :=
  join (m := 61416) (d := 16) part2499_ok part2504_ok

def part2506 : Tree := (.fork part2494 part2505)
theorem part2506_ok : walk 28648 15 part2506 = true :=
  join (m := 28648) (d := 15) part2494_ok part2505_ok

def part2507 : Tree := (.fork part2485 part2506)
theorem part2507_ok : walk 12264 14 part2507 = true :=
  join (m := 12264) (d := 14) part2485_ok part2506_ok

def part2508 : Tree := (.fork part2474 part2507)
theorem part2508_ok : walk 4072 13 part2508 = true :=
  join (m := 4072) (d := 13) part2474_ok part2507_ok

def part2514 : Tree := (.fork part2512 part2513)
theorem part2514_ok : walk 98280 17 part2514 = true :=
  join (m := 98280) (d := 17) part2512_ok part2513_ok

def part2515 : Tree := (.fork part2511 part2514)
theorem part2515_ok : walk 32744 16 part2515 = true :=
  join (m := 32744) (d := 16) part2511_ok part2514_ok

def part2518 : Tree := (.fork part2516 part2517)
theorem part2518_ok : walk 65512 17 part2518 = true :=
  join (m := 65512) (d := 17) part2516_ok part2517_ok

def part2521 : Tree := (.fork part2519 part2520)
theorem part2521_ok : walk 131048 17 part2521 = true :=
  join (m := 131048) (d := 17) part2519_ok part2520_ok

def part2522 : Tree := (.fork part2518 part2521)
theorem part2522_ok : walk 65512 16 part2522 = true :=
  join (m := 65512) (d := 16) part2518_ok part2521_ok

def part2523 : Tree := (.fork part2515 part2522)
theorem part2523_ok : walk 32744 15 part2523 = true :=
  join (m := 32744) (d := 15) part2515_ok part2522_ok

def part2524 : Tree := (.fork part2510 part2523)
theorem part2524_ok : walk 16360 14 part2524 = true :=
  join (m := 16360) (d := 14) part2510_ok part2523_ok

def part2525 : Tree := (.fork part2509 part2524)
theorem part2525_ok : walk 8168 13 part2525 = true :=
  join (m := 8168) (d := 13) part2509_ok part2524_ok

def part2526 : Tree := (.fork part2508 part2525)
theorem part2526_ok : walk 4072 12 part2526 = true :=
  join (m := 4072) (d := 12) part2508_ok part2525_ok

def part2527 : Tree := (.fork part2473 part2526)
theorem part2527_ok : walk 2024 11 part2527 = true :=
  join (m := 2024) (d := 11) part2473_ok part2526_ok

def part2528 : Tree := (.fork part2458 part2527)
theorem part2528_ok : walk 1000 10 part2528 = true :=
  join (m := 1000) (d := 10) part2458_ok part2527_ok

def part2529 : Tree := (.fork part2443 part2528)
theorem part2529_ok : walk 488 9 part2529 = true :=
  join (m := 488) (d := 9) part2443_ok part2528_ok

def part2530 : Tree := (.fork part2344 part2529)
theorem part2530_ok : walk 232 8 part2530 = true :=
  join (m := 232) (d := 8) part2344_ok part2529_ok

def part2531 : Tree := (.fork part2343 part2530)
theorem part2531_ok : walk 104 7 part2531 = true :=
  join (m := 104) (d := 7) part2343_ok part2530_ok

def part2532 : Tree := (.fork part2342 part2531)
theorem part2532_ok : walk 40 6 part2532 = true :=
  join (m := 40) (d := 6) part2342_ok part2531_ok

def part2533 : Tree := (.fork part2109 part2532)
theorem part2533_ok : walk 8 5 part2533 = true :=
  join (m := 8) (d := 5) part2109_ok part2532_ok

def part2541 : Tree := (.fork part2539 part2540)
theorem part2541_ok : walk 11448 15 part2541 = true :=
  join (m := 11448) (d := 15) part2539_ok part2540_ok

def part2543 : Tree := (.fork part2541 part2542)
theorem part2543_ok : walk 11448 14 part2543 = true :=
  join (m := 11448) (d := 14) part2541_ok part2542_ok

def part2544 : Tree := (.fork part2538 part2543)
theorem part2544_ok : walk 3256 13 part2544 = true :=
  join (m := 3256) (d := 13) part2538_ok part2543_ok

def part2546 : Tree := (.fork part2544 part2545)
theorem part2546_ok : walk 3256 12 part2546 = true :=
  join (m := 3256) (d := 12) part2544_ok part2545_ok

def part2547 : Tree := (.fork part2537 part2546)
theorem part2547_ok : walk 1208 11 part2547 = true :=
  join (m := 1208) (d := 11) part2537_ok part2546_ok

def part2548 : Tree := (.fork part2536 part2547)
theorem part2548_ok : walk 184 10 part2548 = true :=
  join (m := 184) (d := 10) part2536_ok part2547_ok

def part2555 : Tree := (.fork part2553 part2554)
theorem part2555_ok : walk 28344 16 part2555 = true :=
  join (m := 28344) (d := 16) part2553_ok part2554_ok

def part2558 : Tree := (.fork part2556 part2557)
theorem part2558_ok : walk 61112 16 part2558 = true :=
  join (m := 61112) (d := 16) part2556_ok part2557_ok

def part2559 : Tree := (.fork part2555 part2558)
theorem part2559_ok : walk 28344 15 part2559 = true :=
  join (m := 28344) (d := 15) part2555_ok part2558_ok

def part2560 : Tree := (.fork part2552 part2559)
theorem part2560_ok : walk 11960 14 part2560 = true :=
  join (m := 11960) (d := 14) part2552_ok part2559_ok

def part2561 : Tree := (.fork part2551 part2560)
theorem part2561_ok : walk 3768 13 part2561 = true :=
  join (m := 3768) (d := 13) part2551_ok part2560_ok

def part2567 : Tree := (.fork part2565 part2566)
theorem part2567_ok : walk 97976 17 part2567 = true :=
  join (m := 97976) (d := 17) part2565_ok part2566_ok

def part2568 : Tree := (.fork part2564 part2567)
theorem part2568_ok : walk 32440 16 part2568 = true :=
  join (m := 32440) (d := 16) part2564_ok part2567_ok

def part2571 : Tree := (.fork part2569 part2570)
theorem part2571_ok : walk 65208 17 part2571 = true :=
  join (m := 65208) (d := 17) part2569_ok part2570_ok

def part2574 : Tree := (.fork part2572 part2573)
theorem part2574_ok : walk 130744 17 part2574 = true :=
  join (m := 130744) (d := 17) part2572_ok part2573_ok

def part2575 : Tree := (.fork part2571 part2574)
theorem part2575_ok : walk 65208 16 part2575 = true :=
  join (m := 65208) (d := 16) part2571_ok part2574_ok

def part2576 : Tree := (.fork part2568 part2575)
theorem part2576_ok : walk 32440 15 part2576 = true :=
  join (m := 32440) (d := 15) part2568_ok part2575_ok

def part2577 : Tree := (.fork part2563 part2576)
theorem part2577_ok : walk 16056 14 part2577 = true :=
  join (m := 16056) (d := 14) part2563_ok part2576_ok

def part2578 : Tree := (.fork part2562 part2577)
theorem part2578_ok : walk 7864 13 part2578 = true :=
  join (m := 7864) (d := 13) part2562_ok part2577_ok

def part2579 : Tree := (.fork part2561 part2578)
theorem part2579_ok : walk 3768 12 part2579 = true :=
  join (m := 3768) (d := 12) part2561_ok part2578_ok

def part2580 : Tree := (.fork part2550 part2579)
theorem part2580_ok : walk 1720 11 part2580 = true :=
  join (m := 1720) (d := 11) part2550_ok part2579_ok

def part2581 : Tree := (.fork part2549 part2580)
theorem part2581_ok : walk 696 10 part2581 = true :=
  join (m := 696) (d := 10) part2549_ok part2580_ok

def part2582 : Tree := (.fork part2548 part2581)
theorem part2582_ok : walk 184 9 part2582 = true :=
  join (m := 184) (d := 9) part2548_ok part2581_ok

def part2591 : Tree := (.fork part2589 part2590)
theorem part2591_ok : walk 61368 16 part2591 = true :=
  join (m := 61368) (d := 16) part2589_ok part2590_ok

def part2592 : Tree := (.fork part2588 part2591)
theorem part2592_ok : walk 28600 15 part2592 = true :=
  join (m := 28600) (d := 15) part2588_ok part2591_ok

def part2593 : Tree := (.fork part2587 part2592)
theorem part2593_ok : walk 12216 14 part2593 = true :=
  join (m := 12216) (d := 14) part2587_ok part2592_ok

def part2594 : Tree := (.fork part2586 part2593)
theorem part2594_ok : walk 4024 13 part2594 = true :=
  join (m := 4024) (d := 13) part2586_ok part2593_ok

def part2599 : Tree := (.fork part2597 part2598)
theorem part2599_ok : walk 49080 17 part2599 = true :=
  join (m := 49080) (d := 17) part2597_ok part2598_ok

def part2602 : Tree := (.fork part2600 part2601)
theorem part2602_ok : walk 114616 17 part2602 = true :=
  join (m := 114616) (d := 17) part2600_ok part2601_ok

def part2603 : Tree := (.fork part2599 part2602)
theorem part2603_ok : walk 49080 16 part2603 = true :=
  join (m := 49080) (d := 16) part2599_ok part2602_ok

def part2604 : Tree := (.fork part2596 part2603)
theorem part2604_ok : walk 16312 15 part2604 = true :=
  join (m := 16312) (d := 15) part2596_ok part2603_ok

def part2608 : Tree := (.fork part2606 part2607)
theorem part2608_ok : walk 65464 17 part2608 = true :=
  join (m := 65464) (d := 17) part2606_ok part2607_ok

def part2611 : Tree := (.fork part2609 part2610)
theorem part2611_ok : walk 131000 17 part2611 = true :=
  join (m := 131000) (d := 17) part2609_ok part2610_ok

def part2612 : Tree := (.fork part2608 part2611)
theorem part2612_ok : walk 65464 16 part2612 = true :=
  join (m := 65464) (d := 16) part2608_ok part2611_ok

def part2613 : Tree := (.fork part2605 part2612)
theorem part2613_ok : walk 32696 15 part2613 = true :=
  join (m := 32696) (d := 15) part2605_ok part2612_ok

def part2614 : Tree := (.fork part2604 part2613)
theorem part2614_ok : walk 16312 14 part2614 = true :=
  join (m := 16312) (d := 14) part2604_ok part2613_ok

def part2615 : Tree := (.fork part2595 part2614)
theorem part2615_ok : walk 8120 13 part2615 = true :=
  join (m := 8120) (d := 13) part2595_ok part2614_ok

def part2616 : Tree := (.fork part2594 part2615)
theorem part2616_ok : walk 4024 12 part2616 = true :=
  join (m := 4024) (d := 12) part2594_ok part2615_ok

def part2617 : Tree := (.fork part2585 part2616)
theorem part2617_ok : walk 1976 11 part2617 = true :=
  join (m := 1976) (d := 11) part2585_ok part2616_ok

def part2618 : Tree := (.fork part2584 part2617)
theorem part2618_ok : walk 952 10 part2618 = true :=
  join (m := 952) (d := 10) part2584_ok part2617_ok

def part2619 : Tree := (.fork part2583 part2618)
theorem part2619_ok : walk 440 9 part2619 = true :=
  join (m := 440) (d := 9) part2583_ok part2618_ok

def part2620 : Tree := (.fork part2582 part2619)
theorem part2620_ok : walk 184 8 part2620 = true :=
  join (m := 184) (d := 8) part2582_ok part2619_ok

def part2621 : Tree := (.fork part2535 part2620)
theorem part2621_ok : walk 56 7 part2621 = true :=
  join (m := 56) (d := 7) part2535_ok part2620_ok

def part2633 : Tree := (.fork part2631 part2632)
theorem part2633_ok : walk 65528 17 part2633 = true :=
  join (m := 65528) (d := 17) part2631_ok part2632_ok

def part2636 : Tree := (.fork part2634 part2635)
theorem part2636_ok : walk 131064 17 part2636 = true :=
  join (m := 131064) (d := 17) part2634_ok part2635_ok

def part2637 : Tree := (.fork part2633 part2636)
theorem part2637_ok : walk 65528 16 part2637 = true :=
  join (m := 65528) (d := 16) part2633_ok part2636_ok

def part2638 : Tree := (.fork part2630 part2637)
theorem part2638_ok : walk 32760 15 part2638 = true :=
  join (m := 32760) (d := 15) part2630_ok part2637_ok

def part2639 : Tree := (.fork part2629 part2638)
theorem part2639_ok : walk 16376 14 part2639 = true :=
  join (m := 16376) (d := 14) part2629_ok part2638_ok

def part2640 : Tree := (.fork part2628 part2639)
theorem part2640_ok : walk 8184 13 part2640 = true :=
  join (m := 8184) (d := 13) part2628_ok part2639_ok

def part2641 : Tree := (.fork part2627 part2640)
theorem part2641_ok : walk 4088 12 part2641 = true :=
  join (m := 4088) (d := 12) part2627_ok part2640_ok

def part2642 : Tree := (.fork part2626 part2641)
theorem part2642_ok : walk 2040 11 part2642 = true :=
  join (m := 2040) (d := 11) part2626_ok part2641_ok

def part2643 : Tree := (.fork part2625 part2642)
theorem part2643_ok : walk 1016 10 part2643 = true :=
  join (m := 1016) (d := 10) part2625_ok part2642_ok

def part2644 : Tree := (.fork part2624 part2643)
theorem part2644_ok : walk 504 9 part2644 = true :=
  join (m := 504) (d := 9) part2624_ok part2643_ok

def part2645 : Tree := (.fork part2623 part2644)
theorem part2645_ok : walk 248 8 part2645 = true :=
  join (m := 248) (d := 8) part2623_ok part2644_ok

def part2646 : Tree := (.fork part2622 part2645)
theorem part2646_ok : walk 120 7 part2646 = true :=
  join (m := 120) (d := 7) part2622_ok part2645_ok

def part2647 : Tree := (.fork part2621 part2646)
theorem part2647_ok : walk 56 6 part2647 = true :=
  join (m := 56) (d := 6) part2621_ok part2646_ok

def part2648 : Tree := (.fork part2534 part2647)
theorem part2648_ok : walk 24 5 part2648 = true :=
  join (m := 24) (d := 5) part2534_ok part2647_ok

def part2649 : Tree := (.fork part2533 part2648)
theorem part2649_ok : walk 8 4 part2649 = true :=
  join (m := 8) (d := 4) part2533_ok part2648_ok

def part2650 : Tree := (.fork part1456 part2649)
theorem part2650_ok : walk 0 3 part2650 = true :=
  join (m := 0) (d := 3) part1456_ok part2649_ok

def part2663 : Tree := (.fork part2661 part2662)
theorem part2663_ok : walk 120300 17 part2663 = true :=
  join (m := 120300) (d := 17) part2661_ok part2662_ok

def part2664 : Tree := (.fork part2660 part2663)
theorem part2664_ok : walk 54764 16 part2664 = true :=
  join (m := 54764) (d := 16) part2660_ok part2663_ok

def part2665 : Tree := (.fork part2659 part2664)
theorem part2665_ok : walk 21996 15 part2665 = true :=
  join (m := 21996) (d := 15) part2659_ok part2664_ok

def part2666 : Tree := (.fork part2658 part2665)
theorem part2666_ok : walk 5612 14 part2666 = true :=
  join (m := 5612) (d := 14) part2658_ok part2665_ok

def part2669 : Tree := (.fork part2667 part2668)
theorem part2669_ok : walk 13804 14 part2669 = true :=
  join (m := 13804) (d := 14) part2667_ok part2668_ok

def part2670 : Tree := (.fork part2666 part2669)
theorem part2670_ok : walk 5612 13 part2670 = true :=
  join (m := 5612) (d := 13) part2666_ok part2669_ok

def part2671 : Tree := (.fork part2657 part2670)
theorem part2671_ok : walk 1516 12 part2671 = true :=
  join (m := 1516) (d := 12) part2657_ok part2670_ok

def part2673 : Tree := (.fork part2671 part2672)
theorem part2673_ok : walk 1516 11 part2673 = true :=
  join (m := 1516) (d := 11) part2671_ok part2672_ok

def part2674 : Tree := (.fork part2656 part2673)
theorem part2674_ok : walk 492 10 part2674 = true :=
  join (m := 492) (d := 10) part2656_ok part2673_ok

def part2682 : Tree := (.fork part2680 part2681)
theorem part2682_ok : walk 120812 17 part2682 = true :=
  join (m := 120812) (d := 17) part2680_ok part2681_ok

def part2683 : Tree := (.fork part2679 part2682)
theorem part2683_ok : walk 55276 16 part2683 = true :=
  join (m := 55276) (d := 16) part2679_ok part2682_ok

def part2684 : Tree := (.fork part2678 part2683)
theorem part2684_ok : walk 22508 15 part2684 = true :=
  join (m := 22508) (d := 15) part2678_ok part2683_ok

def part2685 : Tree := (.fork part2677 part2684)
theorem part2685_ok : walk 6124 14 part2685 = true :=
  join (m := 6124) (d := 14) part2677_ok part2684_ok

def part2688 : Tree := (.fork part2686 part2687)
theorem part2688_ok : walk 14316 15 part2688 = true :=
  join (m := 14316) (d := 15) part2686_ok part2687_ok

def part2691 : Tree := (.fork part2689 part2690)
theorem part2691_ok : walk 30700 15 part2691 = true :=
  join (m := 30700) (d := 15) part2689_ok part2690_ok

def part2692 : Tree := (.fork part2688 part2691)
theorem part2692_ok : walk 14316 14 part2692 = true :=
  join (m := 14316) (d := 14) part2688_ok part2691_ok

def part2693 : Tree := (.fork part2685 part2692)
theorem part2693_ok : walk 6124 13 part2693 = true :=
  join (m := 6124) (d := 13) part2685_ok part2692_ok

def part2694 : Tree := (.fork part2676 part2693)
theorem part2694_ok : walk 2028 12 part2694 = true :=
  join (m := 2028) (d := 12) part2676_ok part2693_ok

def part2696 : Tree := (.fork part2694 part2695)
theorem part2696_ok : walk 2028 11 part2696 = true :=
  join (m := 2028) (d := 11) part2694_ok part2695_ok

def part2697 : Tree := (.fork part2675 part2696)
theorem part2697_ok : walk 1004 10 part2697 = true :=
  join (m := 1004) (d := 10) part2675_ok part2696_ok

def part2698 : Tree := (.fork part2674 part2697)
theorem part2698_ok : walk 492 9 part2698 = true :=
  join (m := 492) (d := 9) part2674_ok part2697_ok

def part2699 : Tree := (.fork part2655 part2698)
theorem part2699_ok : walk 236 8 part2699 = true :=
  join (m := 236) (d := 8) part2655_ok part2698_ok

def part2700 : Tree := (.fork part2654 part2699)
theorem part2700_ok : walk 108 7 part2700 = true :=
  join (m := 108) (d := 7) part2654_ok part2699_ok

def part2701 : Tree := (.fork part2653 part2700)
theorem part2701_ok : walk 44 6 part2701 = true :=
  join (m := 44) (d := 6) part2653_ok part2700_ok

def part2702 : Tree := (.fork part2652 part2701)
theorem part2702_ok : walk 12 5 part2702 = true :=
  join (m := 12) (d := 5) part2652_ok part2701_ok

def part2713 : Tree := (.fork part2711 part2712)
theorem part2713_ok : walk 94044 17 part2713 = true :=
  join (m := 94044) (d := 17) part2711_ok part2712_ok

def part2714 : Tree := (.fork part2710 part2713)
theorem part2714_ok : walk 28508 16 part2714 = true :=
  join (m := 28508) (d := 16) part2710_ok part2713_ok

def part2716 : Tree := (.fork part2714 part2715)
theorem part2716_ok : walk 28508 15 part2716 = true :=
  join (m := 28508) (d := 15) part2714_ok part2715_ok

def part2717 : Tree := (.fork part2709 part2716)
theorem part2717_ok : walk 12124 14 part2717 = true :=
  join (m := 12124) (d := 14) part2709_ok part2716_ok

def part2718 : Tree := (.fork part2708 part2717)
theorem part2718_ok : walk 3932 13 part2718 = true :=
  join (m := 3932) (d := 13) part2708_ok part2717_ok

def part2720 : Tree := (.fork part2718 part2719)
theorem part2720_ok : walk 3932 12 part2720 = true :=
  join (m := 3932) (d := 12) part2718_ok part2719_ok

def part2721 : Tree := (.fork part2707 part2720)
theorem part2721_ok : walk 1884 11 part2721 = true :=
  join (m := 1884) (d := 11) part2707_ok part2720_ok

def part2722 : Tree := (.fork part2706 part2721)
theorem part2722_ok : walk 860 10 part2722 = true :=
  join (m := 860) (d := 10) part2706_ok part2721_ok

def part2723 : Tree := (.fork part2705 part2722)
theorem part2723_ok : walk 348 9 part2723 = true :=
  join (m := 348) (d := 9) part2705_ok part2722_ok

def part2724 : Tree := (.fork part2704 part2723)
theorem part2724_ok : walk 92 8 part2724 = true :=
  join (m := 92) (d := 8) part2704_ok part2723_ok

def part2730 : Tree := (.fork part2728 part2729)
theorem part2730_ok : walk 19676 15 part2730 = true :=
  join (m := 19676) (d := 15) part2728_ok part2729_ok

def part2731 : Tree := (.fork part2727 part2730)
theorem part2731_ok : walk 3292 14 part2731 = true :=
  join (m := 3292) (d := 14) part2727_ok part2730_ok

def part2733 : Tree := (.fork part2731 part2732)
theorem part2733_ok : walk 3292 13 part2733 = true :=
  join (m := 3292) (d := 13) part2731_ok part2732_ok

def part2735 : Tree := (.fork part2733 part2734)
theorem part2735_ok : walk 3292 12 part2735 = true :=
  join (m := 3292) (d := 12) part2733_ok part2734_ok

def part2736 : Tree := (.fork part2726 part2735)
theorem part2736_ok : walk 1244 11 part2736 = true :=
  join (m := 1244) (d := 11) part2726_ok part2735_ok

def part2737 : Tree := (.fork part2725 part2736)
theorem part2737_ok : walk 220 10 part2737 = true :=
  join (m := 220) (d := 10) part2725_ok part2736_ok

def part2744 : Tree := (.fork part2742 part2743)
theorem part2744_ok : walk 28380 16 part2744 = true :=
  join (m := 28380) (d := 16) part2742_ok part2743_ok

def part2746 : Tree := (.fork part2744 part2745)
theorem part2746_ok : walk 28380 15 part2746 = true :=
  join (m := 28380) (d := 15) part2744_ok part2745_ok

def part2747 : Tree := (.fork part2741 part2746)
theorem part2747_ok : walk 11996 14 part2747 = true :=
  join (m := 11996) (d := 14) part2741_ok part2746_ok

def part2748 : Tree := (.fork part2740 part2747)
theorem part2748_ok : walk 3804 13 part2748 = true :=
  join (m := 3804) (d := 13) part2740_ok part2747_ok

def part2753 : Tree := (.fork part2751 part2752)
theorem part2753_ok : walk 32476 16 part2753 = true :=
  join (m := 32476) (d := 16) part2751_ok part2752_ok

def part2756 : Tree := (.fork part2754 part2755)
theorem part2756_ok : walk 65244 16 part2756 = true :=
  join (m := 65244) (d := 16) part2754_ok part2755_ok

def part2757 : Tree := (.fork part2753 part2756)
theorem part2757_ok : walk 32476 15 part2757 = true :=
  join (m := 32476) (d := 15) part2753_ok part2756_ok

def part2758 : Tree := (.fork part2750 part2757)
theorem part2758_ok : walk 16092 14 part2758 = true :=
  join (m := 16092) (d := 14) part2750_ok part2757_ok

def part2759 : Tree := (.fork part2749 part2758)
theorem part2759_ok : walk 7900 13 part2759 = true :=
  join (m := 7900) (d := 13) part2749_ok part2758_ok

def part2760 : Tree := (.fork part2748 part2759)
theorem part2760_ok : walk 3804 12 part2760 = true :=
  join (m := 3804) (d := 12) part2748_ok part2759_ok

def part2761 : Tree := (.fork part2739 part2760)
theorem part2761_ok : walk 1756 11 part2761 = true :=
  join (m := 1756) (d := 11) part2739_ok part2760_ok

def part2762 : Tree := (.fork part2738 part2761)
theorem part2762_ok : walk 732 10 part2762 = true :=
  join (m := 732) (d := 10) part2738_ok part2761_ok

def part2763 : Tree := (.fork part2737 part2762)
theorem part2763_ok : walk 220 9 part2763 = true :=
  join (m := 220) (d := 9) part2737_ok part2762_ok

def part2772 : Tree := (.fork part2770 part2771)
theorem part2772_ok : walk 57308 16 part2772 = true :=
  join (m := 57308) (d := 16) part2770_ok part2771_ok

def part2773 : Tree := (.fork part2769 part2772)
theorem part2773_ok : walk 24540 15 part2773 = true :=
  join (m := 24540) (d := 15) part2769_ok part2772_ok

def part2774 : Tree := (.fork part2768 part2773)
theorem part2774_ok : walk 8156 14 part2774 = true :=
  join (m := 8156) (d := 14) part2768_ok part2773_ok

def part2779 : Tree := (.fork part2777 part2778)
theorem part2779_ok : walk 98268 17 part2779 = true :=
  join (m := 98268) (d := 17) part2777_ok part2778_ok

def part2780 : Tree := (.fork part2776 part2779)
theorem part2780_ok : walk 32732 16 part2780 = true :=
  join (m := 32732) (d := 16) part2776_ok part2779_ok

def part2782 : Tree := (.fork part2780 part2781)
theorem part2782_ok : walk 32732 15 part2782 = true :=
  join (m := 32732) (d := 15) part2780_ok part2781_ok

def part2783 : Tree := (.fork part2775 part2782)
theorem part2783_ok : walk 16348 14 part2783 = true :=
  join (m := 16348) (d := 14) part2775_ok part2782_ok

def part2784 : Tree := (.fork part2774 part2783)
theorem part2784_ok : walk 8156 13 part2784 = true :=
  join (m := 8156) (d := 13) part2774_ok part2783_ok

def part2785 : Tree := (.fork part2767 part2784)
theorem part2785_ok : walk 4060 12 part2785 = true :=
  join (m := 4060) (d := 12) part2767_ok part2784_ok

def part2786 : Tree := (.fork part2766 part2785)
theorem part2786_ok : walk 2012 11 part2786 = true :=
  join (m := 2012) (d := 11) part2766_ok part2785_ok

def part2787 : Tree := (.fork part2765 part2786)
theorem part2787_ok : walk 988 10 part2787 = true :=
  join (m := 988) (d := 10) part2765_ok part2786_ok

def part2788 : Tree := (.fork part2764 part2787)
theorem part2788_ok : walk 476 9 part2788 = true :=
  join (m := 476) (d := 9) part2764_ok part2787_ok

def part2789 : Tree := (.fork part2763 part2788)
theorem part2789_ok : walk 220 8 part2789 = true :=
  join (m := 220) (d := 8) part2763_ok part2788_ok

def part2790 : Tree := (.fork part2724 part2789)
theorem part2790_ok : walk 92 7 part2790 = true :=
  join (m := 92) (d := 7) part2724_ok part2789_ok

def part2791 : Tree := (.fork part2703 part2790)
theorem part2791_ok : walk 28 6 part2791 = true :=
  join (m := 28) (d := 6) part2703_ok part2790_ok

def part2802 : Tree := (.fork part2800 part2801)
theorem part2802_ok : walk 32252 15 part2802 = true :=
  join (m := 32252) (d := 15) part2800_ok part2801_ok

def part2803 : Tree := (.fork part2799 part2802)
theorem part2803_ok : walk 15868 14 part2803 = true :=
  join (m := 15868) (d := 14) part2799_ok part2802_ok

def part2804 : Tree := (.fork part2798 part2803)
theorem part2804_ok : walk 7676 13 part2804 = true :=
  join (m := 7676) (d := 13) part2798_ok part2803_ok

def part2805 : Tree := (.fork part2797 part2804)
theorem part2805_ok : walk 3580 12 part2805 = true :=
  join (m := 3580) (d := 12) part2797_ok part2804_ok

def part2806 : Tree := (.fork part2796 part2805)
theorem part2806_ok : walk 1532 11 part2806 = true :=
  join (m := 1532) (d := 11) part2796_ok part2805_ok

def part2807 : Tree := (.fork part2795 part2806)
theorem part2807_ok : walk 508 10 part2807 = true :=
  join (m := 508) (d := 10) part2795_ok part2806_ok

def part2816 : Tree := (.fork part2814 part2815)
theorem part2816_ok : walk 65532 16 part2816 = true :=
  join (m := 65532) (d := 16) part2814_ok part2815_ok

def part2817 : Tree := (.fork part2813 part2816)
theorem part2817_ok : walk 32764 15 part2817 = true :=
  join (m := 32764) (d := 15) part2813_ok part2816_ok

def part2818 : Tree := (.fork part2812 part2817)
theorem part2818_ok : walk 16380 14 part2818 = true :=
  join (m := 16380) (d := 14) part2812_ok part2817_ok

def part2819 : Tree := (.fork part2811 part2818)
theorem part2819_ok : walk 8188 13 part2819 = true :=
  join (m := 8188) (d := 13) part2811_ok part2818_ok

def part2820 : Tree := (.fork part2810 part2819)
theorem part2820_ok : walk 4092 12 part2820 = true :=
  join (m := 4092) (d := 12) part2810_ok part2819_ok

def part2821 : Tree := (.fork part2809 part2820)
theorem part2821_ok : walk 2044 11 part2821 = true :=
  join (m := 2044) (d := 11) part2809_ok part2820_ok

def part2822 : Tree := (.fork part2808 part2821)
theorem part2822_ok : walk 1020 10 part2822 = true :=
  join (m := 1020) (d := 10) part2808_ok part2821_ok

def part2823 : Tree := (.fork part2807 part2822)
theorem part2823_ok : walk 508 9 part2823 = true :=
  join (m := 508) (d := 9) part2807_ok part2822_ok

def part2824 : Tree := (.fork part2794 part2823)
theorem part2824_ok : walk 252 8 part2824 = true :=
  join (m := 252) (d := 8) part2794_ok part2823_ok

def part2825 : Tree := (.fork part2793 part2824)
theorem part2825_ok : walk 124 7 part2825 = true :=
  join (m := 124) (d := 7) part2793_ok part2824_ok

def part2826 : Tree := (.fork part2792 part2825)
theorem part2826_ok : walk 60 6 part2826 = true :=
  join (m := 60) (d := 6) part2792_ok part2825_ok

def part2827 : Tree := (.fork part2791 part2826)
theorem part2827_ok : walk 28 5 part2827 = true :=
  join (m := 28) (d := 5) part2791_ok part2826_ok

def part2828 : Tree := (.fork part2702 part2827)
theorem part2828_ok : walk 12 4 part2828 = true :=
  join (m := 12) (d := 4) part2702_ok part2827_ok

def part2829 : Tree := (.fork part2651 part2828)
theorem part2829_ok : walk 4 3 part2829 = true :=
  join (m := 4) (d := 3) part2651_ok part2828_ok

def part2830 : Tree := (.fork part2650 part2829)
theorem part2830_ok : walk 0 2 part2830 = true :=
  join (m := 0) (d := 2) part2650_ok part2829_ok

def part2838 : Tree := (.fork part2836 part2837)
theorem part2838_ok : walk 126 7 part2838 = true :=
  join (m := 126) (d := 7) part2836_ok part2837_ok

def part2839 : Tree := (.fork part2835 part2838)
theorem part2839_ok : walk 62 6 part2839 = true :=
  join (m := 62) (d := 6) part2835_ok part2838_ok

def part2840 : Tree := (.fork part2834 part2839)
theorem part2840_ok : walk 30 5 part2840 = true :=
  join (m := 30) (d := 5) part2834_ok part2839_ok

def part2841 : Tree := (.fork part2833 part2840)
theorem part2841_ok : walk 14 4 part2841 = true :=
  join (m := 14) (d := 4) part2833_ok part2840_ok

def part2842 : Tree := (.fork part2832 part2841)
theorem part2842_ok : walk 6 3 part2842 = true :=
  join (m := 6) (d := 3) part2832_ok part2841_ok

def part2843 : Tree := (.fork part2831 part2842)
theorem part2843_ok : walk 2 2 part2843 = true :=
  join (m := 2) (d := 2) part2831_ok part2842_ok

def part2844 : Tree := (.fork part2830 part2843)
theorem part2844_ok : walk 0 1 part2844 = true :=
  join (m := 0) (d := 1) part2830_ok part2843_ok

def part2846 : Tree := (.fork part2844 part2845)
theorem part2846_ok : walk 0 0 part2846 = true :=
  join (m := 0) (d := 0) part2844_ok part2845_ok

theorem allCases : walk 0 0 part2846 = true := part2846_ok
end DegreeSix
