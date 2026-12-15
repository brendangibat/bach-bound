import Imports.UnitFinite
import Imports.UnitCompressed513_640
import Imports.UnitCompressed641_768
import Imports.UnitCompressed769_896
import Imports.UnitCompressed897_1024
import Imports.UnitCompressed1025_1152
import Imports.UnitCompressed1153_1280
import Imports.UnitCompressed1281_1408
import Imports.UnitCompressed1409_1536
import Imports.UnitCompressed1537_1664
import Imports.UnitCompressed1665_1792
import Imports.UnitCompressed1793_1920
import Imports.UnitCompressed1921_2048
import Imports.UnitCompressed2049_2176
import Imports.UnitCompressed2177_2304
import Imports.UnitCompressed2305_2432
import Imports.UnitCompressed2433_2560
import Imports.UnitCompressed2561_2688
import Imports.UnitCompressed2689_2816
import Imports.UnitCompressed2817_2944
import Imports.UnitCompressed2945_3072
import Imports.UnitCompressed3073_3200
import Imports.UnitCompressed3201_3328
import Imports.UnitCompressed3329_3456
import Imports.UnitCompressed3457_3584
import Imports.UnitCompressed3585_3712
import Imports.UnitCompressed3713_3840
import Imports.UnitCompressed3841_3968
import Imports.UnitCompressed3969_4096
import Imports.UnitCompressed4097_4224
import Imports.UnitCompressed4225_4352
import Imports.UnitCompressed4353_4480
import Imports.UnitCompressed4481_4608
import Imports.UnitCompressed4609_4736
import Imports.UnitCompressed4737_4864
import Imports.UnitCompressed4865_4992
import Imports.UnitCompressed4993_5120
import Imports.UnitCompressed5121_5248
import Imports.UnitCompressed5249_5376
import Imports.UnitCompressed5377_5504
import Imports.UnitCompressed5505_5632
import Imports.UnitCompressed5633_5760
import Imports.UnitCompressed5761_5888
import Imports.UnitCompressed5889_6016
import Imports.UnitCompressed6017_6144
import Imports.UnitCompressed6145_6272
import Imports.UnitCompressed6273_6400
import Imports.UnitCompressed6401_6528
import Imports.UnitCompressed6529_6656
import Imports.UnitCompressed6657_6784
import Imports.UnitCompressed6785_6912
import Imports.UnitCompressed6913_7040
import Imports.UnitCompressed7041_7168
import Imports.UnitCompressed7169_7296
import Imports.UnitCompressed7297_7424
import Imports.UnitCompressed7425_7552
import Imports.UnitCompressed7553_7680
import Imports.UnitCompressed7681_7808
import Imports.UnitCompressed7809_7936
import Imports.UnitCompressed7937_8064
import Imports.UnitCompressed8065_8192

namespace BachBound.Imported

/-- Unconditional strict subgroup bound through 8192. -/
theorem exists_small_not_mem_three_of_le_8192 {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hmax : q ≤ 8192)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases h512 : q ≤ 512
  · exact exists_small_not_mem_three_of_le_512 hq h512 H hH
  by_cases h640 : q ≤ 640
  · exact exists_small_not_mem_three_compressed_513_640 (by omega) h640 H hH
  by_cases h768 : q ≤ 768
  · exact exists_small_not_mem_three_compressed_641_768 (by omega) h768 H hH
  by_cases h896 : q ≤ 896
  · exact exists_small_not_mem_three_compressed_769_896 (by omega) h896 H hH
  by_cases h1024 : q ≤ 1024
  · exact exists_small_not_mem_three_compressed_897_1024 (by omega) h1024 H hH
  by_cases h1152 : q ≤ 1152
  · exact exists_small_not_mem_three_compressed_1025_1152 (by omega) h1152 H hH
  by_cases h1280 : q ≤ 1280
  · exact exists_small_not_mem_three_compressed_1153_1280 (by omega) h1280 H hH
  by_cases h1408 : q ≤ 1408
  · exact exists_small_not_mem_three_compressed_1281_1408 (by omega) h1408 H hH
  by_cases h1536 : q ≤ 1536
  · exact exists_small_not_mem_three_compressed_1409_1536 (by omega) h1536 H hH
  by_cases h1664 : q ≤ 1664
  · exact exists_small_not_mem_three_compressed_1537_1664 (by omega) h1664 H hH
  by_cases h1792 : q ≤ 1792
  · exact exists_small_not_mem_three_compressed_1665_1792 (by omega) h1792 H hH
  by_cases h1920 : q ≤ 1920
  · exact exists_small_not_mem_three_compressed_1793_1920 (by omega) h1920 H hH
  by_cases h2048 : q ≤ 2048
  · exact exists_small_not_mem_three_compressed_1921_2048 (by omega) h2048 H hH
  by_cases h2176 : q ≤ 2176
  · exact exists_small_not_mem_three_compressed_2049_2176 (by omega) h2176 H hH
  by_cases h2304 : q ≤ 2304
  · exact exists_small_not_mem_three_compressed_2177_2304 (by omega) h2304 H hH
  by_cases h2432 : q ≤ 2432
  · exact exists_small_not_mem_three_compressed_2305_2432 (by omega) h2432 H hH
  by_cases h2560 : q ≤ 2560
  · exact exists_small_not_mem_three_compressed_2433_2560 (by omega) h2560 H hH
  by_cases h2688 : q ≤ 2688
  · exact exists_small_not_mem_three_compressed_2561_2688 (by omega) h2688 H hH
  by_cases h2816 : q ≤ 2816
  · exact exists_small_not_mem_three_compressed_2689_2816 (by omega) h2816 H hH
  by_cases h2944 : q ≤ 2944
  · exact exists_small_not_mem_three_compressed_2817_2944 (by omega) h2944 H hH
  by_cases h3072 : q ≤ 3072
  · exact exists_small_not_mem_three_compressed_2945_3072 (by omega) h3072 H hH
  by_cases h3200 : q ≤ 3200
  · exact exists_small_not_mem_three_compressed_3073_3200 (by omega) h3200 H hH
  by_cases h3328 : q ≤ 3328
  · exact exists_small_not_mem_three_compressed_3201_3328 (by omega) h3328 H hH
  by_cases h3456 : q ≤ 3456
  · exact exists_small_not_mem_three_compressed_3329_3456 (by omega) h3456 H hH
  by_cases h3584 : q ≤ 3584
  · exact exists_small_not_mem_three_compressed_3457_3584 (by omega) h3584 H hH
  by_cases h3712 : q ≤ 3712
  · exact exists_small_not_mem_three_compressed_3585_3712 (by omega) h3712 H hH
  by_cases h3840 : q ≤ 3840
  · exact exists_small_not_mem_three_compressed_3713_3840 (by omega) h3840 H hH
  by_cases h3968 : q ≤ 3968
  · exact exists_small_not_mem_three_compressed_3841_3968 (by omega) h3968 H hH
  by_cases h4096 : q ≤ 4096
  · exact exists_small_not_mem_three_compressed_3969_4096 (by omega) h4096 H hH
  by_cases h4224 : q ≤ 4224
  · exact exists_small_not_mem_three_compressed_4097_4224 (by omega) h4224 H hH
  by_cases h4352 : q ≤ 4352
  · exact exists_small_not_mem_three_compressed_4225_4352 (by omega) h4352 H hH
  by_cases h4480 : q ≤ 4480
  · exact exists_small_not_mem_three_compressed_4353_4480 (by omega) h4480 H hH
  by_cases h4608 : q ≤ 4608
  · exact exists_small_not_mem_three_compressed_4481_4608 (by omega) h4608 H hH
  by_cases h4736 : q ≤ 4736
  · exact exists_small_not_mem_three_compressed_4609_4736 (by omega) h4736 H hH
  by_cases h4864 : q ≤ 4864
  · exact exists_small_not_mem_three_compressed_4737_4864 (by omega) h4864 H hH
  by_cases h4992 : q ≤ 4992
  · exact exists_small_not_mem_three_compressed_4865_4992 (by omega) h4992 H hH
  by_cases h5120 : q ≤ 5120
  · exact exists_small_not_mem_three_compressed_4993_5120 (by omega) h5120 H hH
  by_cases h5248 : q ≤ 5248
  · exact exists_small_not_mem_three_compressed_5121_5248 (by omega) h5248 H hH
  by_cases h5376 : q ≤ 5376
  · exact exists_small_not_mem_three_compressed_5249_5376 (by omega) h5376 H hH
  by_cases h5504 : q ≤ 5504
  · exact exists_small_not_mem_three_compressed_5377_5504 (by omega) h5504 H hH
  by_cases h5632 : q ≤ 5632
  · exact exists_small_not_mem_three_compressed_5505_5632 (by omega) h5632 H hH
  by_cases h5760 : q ≤ 5760
  · exact exists_small_not_mem_three_compressed_5633_5760 (by omega) h5760 H hH
  by_cases h5888 : q ≤ 5888
  · exact exists_small_not_mem_three_compressed_5761_5888 (by omega) h5888 H hH
  by_cases h6016 : q ≤ 6016
  · exact exists_small_not_mem_three_compressed_5889_6016 (by omega) h6016 H hH
  by_cases h6144 : q ≤ 6144
  · exact exists_small_not_mem_three_compressed_6017_6144 (by omega) h6144 H hH
  by_cases h6272 : q ≤ 6272
  · exact exists_small_not_mem_three_compressed_6145_6272 (by omega) h6272 H hH
  by_cases h6400 : q ≤ 6400
  · exact exists_small_not_mem_three_compressed_6273_6400 (by omega) h6400 H hH
  by_cases h6528 : q ≤ 6528
  · exact exists_small_not_mem_three_compressed_6401_6528 (by omega) h6528 H hH
  by_cases h6656 : q ≤ 6656
  · exact exists_small_not_mem_three_compressed_6529_6656 (by omega) h6656 H hH
  by_cases h6784 : q ≤ 6784
  · exact exists_small_not_mem_three_compressed_6657_6784 (by omega) h6784 H hH
  by_cases h6912 : q ≤ 6912
  · exact exists_small_not_mem_three_compressed_6785_6912 (by omega) h6912 H hH
  by_cases h7040 : q ≤ 7040
  · exact exists_small_not_mem_three_compressed_6913_7040 (by omega) h7040 H hH
  by_cases h7168 : q ≤ 7168
  · exact exists_small_not_mem_three_compressed_7041_7168 (by omega) h7168 H hH
  by_cases h7296 : q ≤ 7296
  · exact exists_small_not_mem_three_compressed_7169_7296 (by omega) h7296 H hH
  by_cases h7424 : q ≤ 7424
  · exact exists_small_not_mem_three_compressed_7297_7424 (by omega) h7424 H hH
  by_cases h7552 : q ≤ 7552
  · exact exists_small_not_mem_three_compressed_7425_7552 (by omega) h7552 H hH
  by_cases h7680 : q ≤ 7680
  · exact exists_small_not_mem_three_compressed_7553_7680 (by omega) h7680 H hH
  by_cases h7808 : q ≤ 7808
  · exact exists_small_not_mem_three_compressed_7681_7808 (by omega) h7808 H hH
  by_cases h7936 : q ≤ 7936
  · exact exists_small_not_mem_three_compressed_7809_7936 (by omega) h7936 H hH
  by_cases h8064 : q ≤ 8064
  · exact exists_small_not_mem_three_compressed_7937_8064 (by omega) h8064 H hH
  exact exists_small_not_mem_three_compressed_8065_8192 (by omega) hmax H hH

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_8192' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three_of_le_8192

end BachBound.Imported
