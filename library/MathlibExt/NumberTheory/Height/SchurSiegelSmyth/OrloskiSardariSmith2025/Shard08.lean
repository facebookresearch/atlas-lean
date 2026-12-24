/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 8

The intervals cover scaled abscissae from `12629` to `20632`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends952 : List ℕ :=
  [12637, 12645, 12653, 12661, 12669, 12677, 12685, 12693]

private def ends960 : List ℕ :=
  [12701, 12709, 12717, 12725, 12733, 12741, 12749, 12757]

private def ends968 : List ℕ :=
  [12765, 12773, 12781, 12789, 12797, 12805, 12813, 12821]

private def ends976 : List ℕ :=
  [12829, 12837, 12845, 12853, 12861, 12869, 12877, 12885]

private def ends984 : List ℕ :=
  [12893, 12901, 12909, 12917, 12925, 12933, 12941, 12949]

private def ends992 : List ℕ :=
  [12957, 12965, 12973, 12981, 12990, 13000, 13012, 13026]

private def ends1000 : List ℕ :=
  [13043, 13065, 13094, 13133, 13186, 13256, 13347, 13463]

private def ends1008 : List ℕ :=
  [13608, 13789, 14012, 14286, 14621, 15032, 15538, 16162]

private def ends1016 : List ℕ :=
  [16907, 17468, 17930, 18316, 18641, 18916, 19149, 19346]

private def ends1024 : List ℕ :=
  [19513, 19653, 19770, 19867, 19947, 20012, 20064, 20105]

private def ends1032 : List ℕ :=
  [20138, 20164, 20185, 20202, 20216, 20228, 20238, 20247]

private def ends1040 : List ℕ :=
  [20256, 20264, 20272, 20280, 20288, 20296, 20304, 20312]

private def ends1048 : List ℕ :=
  [20320, 20328, 20336, 20344, 20352, 20360, 20368, 20376]

private def ends1056 : List ℕ :=
  [20384, 20392, 20400, 20408, 20416, 20424, 20432, 20440]

private def ends1064 : List ℕ :=
  [20448, 20456, 20464, 20472, 20480, 20488, 20496, 20504]

private def ends1072 : List ℕ :=
  [20512, 20520, 20528, 20536, 20544, 20552, 20560, 20568]

private def ends1080 : List ℕ :=
  [20576, 20584, 20592, 20600, 20608, 20616, 20624, 20632]

private theorem checked952 :
    check logs polys 12629 (fourier 12629) ends952 12693 = true := by
  decide +kernel

private theorem checked960 :
    check logs polys 12693 (fourier 12693) ends960 12757 = true := by
  decide +kernel

private theorem checked968 :
    check logs polys 12757 (fourier 12757) ends968 12821 = true := by
  decide +kernel

private theorem checked976 :
    check logs polys 12821 (fourier 12821) ends976 12885 = true := by
  decide +kernel

private theorem checked984 :
    check logs polys 12885 (fourier 12885) ends984 12949 = true := by
  decide +kernel

private theorem checked992 :
    check logs polys 12949 (fourier 12949) ends992 13026 = true := by
  decide +kernel

private theorem checked1000 :
    check logs polys 13026 (fourier 13026) ends1000 13463 = true := by
  decide +kernel

private theorem checked1008 :
    check logs polys 13463 (fourier 13463) ends1008 16162 = true := by
  decide +kernel

private theorem checked1016 :
    check logs polys 16162 (fourier 16162) ends1016 19346 = true := by
  decide +kernel

private theorem checked1024 :
    check logs polys 19346 (fourier 19346) ends1024 20105 = true := by
  decide +kernel

private theorem checked1032 :
    check logs polys 20105 (fourier 20105) ends1032 20247 = true := by
  decide +kernel

private theorem checked1040 :
    check logs polys 20247 (fourier 20247) ends1040 20312 = true := by
  decide +kernel

private theorem checked1048 :
    check logs polys 20312 (fourier 20312) ends1048 20376 = true := by
  decide +kernel

private theorem checked1056 :
    check logs polys 20376 (fourier 20376) ends1056 20440 = true := by
  decide +kernel

private theorem checked1064 :
    check logs polys 20440 (fourier 20440) ends1064 20504 = true := by
  decide +kernel

private theorem checked1072 :
    check logs polys 20504 (fourier 20504) ends1072 20568 = true := by
  decide +kernel

private theorem checked1080 :
    check logs polys 20568 (fourier 20568) ends1080 20632 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `12629` and `20632`. -/
public def panels08 : Panels 12629 20632 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends952 checked952) (Panels.block ends960 checked960))
          (Panels.join (Panels.block ends968 checked968) (Panels.block ends976 checked976)))
        (Panels.join
          (Panels.join (Panels.block ends984 checked984) (Panels.block ends992 checked992))
          (Panels.join
            (Panels.block ends1000 checked1000)
            (Panels.block ends1008 checked1008))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1016 checked1016)
            (Panels.block ends1024 checked1024))
          (Panels.join
            (Panels.block ends1032 checked1032)
            (Panels.block ends1040 checked1040)))
        (Panels.join
          (Panels.join
            (Panels.block ends1048 checked1048)
            (Panels.block ends1056 checked1056))
          (Panels.join
            (Panels.block ends1064 checked1064)
            (Panels.join
              (Panels.block ends1072 checked1072)
              (Panels.block ends1080 checked1080))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
