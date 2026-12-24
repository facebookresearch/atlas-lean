/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 9

The intervals cover scaled abscissae from `20632` to `21742`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1088 : List ℕ :=
  [20640, 20648, 20656, 20664, 20672, 20680, 20688, 20696]

private def ends1096 : List ℕ :=
  [20704, 20712, 20720, 20728, 20736, 20744, 20752, 20760]

private def ends1104 : List ℕ :=
  [20768, 20776, 20784, 20792, 20800, 20808, 20816, 20824]

private def ends1112 : List ℕ :=
  [20832, 20840, 20848, 20856, 20864, 20872, 20880, 20888]

private def ends1120 : List ℕ :=
  [20896, 20904, 20912, 20920, 20928, 20936, 20944, 20952]

private def ends1128 : List ℕ :=
  [20960, 20968, 20976, 20984, 20992, 21000, 21008, 21016]

private def ends1136 : List ℕ :=
  [21024, 21032, 21040, 21048, 21056, 21064, 21072, 21080]

private def ends1144 : List ℕ :=
  [21088, 21096, 21104, 21112, 21120, 21128, 21136, 21144]

private def ends1152 : List ℕ :=
  [21152, 21160, 21168, 21176, 21184, 21192, 21200, 21208]

private def ends1160 : List ℕ :=
  [21216, 21224, 21232, 21240, 21248, 21256, 21264, 21272]

private def ends1168 : List ℕ :=
  [21280, 21288, 21296, 21304, 21312, 21320, 21328, 21336]

private def ends1176 : List ℕ :=
  [21344, 21352, 21360, 21368, 21376, 21384, 21392, 21400]

private def ends1184 : List ℕ :=
  [21408, 21416, 21424, 21432, 21440, 21448, 21456, 21464]

private def ends1192 : List ℕ :=
  [21472, 21480, 21488, 21496, 21504, 21512, 21520, 21528]

private def ends1200 : List ℕ :=
  [21536, 21544, 21552, 21560, 21568, 21576, 21584, 21592]

private def ends1208 : List ℕ :=
  [21601, 21611, 21622, 21634, 21648, 21659, 21669, 21679]

private def ends1216 : List ℕ :=
  [21688, 21696, 21704, 21712, 21719, 21726, 21734, 21742]

private theorem checked1088 :
    check logs polys 20632 (fourier 20632) ends1088 20696 = true := by
  decide +kernel

private theorem checked1096 :
    check logs polys 20696 (fourier 20696) ends1096 20760 = true := by
  decide +kernel

private theorem checked1104 :
    check logs polys 20760 (fourier 20760) ends1104 20824 = true := by
  decide +kernel

private theorem checked1112 :
    check logs polys 20824 (fourier 20824) ends1112 20888 = true := by
  decide +kernel

private theorem checked1120 :
    check logs polys 20888 (fourier 20888) ends1120 20952 = true := by
  decide +kernel

private theorem checked1128 :
    check logs polys 20952 (fourier 20952) ends1128 21016 = true := by
  decide +kernel

private theorem checked1136 :
    check logs polys 21016 (fourier 21016) ends1136 21080 = true := by
  decide +kernel

private theorem checked1144 :
    check logs polys 21080 (fourier 21080) ends1144 21144 = true := by
  decide +kernel

private theorem checked1152 :
    check logs polys 21144 (fourier 21144) ends1152 21208 = true := by
  decide +kernel

private theorem checked1160 :
    check logs polys 21208 (fourier 21208) ends1160 21272 = true := by
  decide +kernel

private theorem checked1168 :
    check logs polys 21272 (fourier 21272) ends1168 21336 = true := by
  decide +kernel

private theorem checked1176 :
    check logs polys 21336 (fourier 21336) ends1176 21400 = true := by
  decide +kernel

private theorem checked1184 :
    check logs polys 21400 (fourier 21400) ends1184 21464 = true := by
  decide +kernel

private theorem checked1192 :
    check logs polys 21464 (fourier 21464) ends1192 21528 = true := by
  decide +kernel

private theorem checked1200 :
    check logs polys 21528 (fourier 21528) ends1200 21592 = true := by
  decide +kernel

private theorem checked1208 :
    check logs polys 21592 (fourier 21592) ends1208 21679 = true := by
  decide +kernel

private theorem checked1216 :
    check logs polys 21679 (fourier 21679) ends1216 21742 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `20632` and `21742`. -/
public def panels09 : Panels 20632 21742 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1088 checked1088)
            (Panels.block ends1096 checked1096))
          (Panels.join
            (Panels.block ends1104 checked1104)
            (Panels.block ends1112 checked1112)))
        (Panels.join
          (Panels.join
            (Panels.block ends1120 checked1120)
            (Panels.block ends1128 checked1128))
          (Panels.join
            (Panels.block ends1136 checked1136)
            (Panels.block ends1144 checked1144))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1152 checked1152)
            (Panels.block ends1160 checked1160))
          (Panels.join
            (Panels.block ends1168 checked1168)
            (Panels.block ends1176 checked1176)))
        (Panels.join
          (Panels.join
            (Panels.block ends1184 checked1184)
            (Panels.block ends1192 checked1192))
          (Panels.join
            (Panels.block ends1200 checked1200)
            (Panels.join
              (Panels.block ends1208 checked1208)
              (Panels.block ends1216 checked1216))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
