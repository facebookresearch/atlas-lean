/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 10

The intervals cover scaled abscissae from `21742` to `22871`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1224 : List ℕ :=
  [21750, 21758, 21766, 21775, 21784, 21793, 21802, 21811]

private def ends1232 : List ℕ :=
  [21820, 21829, 21838, 21847, 21855, 21863, 21871, 21879]

private def ends1240 : List ℕ :=
  [21887, 21895, 21903, 21911, 21919, 21927, 21935, 21943]

private def ends1248 : List ℕ :=
  [21951, 21959, 21967, 21975, 21983, 21991, 21999, 22007]

private def ends1256 : List ℕ :=
  [22015, 22023, 22031, 22039, 22047, 22055, 22063, 22071]

private def ends1264 : List ℕ :=
  [22079, 22087, 22095, 22103, 22111, 22119, 22127, 22135]

private def ends1272 : List ℕ :=
  [22143, 22151, 22159, 22167, 22175, 22183, 22191, 22199]

private def ends1280 : List ℕ :=
  [22207, 22215, 22223, 22231, 22239, 22247, 22255, 22263]

private def ends1288 : List ℕ :=
  [22271, 22279, 22287, 22295, 22303, 22311, 22319, 22327]

private def ends1296 : List ℕ :=
  [22335, 22343, 22351, 22359, 22367, 22376, 22385, 22394]

private def ends1304 : List ℕ :=
  [22403, 22412, 22421, 22430, 22438, 22446, 22454, 22462]

private def ends1312 : List ℕ :=
  [22470, 22478, 22486, 22494, 22502, 22510, 22518, 22526]

private def ends1320 : List ℕ :=
  [22534, 22542, 22551, 22560, 22569, 22578, 22587, 22596]

private def ends1328 : List ℕ :=
  [22605, 22614, 22623, 22631, 22639, 22647, 22655, 22663]

private def ends1336 : List ℕ :=
  [22671, 22679, 22687, 22696, 22706, 22717, 22726, 22734]

private def ends1344 : List ℕ :=
  [22742, 22750, 22758, 22766, 22774, 22782, 22790, 22799]

private def ends1352 : List ℕ :=
  [22808, 22817, 22826, 22835, 22844, 22853, 22862, 22871]

private theorem checked1224 :
    check logs polys 21742 (fourier 21742) ends1224 21811 = true := by
  decide +kernel

private theorem checked1232 :
    check logs polys 21811 (fourier 21811) ends1232 21879 = true := by
  decide +kernel

private theorem checked1240 :
    check logs polys 21879 (fourier 21879) ends1240 21943 = true := by
  decide +kernel

private theorem checked1248 :
    check logs polys 21943 (fourier 21943) ends1248 22007 = true := by
  decide +kernel

private theorem checked1256 :
    check logs polys 22007 (fourier 22007) ends1256 22071 = true := by
  decide +kernel

private theorem checked1264 :
    check logs polys 22071 (fourier 22071) ends1264 22135 = true := by
  decide +kernel

private theorem checked1272 :
    check logs polys 22135 (fourier 22135) ends1272 22199 = true := by
  decide +kernel

private theorem checked1280 :
    check logs polys 22199 (fourier 22199) ends1280 22263 = true := by
  decide +kernel

private theorem checked1288 :
    check logs polys 22263 (fourier 22263) ends1288 22327 = true := by
  decide +kernel

private theorem checked1296 :
    check logs polys 22327 (fourier 22327) ends1296 22394 = true := by
  decide +kernel

private theorem checked1304 :
    check logs polys 22394 (fourier 22394) ends1304 22462 = true := by
  decide +kernel

private theorem checked1312 :
    check logs polys 22462 (fourier 22462) ends1312 22526 = true := by
  decide +kernel

private theorem checked1320 :
    check logs polys 22526 (fourier 22526) ends1320 22596 = true := by
  decide +kernel

private theorem checked1328 :
    check logs polys 22596 (fourier 22596) ends1328 22663 = true := by
  decide +kernel

private theorem checked1336 :
    check logs polys 22663 (fourier 22663) ends1336 22734 = true := by
  decide +kernel

private theorem checked1344 :
    check logs polys 22734 (fourier 22734) ends1344 22799 = true := by
  decide +kernel

private theorem checked1352 :
    check logs polys 22799 (fourier 22799) ends1352 22871 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `21742` and `22871`. -/
public def panels10 : Panels 21742 22871 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1224 checked1224)
            (Panels.block ends1232 checked1232))
          (Panels.join
            (Panels.block ends1240 checked1240)
            (Panels.block ends1248 checked1248)))
        (Panels.join
          (Panels.join
            (Panels.block ends1256 checked1256)
            (Panels.block ends1264 checked1264))
          (Panels.join
            (Panels.block ends1272 checked1272)
            (Panels.block ends1280 checked1280))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1288 checked1288)
            (Panels.block ends1296 checked1296))
          (Panels.join
            (Panels.block ends1304 checked1304)
            (Panels.block ends1312 checked1312)))
        (Panels.join
          (Panels.join
            (Panels.block ends1320 checked1320)
            (Panels.block ends1328 checked1328))
          (Panels.join
            (Panels.block ends1336 checked1336)
            (Panels.join
              (Panels.block ends1344 checked1344)
              (Panels.block ends1352 checked1352))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
