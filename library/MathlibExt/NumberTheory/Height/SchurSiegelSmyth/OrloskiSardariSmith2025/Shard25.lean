/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 25

The intervals cover scaled abscissae from `49914` to `54803`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3280 : List ℕ :=
  [49931, 49948, 49965, 49982, 49999, 50016, 50033, 50050]

private def ends3288 : List ℕ :=
  [50067, 50084, 50101, 50118, 50135, 50152, 50169, 50186]

private def ends3296 : List ℕ :=
  [50203, 50220, 50237, 50254, 50271, 50288, 50305, 50322]

private def ends3304 : List ℕ :=
  [50339, 50356, 50373, 50390, 50407, 50424, 50441, 50458]

private def ends3312 : List ℕ :=
  [50475, 50492, 50509, 50526, 50543, 50560, 50577, 50594]

private def ends3320 : List ℕ :=
  [50611, 50628, 50645, 50662, 50679, 50696, 50713, 50730]

private def ends3328 : List ℕ :=
  [50747, 50764, 50781, 50798, 50815, 50832, 50849, 50866]

private def ends3336 : List ℕ :=
  [50883, 50900, 50918, 50936, 50954, 50972, 50990, 51008]

private def ends3344 : List ℕ :=
  [51026, 51044, 51062, 51080, 51098, 51116, 51134, 51152]

private def ends3352 : List ℕ :=
  [51170, 51188, 51206, 51224, 51242, 51260, 51278, 51296]

private def ends3360 : List ℕ :=
  [51314, 51332, 51350, 51368, 51386, 51405, 51424, 51443]

private def ends3368 : List ℕ :=
  [51462, 51482, 51502, 51522, 51542, 51562, 51582, 51602]

private def ends3376 : List ℕ :=
  [51621, 51640, 51658, 51676, 51694, 51712, 51730, 51749]

private def ends3384 : List ℕ :=
  [51768, 51789, 51812, 51838, 51868, 51905, 51952, 52013]

private def ends3392 : List ℕ :=
  [52097, 52216, 52392, 52657, 53042, 53553, 53879, 54104]

private def ends3400 : List ℕ :=
  [54258, 54366, 54444, 54502, 54547, 54583, 54613, 54639]

private def ends3408 : List ℕ :=
  [54662, 54683, 54703, 54722, 54742, 54762, 54782, 54803]

private theorem checked3280 :
    check logs polys 49914 (fourier 49914) ends3280 50050 = true := by
  decide +kernel

private theorem checked3288 :
    check logs polys 50050 (fourier 50050) ends3288 50186 = true := by
  decide +kernel

private theorem checked3296 :
    check logs polys 50186 (fourier 50186) ends3296 50322 = true := by
  decide +kernel

private theorem checked3304 :
    check logs polys 50322 (fourier 50322) ends3304 50458 = true := by
  decide +kernel

private theorem checked3312 :
    check logs polys 50458 (fourier 50458) ends3312 50594 = true := by
  decide +kernel

private theorem checked3320 :
    check logs polys 50594 (fourier 50594) ends3320 50730 = true := by
  decide +kernel

private theorem checked3328 :
    check logs polys 50730 (fourier 50730) ends3328 50866 = true := by
  decide +kernel

private theorem checked3336 :
    check logs polys 50866 (fourier 50866) ends3336 51008 = true := by
  decide +kernel

private theorem checked3344 :
    check logs polys 51008 (fourier 51008) ends3344 51152 = true := by
  decide +kernel

private theorem checked3352 :
    check logs polys 51152 (fourier 51152) ends3352 51296 = true := by
  decide +kernel

private theorem checked3360 :
    check logs polys 51296 (fourier 51296) ends3360 51443 = true := by
  decide +kernel

private theorem checked3368 :
    check logs polys 51443 (fourier 51443) ends3368 51602 = true := by
  decide +kernel

private theorem checked3376 :
    check logs polys 51602 (fourier 51602) ends3376 51749 = true := by
  decide +kernel

private theorem checked3384 :
    check logs polys 51749 (fourier 51749) ends3384 52013 = true := by
  decide +kernel

private theorem checked3392 :
    check logs polys 52013 (fourier 52013) ends3392 54104 = true := by
  decide +kernel

private theorem checked3400 :
    check logs polys 54104 (fourier 54104) ends3400 54639 = true := by
  decide +kernel

private theorem checked3408 :
    check logs polys 54639 (fourier 54639) ends3408 54803 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `49914` and `54803`. -/
public def panels25 : Panels 49914 54803 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3280 checked3280)
            (Panels.block ends3288 checked3288))
          (Panels.join
            (Panels.block ends3296 checked3296)
            (Panels.block ends3304 checked3304)))
        (Panels.join
          (Panels.join
            (Panels.block ends3312 checked3312)
            (Panels.block ends3320 checked3320))
          (Panels.join
            (Panels.block ends3328 checked3328)
            (Panels.block ends3336 checked3336))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3344 checked3344)
            (Panels.block ends3352 checked3352))
          (Panels.join
            (Panels.block ends3360 checked3360)
            (Panels.block ends3368 checked3368)))
        (Panels.join
          (Panels.join
            (Panels.block ends3376 checked3376)
            (Panels.block ends3384 checked3384))
          (Panels.join
            (Panels.block ends3392 checked3392)
            (Panels.join
              (Panels.block ends3400 checked3400)
              (Panels.block ends3408 checked3408))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
