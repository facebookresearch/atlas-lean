/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 26

The intervals cover scaled abscissae from `54803` to `57762`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3416 : List ℕ :=
  [54825, 54847, 54870, 54893, 54917, 54941, 54965, 54989]

private def ends3424 : List ℕ :=
  [55012, 55035, 55058, 55080, 55101, 55122, 55143, 55163]

private def ends3432 : List ℕ :=
  [55183, 55203, 55223, 55243, 55263, 55283, 55303, 55323]

private def ends3440 : List ℕ :=
  [55344, 55365, 55386, 55408, 55430, 55452, 55474, 55496]

private def ends3448 : List ℕ :=
  [55518, 55540, 55562, 55584, 55606, 55628, 55650, 55671]

private def ends3456 : List ℕ :=
  [55692, 55713, 55734, 55755, 55775, 55795, 55815, 55835]

private def ends3464 : List ℕ :=
  [55855, 55875, 55895, 55916, 55937, 55958, 55979, 56000]

private def ends3472 : List ℕ :=
  [56021, 56043, 56065, 56087, 56109, 56131, 56153, 56175]

private def ends3480 : List ℕ :=
  [56197, 56219, 56241, 56263, 56285, 56306, 56327, 56348]

private def ends3488 : List ℕ :=
  [56369, 56390, 56411, 56432, 56453, 56474, 56495, 56516]

private def ends3496 : List ℕ :=
  [56537, 56558, 56579, 56600, 56621, 56643, 56665, 56687]

private def ends3504 : List ℕ :=
  [56709, 56732, 56755, 56778, 56801, 56824, 56847, 56870]

private def ends3512 : List ℕ :=
  [56892, 56914, 56936, 56958, 56980, 57002, 57023, 57044]

private def ends3520 : List ℕ :=
  [57065, 57086, 57107, 57128, 57149, 57170, 57191, 57212]

private def ends3528 : List ℕ :=
  [57234, 57256, 57278, 57300, 57323, 57346, 57369, 57393]

private def ends3536 : List ℕ :=
  [57417, 57441, 57465, 57489, 57513, 57537, 57561, 57585]

private def ends3544 : List ℕ :=
  [57608, 57631, 57654, 57676, 57698, 57720, 57741, 57762]

private theorem checked3416 :
    check logs polys 54803 (fourier 54803) ends3416 54989 = true := by
  decide +kernel

private theorem checked3424 :
    check logs polys 54989 (fourier 54989) ends3424 55163 = true := by
  decide +kernel

private theorem checked3432 :
    check logs polys 55163 (fourier 55163) ends3432 55323 = true := by
  decide +kernel

private theorem checked3440 :
    check logs polys 55323 (fourier 55323) ends3440 55496 = true := by
  decide +kernel

private theorem checked3448 :
    check logs polys 55496 (fourier 55496) ends3448 55671 = true := by
  decide +kernel

private theorem checked3456 :
    check logs polys 55671 (fourier 55671) ends3456 55835 = true := by
  decide +kernel

private theorem checked3464 :
    check logs polys 55835 (fourier 55835) ends3464 56000 = true := by
  decide +kernel

private theorem checked3472 :
    check logs polys 56000 (fourier 56000) ends3472 56175 = true := by
  decide +kernel

private theorem checked3480 :
    check logs polys 56175 (fourier 56175) ends3480 56348 = true := by
  decide +kernel

private theorem checked3488 :
    check logs polys 56348 (fourier 56348) ends3488 56516 = true := by
  decide +kernel

private theorem checked3496 :
    check logs polys 56516 (fourier 56516) ends3496 56687 = true := by
  decide +kernel

private theorem checked3504 :
    check logs polys 56687 (fourier 56687) ends3504 56870 = true := by
  decide +kernel

private theorem checked3512 :
    check logs polys 56870 (fourier 56870) ends3512 57044 = true := by
  decide +kernel

private theorem checked3520 :
    check logs polys 57044 (fourier 57044) ends3520 57212 = true := by
  decide +kernel

private theorem checked3528 :
    check logs polys 57212 (fourier 57212) ends3528 57393 = true := by
  decide +kernel

private theorem checked3536 :
    check logs polys 57393 (fourier 57393) ends3536 57585 = true := by
  decide +kernel

private theorem checked3544 :
    check logs polys 57585 (fourier 57585) ends3544 57762 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `54803` and `57762`. -/
public def panels26 : Panels 54803 57762 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3416 checked3416)
            (Panels.block ends3424 checked3424))
          (Panels.join
            (Panels.block ends3432 checked3432)
            (Panels.block ends3440 checked3440)))
        (Panels.join
          (Panels.join
            (Panels.block ends3448 checked3448)
            (Panels.block ends3456 checked3456))
          (Panels.join
            (Panels.block ends3464 checked3464)
            (Panels.block ends3472 checked3472))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3480 checked3480)
            (Panels.block ends3488 checked3488))
          (Panels.join
            (Panels.block ends3496 checked3496)
            (Panels.block ends3504 checked3504)))
        (Panels.join
          (Panels.join
            (Panels.block ends3512 checked3512)
            (Panels.block ends3520 checked3520))
          (Panels.join
            (Panels.block ends3528 checked3528)
            (Panels.join
              (Panels.block ends3536 checked3536)
              (Panels.block ends3544 checked3544))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
