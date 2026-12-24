/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 2

The intervals cover scaled abscissae from `2462` to `4579`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends136 : List ℕ :=
  [2473, 2483, 2492, 2501, 2510, 2519, 2528, 2538]

private def ends144 : List ℕ :=
  [2549, 2561, 2573, 2586, 2600, 2614, 2627, 2639]

private def ends152 : List ℕ :=
  [2649, 2658, 2666, 2675, 2684, 2695, 2703, 2712]

private def ends160 : List ℕ :=
  [2723, 2741, 2772, 2821, 2883, 2913, 2929, 2938]

private def ends168 : List ℕ :=
  [2946, 2954, 2966, 2987, 3025, 3089, 3192, 3358]

private def ends176 : List ℕ :=
  [3429, 3466, 3487, 3501, 3511, 3519, 3527, 3536]

private def ends184 : List ℕ :=
  [3545, 3556, 3567, 3577, 3586, 3594, 3602, 3611]

private def ends192 : List ℕ :=
  [3622, 3638, 3665, 3710, 3784, 3819, 3840, 3854]

private def ends200 : List ℕ :=
  [3864, 3873, 3881, 3890, 3900, 3911, 3924, 3938]

private def ends208 : List ℕ :=
  [3953, 3967, 3980, 3992, 4003, 4013, 4023, 4032]

private def ends216 : List ℕ :=
  [4041, 4050, 4059, 4068, 4077, 4087, 4097, 4108]

private def ends224 : List ℕ :=
  [4119, 4131, 4143, 4154, 4165, 4176, 4186, 4196]

private def ends232 : List ℕ :=
  [4205, 4214, 4223, 4232, 4241, 4250, 4259, 4268]

private def ends240 : List ℕ :=
  [4277, 4287, 4297, 4307, 4317, 4328, 4339, 4350]

private def ends248 : List ℕ :=
  [4360, 4370, 4380, 4390, 4399, 4408, 4417, 4426]

private def ends256 : List ℕ :=
  [4435, 4444, 4453, 4462, 4471, 4480, 4489, 4499]

private def ends264 : List ℕ :=
  [4509, 4519, 4529, 4539, 4549, 4559, 4569, 4579]

private theorem checked136 :
    check logs polys 2462 (fourier 2462) ends136 2538 = true := by
  decide +kernel

private theorem checked144 :
    check logs polys 2538 (fourier 2538) ends144 2639 = true := by
  decide +kernel

private theorem checked152 :
    check logs polys 2639 (fourier 2639) ends152 2712 = true := by
  decide +kernel

private theorem checked160 :
    check logs polys 2712 (fourier 2712) ends160 2938 = true := by
  decide +kernel

private theorem checked168 :
    check logs polys 2938 (fourier 2938) ends168 3358 = true := by
  decide +kernel

private theorem checked176 :
    check logs polys 3358 (fourier 3358) ends176 3536 = true := by
  decide +kernel

private theorem checked184 :
    check logs polys 3536 (fourier 3536) ends184 3611 = true := by
  decide +kernel

private theorem checked192 :
    check logs polys 3611 (fourier 3611) ends192 3854 = true := by
  decide +kernel

private theorem checked200 :
    check logs polys 3854 (fourier 3854) ends200 3938 = true := by
  decide +kernel

private theorem checked208 :
    check logs polys 3938 (fourier 3938) ends208 4032 = true := by
  decide +kernel

private theorem checked216 :
    check logs polys 4032 (fourier 4032) ends216 4108 = true := by
  decide +kernel

private theorem checked224 :
    check logs polys 4108 (fourier 4108) ends224 4196 = true := by
  decide +kernel

private theorem checked232 :
    check logs polys 4196 (fourier 4196) ends232 4268 = true := by
  decide +kernel

private theorem checked240 :
    check logs polys 4268 (fourier 4268) ends240 4350 = true := by
  decide +kernel

private theorem checked248 :
    check logs polys 4350 (fourier 4350) ends248 4426 = true := by
  decide +kernel

private theorem checked256 :
    check logs polys 4426 (fourier 4426) ends256 4499 = true := by
  decide +kernel

private theorem checked264 :
    check logs polys 4499 (fourier 4499) ends264 4579 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `2462` and `4579`. -/
public def panels02 : Panels 2462 4579 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends136 checked136) (Panels.block ends144 checked144))
          (Panels.join (Panels.block ends152 checked152) (Panels.block ends160 checked160)))
        (Panels.join
          (Panels.join (Panels.block ends168 checked168) (Panels.block ends176 checked176))
          (Panels.join (Panels.block ends184 checked184) (Panels.block ends192 checked192))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends200 checked200) (Panels.block ends208 checked208))
          (Panels.join (Panels.block ends216 checked216) (Panels.block ends224 checked224)))
        (Panels.join
          (Panels.join (Panels.block ends232 checked232) (Panels.block ends240 checked240))
          (Panels.join
            (Panels.block ends248 checked248)
            (Panels.join
              (Panels.block ends256 checked256)
              (Panels.block ends264 checked264))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
