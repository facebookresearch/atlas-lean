/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 3

The intervals cover scaled abscissae from `4579` to `7351`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends272 : List ℕ :=
  [4589, 4598, 4607, 4616, 4625, 4634, 4643, 4652]

private def ends280 : List ℕ :=
  [4661, 4670, 4679, 4688, 4697, 4706, 4716, 4726]

private def ends288 : List ℕ :=
  [4736, 4746, 4756, 4766, 4776, 4786, 4795, 4804]

private def ends296 : List ℕ :=
  [4813, 4822, 4831, 4840, 4849, 4858, 4867, 4876]

private def ends304 : List ℕ :=
  [4885, 4894, 4904, 4914, 4924, 4934, 4944, 4954]

private def ends312 : List ℕ :=
  [4964, 4974, 4984, 4993, 5002, 5011, 5020, 5029]

private def ends320 : List ℕ :=
  [5038, 5047, 5056, 5065, 5074, 5084, 5094, 5104]

private def ends328 : List ℕ :=
  [5114, 5124, 5134, 5144, 5154, 5164, 5173, 5182]

private def ends336 : List ℕ :=
  [5191, 5200, 5209, 5218, 5227, 5236, 5246, 5257]

private def ends344 : List ℕ :=
  [5268, 5278, 5287, 5296, 5304, 5313, 5322, 5331]

private def ends352 : List ℕ :=
  [5340, 5350, 5360, 5370, 5380, 5389, 5398, 5407]

private def ends360 : List ℕ :=
  [5416, 5425, 5434, 5445, 5459, 5477, 5503, 5543]

private def ends368 : List ℕ :=
  [5608, 5719, 5900, 6172, 6522, 6738, 6881, 6970]

private def ends376 : List ℕ :=
  [7026, 7062, 7087, 7106, 7120, 7132, 7142, 7151]

private def ends384 : List ℕ :=
  [7160, 7168, 7176, 7184, 7192, 7200, 7209, 7218]

private def ends392 : List ℕ :=
  [7227, 7236, 7245, 7254, 7263, 7271, 7279, 7287]

private def ends400 : List ℕ :=
  [7295, 7303, 7311, 7319, 7327, 7335, 7343, 7351]

private theorem checked272 :
    check logs polys 4579 (fourier 4579) ends272 4652 = true := by
  decide +kernel

private theorem checked280 :
    check logs polys 4652 (fourier 4652) ends280 4726 = true := by
  decide +kernel

private theorem checked288 :
    check logs polys 4726 (fourier 4726) ends288 4804 = true := by
  decide +kernel

private theorem checked296 :
    check logs polys 4804 (fourier 4804) ends296 4876 = true := by
  decide +kernel

private theorem checked304 :
    check logs polys 4876 (fourier 4876) ends304 4954 = true := by
  decide +kernel

private theorem checked312 :
    check logs polys 4954 (fourier 4954) ends312 5029 = true := by
  decide +kernel

private theorem checked320 :
    check logs polys 5029 (fourier 5029) ends320 5104 = true := by
  decide +kernel

private theorem checked328 :
    check logs polys 5104 (fourier 5104) ends328 5182 = true := by
  decide +kernel

private theorem checked336 :
    check logs polys 5182 (fourier 5182) ends336 5257 = true := by
  decide +kernel

private theorem checked344 :
    check logs polys 5257 (fourier 5257) ends344 5331 = true := by
  decide +kernel

private theorem checked352 :
    check logs polys 5331 (fourier 5331) ends352 5407 = true := by
  decide +kernel

private theorem checked360 :
    check logs polys 5407 (fourier 5407) ends360 5543 = true := by
  decide +kernel

private theorem checked368 :
    check logs polys 5543 (fourier 5543) ends368 6970 = true := by
  decide +kernel

private theorem checked376 :
    check logs polys 6970 (fourier 6970) ends376 7151 = true := by
  decide +kernel

private theorem checked384 :
    check logs polys 7151 (fourier 7151) ends384 7218 = true := by
  decide +kernel

private theorem checked392 :
    check logs polys 7218 (fourier 7218) ends392 7287 = true := by
  decide +kernel

private theorem checked400 :
    check logs polys 7287 (fourier 7287) ends400 7351 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `4579` and `7351`. -/
public def panels03 : Panels 4579 7351 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends272 checked272) (Panels.block ends280 checked280))
          (Panels.join (Panels.block ends288 checked288) (Panels.block ends296 checked296)))
        (Panels.join
          (Panels.join (Panels.block ends304 checked304) (Panels.block ends312 checked312))
          (Panels.join (Panels.block ends320 checked320) (Panels.block ends328 checked328))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends336 checked336) (Panels.block ends344 checked344))
          (Panels.join (Panels.block ends352 checked352) (Panels.block ends360 checked360)))
        (Panels.join
          (Panels.join (Panels.block ends368 checked368) (Panels.block ends376 checked376))
          (Panels.join
            (Panels.block ends384 checked384)
            (Panels.join
              (Panels.block ends392 checked392)
              (Panels.block ends400 checked400))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
