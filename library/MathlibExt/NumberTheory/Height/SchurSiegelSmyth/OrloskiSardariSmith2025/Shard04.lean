/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 4

The intervals cover scaled abscissae from `7351` to `8582`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends408 : List ℕ :=
  [7359, 7367, 7375, 7383, 7391, 7399, 7407, 7415]

private def ends416 : List ℕ :=
  [7423, 7431, 7439, 7447, 7455, 7463, 7471, 7479]

private def ends424 : List ℕ :=
  [7487, 7495, 7503, 7511, 7519, 7527, 7535, 7543]

private def ends432 : List ℕ :=
  [7551, 7559, 7567, 7575, 7583, 7591, 7599, 7607]

private def ends440 : List ℕ :=
  [7615, 7623, 7631, 7639, 7647, 7655, 7663, 7671]

private def ends448 : List ℕ :=
  [7679, 7687, 7695, 7703, 7711, 7719, 7727, 7736]

private def ends456 : List ℕ :=
  [7745, 7754, 7764, 7775, 7788, 7802, 7814, 7824]

private def ends464 : List ℕ :=
  [7833, 7842, 7850, 7858, 7866, 7874, 7882, 7890]

private def ends472 : List ℕ :=
  [7898, 7906, 7915, 7924, 7933, 7942, 7952, 7962]

private def ends480 : List ℕ :=
  [7973, 7985, 7998, 8011, 8022, 8032, 8041, 8049]

private def ends488 : List ℕ :=
  [8057, 8065, 8073, 8082, 8091, 8100, 8110, 8120]

private def ends496 : List ℕ :=
  [8130, 8141, 8152, 8162, 8172, 8182, 8192, 8201]

private def ends504 : List ℕ :=
  [8210, 8219, 8227, 8235, 8243, 8251, 8259, 8267]

private def ends512 : List ℕ :=
  [8276, 8285, 8294, 8304, 8314, 8324, 8334, 8344]

private def ends520 : List ℕ :=
  [8354, 8364, 8374, 8384, 8393, 8402, 8411, 8419]

private def ends528 : List ℕ :=
  [8427, 8435, 8443, 8451, 8460, 8469, 8478, 8488]

private def ends536 : List ℕ :=
  [8499, 8511, 8523, 8536, 8549, 8561, 8572, 8582]

private theorem checked408 :
    check logs polys 7351 (fourier 7351) ends408 7415 = true := by
  decide +kernel

private theorem checked416 :
    check logs polys 7415 (fourier 7415) ends416 7479 = true := by
  decide +kernel

private theorem checked424 :
    check logs polys 7479 (fourier 7479) ends424 7543 = true := by
  decide +kernel

private theorem checked432 :
    check logs polys 7543 (fourier 7543) ends432 7607 = true := by
  decide +kernel

private theorem checked440 :
    check logs polys 7607 (fourier 7607) ends440 7671 = true := by
  decide +kernel

private theorem checked448 :
    check logs polys 7671 (fourier 7671) ends448 7736 = true := by
  decide +kernel

private theorem checked456 :
    check logs polys 7736 (fourier 7736) ends456 7824 = true := by
  decide +kernel

private theorem checked464 :
    check logs polys 7824 (fourier 7824) ends464 7890 = true := by
  decide +kernel

private theorem checked472 :
    check logs polys 7890 (fourier 7890) ends472 7962 = true := by
  decide +kernel

private theorem checked480 :
    check logs polys 7962 (fourier 7962) ends480 8049 = true := by
  decide +kernel

private theorem checked488 :
    check logs polys 8049 (fourier 8049) ends488 8120 = true := by
  decide +kernel

private theorem checked496 :
    check logs polys 8120 (fourier 8120) ends496 8201 = true := by
  decide +kernel

private theorem checked504 :
    check logs polys 8201 (fourier 8201) ends504 8267 = true := by
  decide +kernel

private theorem checked512 :
    check logs polys 8267 (fourier 8267) ends512 8344 = true := by
  decide +kernel

private theorem checked520 :
    check logs polys 8344 (fourier 8344) ends520 8419 = true := by
  decide +kernel

private theorem checked528 :
    check logs polys 8419 (fourier 8419) ends528 8488 = true := by
  decide +kernel

private theorem checked536 :
    check logs polys 8488 (fourier 8488) ends536 8582 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `7351` and `8582`. -/
public def panels04 : Panels 7351 8582 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends408 checked408) (Panels.block ends416 checked416))
          (Panels.join (Panels.block ends424 checked424) (Panels.block ends432 checked432)))
        (Panels.join
          (Panels.join (Panels.block ends440 checked440) (Panels.block ends448 checked448))
          (Panels.join (Panels.block ends456 checked456) (Panels.block ends464 checked464))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends472 checked472) (Panels.block ends480 checked480))
          (Panels.join (Panels.block ends488 checked488) (Panels.block ends496 checked496)))
        (Panels.join
          (Panels.join (Panels.block ends504 checked504) (Panels.block ends512 checked512))
          (Panels.join
            (Panels.block ends520 checked520)
            (Panels.join
              (Panels.block ends528 checked528)
              (Panels.block ends536 checked536))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
