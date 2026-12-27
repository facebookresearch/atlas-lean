/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 24

The intervals cover scaled abscissae from `47298` to `49914`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3144 : List ℕ :=
  [47323, 47347, 47371, 47393, 47414, 47433, 47451, 47467]

private def ends3152 : List ℕ :=
  [47483, 47498, 47514, 47531, 47550, 47573, 47602, 47641]

private def ends3160 : List ℕ :=
  [47696, 47784, 47836, 47873, 47901, 47923, 47942, 47958]

private def ends3168 : List ℕ :=
  [47974, 47990, 48006, 48023, 48042, 48062, 48084, 48108]

private def ends3176 : List ℕ :=
  [48133, 48158, 48183, 48207, 48230, 48252, 48273, 48293]

private def ends3184 : List ℕ :=
  [48311, 48329, 48346, 48362, 48378, 48394, 48410, 48426]

private def ends3192 : List ℕ :=
  [48442, 48458, 48475, 48493, 48511, 48530, 48549, 48569]

private def ends3200 : List ℕ :=
  [48589, 48609, 48629, 48649, 48668, 48687, 48705, 48722]

private def ends3208 : List ℕ :=
  [48738, 48754, 48769, 48784, 48798, 48812, 48826, 48840]

private def ends3216 : List ℕ :=
  [48855, 48871, 48889, 48909, 48931, 48953, 48977, 48998]

private def ends3224 : List ℕ :=
  [49018, 49037, 49055, 49072, 49088, 49103, 49118, 49133]

private def ends3232 : List ℕ :=
  [49148, 49163, 49178, 49193, 49208, 49223, 49239, 49255]

private def ends3240 : List ℕ :=
  [49271, 49287, 49303, 49319, 49335, 49351, 49368, 49385]

private def ends3248 : List ℕ :=
  [49401, 49417, 49433, 49449, 49465, 49481, 49497, 49513]

private def ends3256 : List ℕ :=
  [49529, 49545, 49561, 49577, 49593, 49609, 49625, 49642]

private def ends3264 : List ℕ :=
  [49659, 49676, 49693, 49710, 49727, 49744, 49761, 49778]

private def ends3272 : List ℕ :=
  [49795, 49812, 49829, 49846, 49863, 49880, 49897, 49914]

private theorem checked3144 :
    check logs polys 47298 (fourier 47298) ends3144 47467 = true := by
  decide +kernel

private theorem checked3152 :
    check logs polys 47467 (fourier 47467) ends3152 47641 = true := by
  decide +kernel

private theorem checked3160 :
    check logs polys 47641 (fourier 47641) ends3160 47958 = true := by
  decide +kernel

private theorem checked3168 :
    check logs polys 47958 (fourier 47958) ends3168 48108 = true := by
  decide +kernel

private theorem checked3176 :
    check logs polys 48108 (fourier 48108) ends3176 48293 = true := by
  decide +kernel

private theorem checked3184 :
    check logs polys 48293 (fourier 48293) ends3184 48426 = true := by
  decide +kernel

private theorem checked3192 :
    check logs polys 48426 (fourier 48426) ends3192 48569 = true := by
  decide +kernel

private theorem checked3200 :
    check logs polys 48569 (fourier 48569) ends3200 48722 = true := by
  decide +kernel

private theorem checked3208 :
    check logs polys 48722 (fourier 48722) ends3208 48840 = true := by
  decide +kernel

private theorem checked3216 :
    check logs polys 48840 (fourier 48840) ends3216 48998 = true := by
  decide +kernel

private theorem checked3224 :
    check logs polys 48998 (fourier 48998) ends3224 49133 = true := by
  decide +kernel

private theorem checked3232 :
    check logs polys 49133 (fourier 49133) ends3232 49255 = true := by
  decide +kernel

private theorem checked3240 :
    check logs polys 49255 (fourier 49255) ends3240 49385 = true := by
  decide +kernel

private theorem checked3248 :
    check logs polys 49385 (fourier 49385) ends3248 49513 = true := by
  decide +kernel

private theorem checked3256 :
    check logs polys 49513 (fourier 49513) ends3256 49642 = true := by
  decide +kernel

private theorem checked3264 :
    check logs polys 49642 (fourier 49642) ends3264 49778 = true := by
  decide +kernel

private theorem checked3272 :
    check logs polys 49778 (fourier 49778) ends3272 49914 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `47298` and `49914`. -/
public def panels24 : Panels 47298 49914 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3144 checked3144)
            (Panels.block ends3152 checked3152))
          (Panels.join
            (Panels.block ends3160 checked3160)
            (Panels.block ends3168 checked3168)))
        (Panels.join
          (Panels.join
            (Panels.block ends3176 checked3176)
            (Panels.block ends3184 checked3184))
          (Panels.join
            (Panels.block ends3192 checked3192)
            (Panels.block ends3200 checked3200))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3208 checked3208)
            (Panels.block ends3216 checked3216))
          (Panels.join
            (Panels.block ends3224 checked3224)
            (Panels.block ends3232 checked3232)))
        (Panels.join
          (Panels.join
            (Panels.block ends3240 checked3240)
            (Panels.block ends3248 checked3248))
          (Panels.join
            (Panels.block ends3256 checked3256)
            (Panels.join
              (Panels.block ends3264 checked3264)
              (Panels.block ends3272 checked3272))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
