/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 28

The intervals cover scaled abscissae from `61698` to `66756`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3688 : List ℕ :=
  [61726, 61753, 61779, 61804, 61829, 61853, 61877, 61901]

private def ends3696 : List ℕ :=
  [61925, 61949, 61973, 61997, 62020, 62044, 62068, 62092]

private def ends3704 : List ℕ :=
  [62116, 62140, 62164, 62188, 62212, 62236, 62260, 62284]

private def ends3712 : List ℕ :=
  [62308, 62332, 62356, 62380, 62404, 62428, 62452, 62476]

private def ends3720 : List ℕ :=
  [62500, 62524, 62548, 62572, 62596, 62620, 62644, 62668]

private def ends3728 : List ℕ :=
  [62692, 62716, 62740, 62764, 62788, 62813, 62838, 62863]

private def ends3736 : List ℕ :=
  [62888, 62913, 62938, 62963, 62988, 63013, 63038, 63064]

private def ends3744 : List ℕ :=
  [63089, 63115, 63140, 63165, 63190, 63215, 63240, 63265]

private def ends3752 : List ℕ :=
  [63290, 63315, 63340, 63365, 63390, 63415, 63440, 63466]

private def ends3760 : List ℕ :=
  [63492, 63518, 63545, 63572, 63600, 63628, 63657, 63686]

private def ends3768 : List ℕ :=
  [63715, 63744, 63773, 63802, 63830, 63858, 63885, 63911]

private def ends3776 : List ℕ :=
  [63936, 63961, 63986, 64011, 64037, 64065, 64095, 64130]

private def ends3784 : List ℕ :=
  [64172, 64225, 64295, 64393, 64538, 64754, 65038, 65214]

private def ends3792 : List ℕ :=
  [65337, 65424, 65487, 65534, 65569, 65597, 65622, 65648]

private def ends3800 : List ℕ :=
  [65675, 65708, 65752, 65815, 65907, 66052, 66141, 66206]

private def ends3808 : List ℕ :=
  [66256, 66296, 66330, 66360, 66387, 66413, 66440, 66467]

private def ends3816 : List ℕ :=
  [66496, 66527, 66560, 66595, 66633, 66673, 66714, 66756]

private theorem checked3688 :
    check logs polys 61698 (fourier 61698) ends3688 61901 = true := by
  decide +kernel

private theorem checked3696 :
    check logs polys 61901 (fourier 61901) ends3696 62092 = true := by
  decide +kernel

private theorem checked3704 :
    check logs polys 62092 (fourier 62092) ends3704 62284 = true := by
  decide +kernel

private theorem checked3712 :
    check logs polys 62284 (fourier 62284) ends3712 62476 = true := by
  decide +kernel

private theorem checked3720 :
    check logs polys 62476 (fourier 62476) ends3720 62668 = true := by
  decide +kernel

private theorem checked3728 :
    check logs polys 62668 (fourier 62668) ends3728 62863 = true := by
  decide +kernel

private theorem checked3736 :
    check logs polys 62863 (fourier 62863) ends3736 63064 = true := by
  decide +kernel

private theorem checked3744 :
    check logs polys 63064 (fourier 63064) ends3744 63265 = true := by
  decide +kernel

private theorem checked3752 :
    check logs polys 63265 (fourier 63265) ends3752 63466 = true := by
  decide +kernel

private theorem checked3760 :
    check logs polys 63466 (fourier 63466) ends3760 63686 = true := by
  decide +kernel

private theorem checked3768 :
    check logs polys 63686 (fourier 63686) ends3768 63911 = true := by
  decide +kernel

private theorem checked3776 :
    check logs polys 63911 (fourier 63911) ends3776 64130 = true := by
  decide +kernel

private theorem checked3784 :
    check logs polys 64130 (fourier 64130) ends3784 65214 = true := by
  decide +kernel

private theorem checked3792 :
    check logs polys 65214 (fourier 65214) ends3792 65648 = true := by
  decide +kernel

private theorem checked3800 :
    check logs polys 65648 (fourier 65648) ends3800 66206 = true := by
  decide +kernel

private theorem checked3808 :
    check logs polys 66206 (fourier 66206) ends3808 66467 = true := by
  decide +kernel

private theorem checked3816 :
    check logs polys 66467 (fourier 66467) ends3816 66756 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `61698` and `66756`. -/
public def panels28 : Panels 61698 66756 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3688 checked3688)
            (Panels.block ends3696 checked3696))
          (Panels.join
            (Panels.block ends3704 checked3704)
            (Panels.block ends3712 checked3712)))
        (Panels.join
          (Panels.join
            (Panels.block ends3720 checked3720)
            (Panels.block ends3728 checked3728))
          (Panels.join
            (Panels.block ends3736 checked3736)
            (Panels.block ends3744 checked3744))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3752 checked3752)
            (Panels.block ends3760 checked3760))
          (Panels.join
            (Panels.block ends3768 checked3768)
            (Panels.block ends3776 checked3776)))
        (Panels.join
          (Panels.join
            (Panels.block ends3784 checked3784)
            (Panels.block ends3792 checked3792))
          (Panels.join
            (Panels.block ends3800 checked3800)
            (Panels.join
              (Panels.block ends3808 checked3808)
              (Panels.block ends3816 checked3816))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
