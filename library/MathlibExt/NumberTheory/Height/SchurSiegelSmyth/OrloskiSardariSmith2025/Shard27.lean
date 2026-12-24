/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 27

The intervals cover scaled abscissae from `57762` to `61698`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3552 : List ℕ :=
  [57783, 57804, 57825, 57846, 57867, 57889, 57911, 57934]

private def ends3560 : List ℕ :=
  [57959, 57985, 58013, 58044, 58078, 58117, 58151, 58183]

private def ends3568 : List ℕ :=
  [58213, 58241, 58268, 58294, 58319, 58343, 58366, 58388]

private def ends3576 : List ℕ :=
  [58410, 58432, 58453, 58474, 58495, 58516, 58537, 58559]

private def ends3584 : List ℕ :=
  [58581, 58603, 58626, 58649, 58672, 58696, 58721, 58746]

private def ends3592 : List ℕ :=
  [58771, 58797, 58823, 58849, 58876, 58902, 58928, 58954]

private def ends3600 : List ℕ :=
  [58980, 59006, 59031, 59056, 59080, 59104, 59127, 59150]

private def ends3608 : List ℕ :=
  [59173, 59195, 59217, 59239, 59261, 59284, 59307, 59331]

private def ends3616 : List ℕ :=
  [59356, 59382, 59409, 59437, 59466, 59497, 59529, 59563]

private def ends3624 : List ℕ :=
  [59598, 59633, 59669, 59704, 59738, 59771, 59802, 59831]

private def ends3632 : List ℕ :=
  [59858, 59883, 59907, 59930, 59952, 59975, 59999, 60025]

private def ends3640 : List ℕ :=
  [60055, 60091, 60136, 60196, 60278, 60400, 60476, 60533]

private def ends3648 : List ℕ :=
  [60577, 60612, 60641, 60667, 60691, 60714, 60737, 60761]

private def ends3656 : List ℕ :=
  [60786, 60812, 60841, 60872, 60905, 60940, 60977, 61014]

private def ends3664 : List ℕ :=
  [61052, 61089, 61125, 61159, 61192, 61223, 61253, 61281]

private def ends3672 : List ℕ :=
  [61308, 61333, 61357, 61380, 61403, 61426, 61449, 61472]

private def ends3680 : List ℕ :=
  [61495, 61520, 61546, 61574, 61605, 61639, 61669, 61698]

private theorem checked3552 :
    check logs polys 57762 (fourier 57762) ends3552 57934 = true := by
  decide +kernel

private theorem checked3560 :
    check logs polys 57934 (fourier 57934) ends3560 58183 = true := by
  decide +kernel

private theorem checked3568 :
    check logs polys 58183 (fourier 58183) ends3568 58388 = true := by
  decide +kernel

private theorem checked3576 :
    check logs polys 58388 (fourier 58388) ends3576 58559 = true := by
  decide +kernel

private theorem checked3584 :
    check logs polys 58559 (fourier 58559) ends3584 58746 = true := by
  decide +kernel

private theorem checked3592 :
    check logs polys 58746 (fourier 58746) ends3592 58954 = true := by
  decide +kernel

private theorem checked3600 :
    check logs polys 58954 (fourier 58954) ends3600 59150 = true := by
  decide +kernel

private theorem checked3608 :
    check logs polys 59150 (fourier 59150) ends3608 59331 = true := by
  decide +kernel

private theorem checked3616 :
    check logs polys 59331 (fourier 59331) ends3616 59563 = true := by
  decide +kernel

private theorem checked3624 :
    check logs polys 59563 (fourier 59563) ends3624 59831 = true := by
  decide +kernel

private theorem checked3632 :
    check logs polys 59831 (fourier 59831) ends3632 60025 = true := by
  decide +kernel

private theorem checked3640 :
    check logs polys 60025 (fourier 60025) ends3640 60533 = true := by
  decide +kernel

private theorem checked3648 :
    check logs polys 60533 (fourier 60533) ends3648 60761 = true := by
  decide +kernel

private theorem checked3656 :
    check logs polys 60761 (fourier 60761) ends3656 61014 = true := by
  decide +kernel

private theorem checked3664 :
    check logs polys 61014 (fourier 61014) ends3664 61281 = true := by
  decide +kernel

private theorem checked3672 :
    check logs polys 61281 (fourier 61281) ends3672 61472 = true := by
  decide +kernel

private theorem checked3680 :
    check logs polys 61472 (fourier 61472) ends3680 61698 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `57762` and `61698`. -/
public def panels27 : Panels 57762 61698 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3552 checked3552)
            (Panels.block ends3560 checked3560))
          (Panels.join
            (Panels.block ends3568 checked3568)
            (Panels.block ends3576 checked3576)))
        (Panels.join
          (Panels.join
            (Panels.block ends3584 checked3584)
            (Panels.block ends3592 checked3592))
          (Panels.join
            (Panels.block ends3600 checked3600)
            (Panels.block ends3608 checked3608))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3616 checked3616)
            (Panels.block ends3624 checked3624))
          (Panels.join
            (Panels.block ends3632 checked3632)
            (Panels.block ends3640 checked3640)))
        (Panels.join
          (Panels.join
            (Panels.block ends3648 checked3648)
            (Panels.block ends3656 checked3656))
          (Panels.join
            (Panels.block ends3664 checked3664)
            (Panels.join
              (Panels.block ends3672 checked3672)
              (Panels.block ends3680 checked3680))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
