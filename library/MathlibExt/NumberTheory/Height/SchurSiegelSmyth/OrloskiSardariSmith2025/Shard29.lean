/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 29

The intervals cover scaled abscissae from `66756` to `71112`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3824 : List ℕ :=
  [66798, 66839, 66879, 66918, 66955, 66991, 67025, 67058]

private def ends3832 : List ℕ :=
  [67089, 67119, 67148, 67176, 67204, 67232, 67259, 67287]

private def ends3840 : List ℕ :=
  [67315, 67343, 67372, 67401, 67431, 67462, 67493, 67525]

private def ends3848 : List ℕ :=
  [67558, 67591, 67625, 67659, 67693, 67727, 67761, 67794]

private def ends3856 : List ℕ :=
  [67827, 67859, 67891, 67922, 67952, 67982, 68011, 68040]

private def ends3864 : List ℕ :=
  [68069, 68097, 68125, 68153, 68181, 68209, 68237, 68266]

private def ends3872 : List ℕ :=
  [68295, 68325, 68355, 68386, 68417, 68448, 68480, 68512]

private def ends3880 : List ℕ :=
  [68545, 68578, 68611, 68644, 68677, 68710, 68743, 68775]

private def ends3888 : List ℕ :=
  [68807, 68839, 68870, 68901, 68931, 68961, 68990, 69019]

private def ends3896 : List ℕ :=
  [69048, 69077, 69106, 69135, 69164, 69193, 69222, 69252]

private def ends3904 : List ℕ :=
  [69282, 69312, 69343, 69375, 69407, 69439, 69472, 69505]

private def ends3912 : List ℕ :=
  [69538, 69572, 69606, 69640, 69674, 69707, 69740, 69773]

private def ends3920 : List ℕ :=
  [69805, 69837, 69868, 69899, 69929, 69959, 69989, 70018]

private def ends3928 : List ℕ :=
  [70047, 70076, 70106, 70136, 70166, 70197, 70228, 70260]

private def ends3936 : List ℕ :=
  [70293, 70327, 70362, 70398, 70436, 70475, 70514, 70554]

private def ends3944 : List ℕ :=
  [70593, 70632, 70670, 70707, 70743, 70777, 70810, 70841]

private def ends3952 : List ℕ :=
  [70871, 70901, 70931, 70961, 70993, 71027, 71066, 71112]

private theorem checked3824 :
    check logs polys 66756 (fourier 66756) ends3824 67058 = true := by
  decide +kernel

private theorem checked3832 :
    check logs polys 67058 (fourier 67058) ends3832 67287 = true := by
  decide +kernel

private theorem checked3840 :
    check logs polys 67287 (fourier 67287) ends3840 67525 = true := by
  decide +kernel

private theorem checked3848 :
    check logs polys 67525 (fourier 67525) ends3848 67794 = true := by
  decide +kernel

private theorem checked3856 :
    check logs polys 67794 (fourier 67794) ends3856 68040 = true := by
  decide +kernel

private theorem checked3864 :
    check logs polys 68040 (fourier 68040) ends3864 68266 = true := by
  decide +kernel

private theorem checked3872 :
    check logs polys 68266 (fourier 68266) ends3872 68512 = true := by
  decide +kernel

private theorem checked3880 :
    check logs polys 68512 (fourier 68512) ends3880 68775 = true := by
  decide +kernel

private theorem checked3888 :
    check logs polys 68775 (fourier 68775) ends3888 69019 = true := by
  decide +kernel

private theorem checked3896 :
    check logs polys 69019 (fourier 69019) ends3896 69252 = true := by
  decide +kernel

private theorem checked3904 :
    check logs polys 69252 (fourier 69252) ends3904 69505 = true := by
  decide +kernel

private theorem checked3912 :
    check logs polys 69505 (fourier 69505) ends3912 69773 = true := by
  decide +kernel

private theorem checked3920 :
    check logs polys 69773 (fourier 69773) ends3920 70018 = true := by
  decide +kernel

private theorem checked3928 :
    check logs polys 70018 (fourier 70018) ends3928 70260 = true := by
  decide +kernel

private theorem checked3936 :
    check logs polys 70260 (fourier 70260) ends3936 70554 = true := by
  decide +kernel

private theorem checked3944 :
    check logs polys 70554 (fourier 70554) ends3944 70841 = true := by
  decide +kernel

private theorem checked3952 :
    check logs polys 70841 (fourier 70841) ends3952 71112 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `66756` and `71112`. -/
public def panels29 : Panels 66756 71112 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3824 checked3824)
            (Panels.block ends3832 checked3832))
          (Panels.join
            (Panels.block ends3840 checked3840)
            (Panels.block ends3848 checked3848)))
        (Panels.join
          (Panels.join
            (Panels.block ends3856 checked3856)
            (Panels.block ends3864 checked3864))
          (Panels.join
            (Panels.block ends3872 checked3872)
            (Panels.block ends3880 checked3880))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3888 checked3888)
            (Panels.block ends3896 checked3896))
          (Panels.join
            (Panels.block ends3904 checked3904)
            (Panels.block ends3912 checked3912)))
        (Panels.join
          (Panels.join
            (Panels.block ends3920 checked3920)
            (Panels.block ends3928 checked3928))
          (Panels.join
            (Panels.block ends3936 checked3936)
            (Panels.join
              (Panels.block ends3944 checked3944)
              (Panels.block ends3952 checked3952))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
