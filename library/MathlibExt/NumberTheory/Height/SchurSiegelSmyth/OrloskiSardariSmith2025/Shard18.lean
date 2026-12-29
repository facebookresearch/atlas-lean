/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 18

The intervals cover scaled abscissae from `33412` to `34103`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2320 : List ℕ :=
  [33417, 33422, 33427, 33432, 33436, 33440, 33444, 33448]

private def ends2328 : List ℕ :=
  [33452, 33456, 33460, 33464, 33468, 33472, 33476, 33480]

private def ends2336 : List ℕ :=
  [33484, 33488, 33492, 33496, 33500, 33504, 33508, 33512]

private def ends2344 : List ℕ :=
  [33516, 33520, 33524, 33528, 33532, 33537, 33542, 33547]

private def ends2352 : List ℕ :=
  [33552, 33557, 33562, 33567, 33572, 33577, 33582, 33587]

private def ends2360 : List ℕ :=
  [33592, 33597, 33602, 33607, 33612, 33617, 33622, 33627]

private def ends2368 : List ℕ :=
  [33632, 33637, 33642, 33647, 33652, 33657, 33662, 33667]

private def ends2376 : List ℕ :=
  [33672, 33677, 33682, 33687, 33692, 33697, 33702, 33707]

private def ends2384 : List ℕ :=
  [33712, 33717, 33722, 33727, 33732, 33737, 33742, 33747]

private def ends2392 : List ℕ :=
  [33752, 33757, 33762, 33767, 33772, 33777, 33782, 33787]

private def ends2400 : List ℕ :=
  [33792, 33797, 33802, 33807, 33812, 33817, 33822, 33827]

private def ends2408 : List ℕ :=
  [33832, 33837, 33842, 33847, 33852, 33857, 33862, 33867]

private def ends2416 : List ℕ :=
  [33873, 33878, 33883, 33888, 33893, 33899, 33905, 33911]

private def ends2424 : List ℕ :=
  [33917, 33923, 33929, 33935, 33941, 33947, 33953, 33959]

private def ends2432 : List ℕ :=
  [33965, 33971, 33977, 33983, 33989, 33995, 34001, 34007]

private def ends2440 : List ℕ :=
  [34013, 34019, 34025, 34031, 34037, 34043, 34049, 34055]

private def ends2448 : List ℕ :=
  [34061, 34067, 34073, 34079, 34085, 34091, 34097, 34103]

private theorem checked2320 :
    check logs polys 33412 (fourier 33412) ends2320 33448 = true := by
  decide +kernel

private theorem checked2328 :
    check logs polys 33448 (fourier 33448) ends2328 33480 = true := by
  decide +kernel

private theorem checked2336 :
    check logs polys 33480 (fourier 33480) ends2336 33512 = true := by
  decide +kernel

private theorem checked2344 :
    check logs polys 33512 (fourier 33512) ends2344 33547 = true := by
  decide +kernel

private theorem checked2352 :
    check logs polys 33547 (fourier 33547) ends2352 33587 = true := by
  decide +kernel

private theorem checked2360 :
    check logs polys 33587 (fourier 33587) ends2360 33627 = true := by
  decide +kernel

private theorem checked2368 :
    check logs polys 33627 (fourier 33627) ends2368 33667 = true := by
  decide +kernel

private theorem checked2376 :
    check logs polys 33667 (fourier 33667) ends2376 33707 = true := by
  decide +kernel

private theorem checked2384 :
    check logs polys 33707 (fourier 33707) ends2384 33747 = true := by
  decide +kernel

private theorem checked2392 :
    check logs polys 33747 (fourier 33747) ends2392 33787 = true := by
  decide +kernel

private theorem checked2400 :
    check logs polys 33787 (fourier 33787) ends2400 33827 = true := by
  decide +kernel

private theorem checked2408 :
    check logs polys 33827 (fourier 33827) ends2408 33867 = true := by
  decide +kernel

private theorem checked2416 :
    check logs polys 33867 (fourier 33867) ends2416 33911 = true := by
  decide +kernel

private theorem checked2424 :
    check logs polys 33911 (fourier 33911) ends2424 33959 = true := by
  decide +kernel

private theorem checked2432 :
    check logs polys 33959 (fourier 33959) ends2432 34007 = true := by
  decide +kernel

private theorem checked2440 :
    check logs polys 34007 (fourier 34007) ends2440 34055 = true := by
  decide +kernel

private theorem checked2448 :
    check logs polys 34055 (fourier 34055) ends2448 34103 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `33412` and `34103`. -/
public def panels18 : Panels 33412 34103 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2320 checked2320)
            (Panels.block ends2328 checked2328))
          (Panels.join
            (Panels.block ends2336 checked2336)
            (Panels.block ends2344 checked2344)))
        (Panels.join
          (Panels.join
            (Panels.block ends2352 checked2352)
            (Panels.block ends2360 checked2360))
          (Panels.join
            (Panels.block ends2368 checked2368)
            (Panels.block ends2376 checked2376))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2384 checked2384)
            (Panels.block ends2392 checked2392))
          (Panels.join
            (Panels.block ends2400 checked2400)
            (Panels.block ends2408 checked2408)))
        (Panels.join
          (Panels.join
            (Panels.block ends2416 checked2416)
            (Panels.block ends2424 checked2424))
          (Panels.join
            (Panels.block ends2432 checked2432)
            (Panels.join
              (Panels.block ends2440 checked2440)
              (Panels.block ends2448 checked2448))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
