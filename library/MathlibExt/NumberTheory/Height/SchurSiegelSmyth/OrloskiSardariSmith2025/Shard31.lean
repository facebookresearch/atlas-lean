/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 31

The intervals cover scaled abscissae from `77347` to `82794`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends4096 : List ℕ :=
  [77383, 77419, 77454, 77489, 77524, 77559, 77594, 77629]

private def ends4104 : List ℕ :=
  [77664, 77700, 77736, 77772, 77808, 77845, 77882, 77919]

private def ends4112 : List ℕ :=
  [77956, 77994, 78032, 78070, 78108, 78147, 78185, 78224]

private def ends4120 : List ℕ :=
  [78263, 78301, 78340, 78378, 78416, 78454, 78491, 78528]

private def ends4128 : List ℕ :=
  [78565, 78602, 78639, 78676, 78712, 78748, 78784, 78820]

private def ends4136 : List ℕ :=
  [78856, 78892, 78928, 78964, 79000, 79037, 79074, 79111]

private def ends4144 : List ℕ :=
  [79148, 79185, 79223, 79261, 79299, 79338, 79377, 79416]

private def ends4152 : List ℕ :=
  [79455, 79494, 79534, 79574, 79614, 79654, 79694, 79734]

private def ends4160 : List ℕ :=
  [79773, 79812, 79851, 79890, 79929, 79967, 80005, 80043]

private def ends4168 : List ℕ :=
  [80080, 80117, 80154, 80191, 80228, 80265, 80302, 80340]

private def ends4176 : List ℕ :=
  [80378, 80417, 80457, 80498, 80540, 80584, 80630, 80679]

private def ends4184 : List ℕ :=
  [80731, 80788, 80851, 80923, 80990, 81051, 81107, 81159]

private def ends4192 : List ℕ :=
  [81207, 81253, 81297, 81339, 81380, 81420, 81459, 81498]

private def ends4200 : List ℕ :=
  [81536, 81574, 81612, 81650, 81689, 81728, 81767, 81806]

private def ends4208 : List ℕ :=
  [81846, 81886, 81927, 81968, 82009, 82050, 82092, 82134]

private def ends4216 : List ℕ :=
  [82176, 82218, 82260, 82302, 82344, 82386, 82428, 82470]

private def ends4224 : List ℕ :=
  [82511, 82552, 82593, 82634, 82674, 82714, 82754, 82794]

private theorem checked4096 :
    check logs polys 77347 (fourier 77347) ends4096 77629 = true := by
  decide +kernel

private theorem checked4104 :
    check logs polys 77629 (fourier 77629) ends4104 77919 = true := by
  decide +kernel

private theorem checked4112 :
    check logs polys 77919 (fourier 77919) ends4112 78224 = true := by
  decide +kernel

private theorem checked4120 :
    check logs polys 78224 (fourier 78224) ends4120 78528 = true := by
  decide +kernel

private theorem checked4128 :
    check logs polys 78528 (fourier 78528) ends4128 78820 = true := by
  decide +kernel

private theorem checked4136 :
    check logs polys 78820 (fourier 78820) ends4136 79111 = true := by
  decide +kernel

private theorem checked4144 :
    check logs polys 79111 (fourier 79111) ends4144 79416 = true := by
  decide +kernel

private theorem checked4152 :
    check logs polys 79416 (fourier 79416) ends4152 79734 = true := by
  decide +kernel

private theorem checked4160 :
    check logs polys 79734 (fourier 79734) ends4160 80043 = true := by
  decide +kernel

private theorem checked4168 :
    check logs polys 80043 (fourier 80043) ends4168 80340 = true := by
  decide +kernel

private theorem checked4176 :
    check logs polys 80340 (fourier 80340) ends4176 80679 = true := by
  decide +kernel

private theorem checked4184 :
    check logs polys 80679 (fourier 80679) ends4184 81159 = true := by
  decide +kernel

private theorem checked4192 :
    check logs polys 81159 (fourier 81159) ends4192 81498 = true := by
  decide +kernel

private theorem checked4200 :
    check logs polys 81498 (fourier 81498) ends4200 81806 = true := by
  decide +kernel

private theorem checked4208 :
    check logs polys 81806 (fourier 81806) ends4208 82134 = true := by
  decide +kernel

private theorem checked4216 :
    check logs polys 82134 (fourier 82134) ends4216 82470 = true := by
  decide +kernel

private theorem checked4224 :
    check logs polys 82470 (fourier 82470) ends4224 82794 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `77347` and `82794`. -/
public def panels31 : Panels 77347 82794 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends4096 checked4096)
            (Panels.block ends4104 checked4104))
          (Panels.join
            (Panels.block ends4112 checked4112)
            (Panels.block ends4120 checked4120)))
        (Panels.join
          (Panels.join
            (Panels.block ends4128 checked4128)
            (Panels.block ends4136 checked4136))
          (Panels.join
            (Panels.block ends4144 checked4144)
            (Panels.block ends4152 checked4152))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends4160 checked4160)
            (Panels.block ends4168 checked4168))
          (Panels.join
            (Panels.block ends4176 checked4176)
            (Panels.block ends4184 checked4184)))
        (Panels.join
          (Panels.join
            (Panels.block ends4192 checked4192)
            (Panels.block ends4200 checked4200))
          (Panels.join
            (Panels.block ends4208 checked4208)
            (Panels.join
              (Panels.block ends4216 checked4216)
              (Panels.block ends4224 checked4224))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
