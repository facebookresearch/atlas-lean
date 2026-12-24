/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 15

The intervals cover scaled abscissae from `29138` to `30750`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1912 : List ℕ :=
  [29146, 29154, 29162, 29170, 29178, 29187, 29196, 29205]

private def ends1920 : List ℕ :=
  [29214, 29223, 29232, 29241, 29250, 29259, 29268, 29277]

private def ends1928 : List ℕ :=
  [29286, 29295, 29304, 29313, 29322, 29331, 29340, 29348]

private def ends1936 : List ℕ :=
  [29356, 29364, 29372, 29380, 29388, 29396, 29404, 29412]

private def ends1944 : List ℕ :=
  [29421, 29430, 29439, 29448, 29457, 29466, 29475, 29484]

private def ends1952 : List ℕ :=
  [29493, 29502, 29511, 29520, 29529, 29538, 29547, 29556]

private def ends1960 : List ℕ :=
  [29564, 29572, 29580, 29588, 29596, 29604, 29612, 29620]

private def ends1968 : List ℕ :=
  [29628, 29636, 29644, 29652, 29661, 29670, 29679, 29688]

private def ends1976 : List ℕ :=
  [29697, 29706, 29715, 29725, 29735, 29745, 29756, 29766]

private def ends1984 : List ℕ :=
  [29775, 29783, 29790, 29797, 29804, 29812, 29822, 29834]

private def ends1992 : List ℕ :=
  [29849, 29869, 29897, 29938, 30000, 30094, 30193, 30257]

private def ends2000 : List ℕ :=
  [30301, 30332, 30355, 30373, 30387, 30399, 30409, 30418]

private def ends2008 : List ℕ :=
  [30427, 30435, 30443, 30451, 30459, 30467, 30475, 30483]

private def ends2016 : List ℕ :=
  [30492, 30501, 30510, 30519, 30528, 30537, 30546, 30555]

private def ends2024 : List ℕ :=
  [30564, 30573, 30582, 30590, 30598, 30606, 30614, 30622]

private def ends2032 : List ℕ :=
  [30630, 30638, 30646, 30654, 30662, 30670, 30678, 30686]

private def ends2040 : List ℕ :=
  [30694, 30702, 30710, 30718, 30726, 30734, 30742, 30750]

private theorem checked1912 :
    check logs polys 29138 (fourier 29138) ends1912 29205 = true := by
  decide +kernel

private theorem checked1920 :
    check logs polys 29205 (fourier 29205) ends1920 29277 = true := by
  decide +kernel

private theorem checked1928 :
    check logs polys 29277 (fourier 29277) ends1928 29348 = true := by
  decide +kernel

private theorem checked1936 :
    check logs polys 29348 (fourier 29348) ends1936 29412 = true := by
  decide +kernel

private theorem checked1944 :
    check logs polys 29412 (fourier 29412) ends1944 29484 = true := by
  decide +kernel

private theorem checked1952 :
    check logs polys 29484 (fourier 29484) ends1952 29556 = true := by
  decide +kernel

private theorem checked1960 :
    check logs polys 29556 (fourier 29556) ends1960 29620 = true := by
  decide +kernel

private theorem checked1968 :
    check logs polys 29620 (fourier 29620) ends1968 29688 = true := by
  decide +kernel

private theorem checked1976 :
    check logs polys 29688 (fourier 29688) ends1976 29766 = true := by
  decide +kernel

private theorem checked1984 :
    check logs polys 29766 (fourier 29766) ends1984 29834 = true := by
  decide +kernel

private theorem checked1992 :
    check logs polys 29834 (fourier 29834) ends1992 30257 = true := by
  decide +kernel

private theorem checked2000 :
    check logs polys 30257 (fourier 30257) ends2000 30418 = true := by
  decide +kernel

private theorem checked2008 :
    check logs polys 30418 (fourier 30418) ends2008 30483 = true := by
  decide +kernel

private theorem checked2016 :
    check logs polys 30483 (fourier 30483) ends2016 30555 = true := by
  decide +kernel

private theorem checked2024 :
    check logs polys 30555 (fourier 30555) ends2024 30622 = true := by
  decide +kernel

private theorem checked2032 :
    check logs polys 30622 (fourier 30622) ends2032 30686 = true := by
  decide +kernel

private theorem checked2040 :
    check logs polys 30686 (fourier 30686) ends2040 30750 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `29138` and `30750`. -/
public def panels15 : Panels 29138 30750 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1912 checked1912)
            (Panels.block ends1920 checked1920))
          (Panels.join
            (Panels.block ends1928 checked1928)
            (Panels.block ends1936 checked1936)))
        (Panels.join
          (Panels.join
            (Panels.block ends1944 checked1944)
            (Panels.block ends1952 checked1952))
          (Panels.join
            (Panels.block ends1960 checked1960)
            (Panels.block ends1968 checked1968))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1976 checked1976)
            (Panels.block ends1984 checked1984))
          (Panels.join
            (Panels.block ends1992 checked1992)
            (Panels.block ends2000 checked2000)))
        (Panels.join
          (Panels.join
            (Panels.block ends2008 checked2008)
            (Panels.block ends2016 checked2016))
          (Panels.join
            (Panels.block ends2024 checked2024)
            (Panels.join
              (Panels.block ends2032 checked2032)
              (Panels.block ends2040 checked2040))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
