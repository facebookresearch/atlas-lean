/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 11

The intervals cover scaled abscissae from `22871` to `24195`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1360 : List ℕ :=
  [22879, 22887, 22895, 22903, 22911, 22919, 22927, 22936]

private def ends1368 : List ℕ :=
  [22945, 22954, 22964, 22975, 22986, 22998, 23010, 23022]

private def ends1376 : List ℕ :=
  [23033, 23044, 23054, 23063, 23071, 23079, 23087, 23095]

private def ends1384 : List ℕ :=
  [23104, 23114, 23127, 23145, 23171, 23212, 23236, 23253]

private def ends1392 : List ℕ :=
  [23266, 23276, 23284, 23292, 23300, 23308, 23316, 23325]

private def ends1400 : List ℕ :=
  [23335, 23346, 23357, 23369, 23380, 23391, 23402, 23412]

private def ends1408 : List ℕ :=
  [23422, 23431, 23440, 23449, 23457, 23465, 23473, 23481]

private def ends1416 : List ℕ :=
  [23489, 23497, 23505, 23513, 23521, 23530, 23539, 23548]

private def ends1424 : List ℕ :=
  [23557, 23566, 23575, 23584, 23593, 23602, 23611, 23619]

private def ends1432 : List ℕ :=
  [23627, 23635, 23643, 23651, 23659, 23667, 23675, 23683]

private def ends1440 : List ℕ :=
  [23691, 23699, 23707, 23715, 23723, 23731, 23739, 23747]

private def ends1448 : List ℕ :=
  [23755, 23763, 23771, 23779, 23787, 23795, 23803, 23811]

private def ends1456 : List ℕ :=
  [23819, 23827, 23835, 23843, 23851, 23859, 23867, 23875]

private def ends1464 : List ℕ :=
  [23883, 23891, 23899, 23907, 23915, 23923, 23931, 23939]

private def ends1472 : List ℕ :=
  [23947, 23955, 23963, 23971, 23979, 23987, 23995, 24003]

private def ends1480 : List ℕ :=
  [24011, 24019, 24027, 24035, 24043, 24051, 24059, 24067]

private def ends1488 : List ℕ :=
  [24075, 24083, 24091, 24099, 24107, 24115, 24123, 24131]

private def ends1496 : List ℕ :=
  [24139, 24147, 24155, 24163, 24171, 24179, 24187, 24195]

private theorem checked1360 :
    check logs polys 22871 (fourier 22871) ends1360 22936 = true := by
  decide +kernel

private theorem checked1368 :
    check logs polys 22936 (fourier 22936) ends1368 23022 = true := by
  decide +kernel

private theorem checked1376 :
    check logs polys 23022 (fourier 23022) ends1376 23095 = true := by
  decide +kernel

private theorem checked1384 :
    check logs polys 23095 (fourier 23095) ends1384 23253 = true := by
  decide +kernel

private theorem checked1392 :
    check logs polys 23253 (fourier 23253) ends1392 23325 = true := by
  decide +kernel

private theorem checked1400 :
    check logs polys 23325 (fourier 23325) ends1400 23412 = true := by
  decide +kernel

private theorem checked1408 :
    check logs polys 23412 (fourier 23412) ends1408 23481 = true := by
  decide +kernel

private theorem checked1416 :
    check logs polys 23481 (fourier 23481) ends1416 23548 = true := by
  decide +kernel

private theorem checked1424 :
    check logs polys 23548 (fourier 23548) ends1424 23619 = true := by
  decide +kernel

private theorem checked1432 :
    check logs polys 23619 (fourier 23619) ends1432 23683 = true := by
  decide +kernel

private theorem checked1440 :
    check logs polys 23683 (fourier 23683) ends1440 23747 = true := by
  decide +kernel

private theorem checked1448 :
    check logs polys 23747 (fourier 23747) ends1448 23811 = true := by
  decide +kernel

private theorem checked1456 :
    check logs polys 23811 (fourier 23811) ends1456 23875 = true := by
  decide +kernel

private theorem checked1464 :
    check logs polys 23875 (fourier 23875) ends1464 23939 = true := by
  decide +kernel

private theorem checked1472 :
    check logs polys 23939 (fourier 23939) ends1472 24003 = true := by
  decide +kernel

private theorem checked1480 :
    check logs polys 24003 (fourier 24003) ends1480 24067 = true := by
  decide +kernel

private theorem checked1488 :
    check logs polys 24067 (fourier 24067) ends1488 24131 = true := by
  decide +kernel

private theorem checked1496 :
    check logs polys 24131 (fourier 24131) ends1496 24195 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `22871` and `24195`. -/
public def panels11 : Panels 22871 24195 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1360 checked1360)
            (Panels.block ends1368 checked1368))
          (Panels.join
            (Panels.block ends1376 checked1376)
            (Panels.block ends1384 checked1384)))
        (Panels.join
          (Panels.join
            (Panels.block ends1392 checked1392)
            (Panels.block ends1400 checked1400))
          (Panels.join
            (Panels.block ends1408 checked1408)
            (Panels.join
              (Panels.block ends1416 checked1416)
              (Panels.block ends1424 checked1424)))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1432 checked1432)
            (Panels.block ends1440 checked1440))
          (Panels.join
            (Panels.block ends1448 checked1448)
            (Panels.block ends1456 checked1456)))
        (Panels.join
          (Panels.join
            (Panels.block ends1464 checked1464)
            (Panels.block ends1472 checked1472))
          (Panels.join
            (Panels.block ends1480 checked1480)
            (Panels.join
              (Panels.block ends1488 checked1488)
              (Panels.block ends1496 checked1496))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
