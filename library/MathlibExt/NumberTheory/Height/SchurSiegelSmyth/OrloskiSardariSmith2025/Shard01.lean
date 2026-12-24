/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 1

The intervals cover scaled abscissae from `0` to `2462`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends0 : List ℕ :=
  [344, 591, 719, 784, 820, 842, 857, 868]

private def ends8 : List ℕ :=
  [878, 887, 897, 908, 921, 936, 953, 971]

private def ends16 : List ℕ :=
  [987, 1001, 1014, 1025, 1035, 1045, 1054, 1063]

private def ends24 : List ℕ :=
  [1073, 1084, 1097, 1112, 1129, 1148, 1168, 1186]

private def ends32 : List ℕ :=
  [1202, 1215, 1226, 1236, 1245, 1254, 1265, 1280]

private def ends40 : List ℕ :=
  [1302, 1345, 1369, 1385, 1396, 1405, 1414, 1424]

private def ends48 : List ℕ :=
  [1436, 1450, 1463, 1476, 1489, 1501, 1513, 1524]

private def ends56 : List ℕ :=
  [1534, 1544, 1553, 1562, 1572, 1583, 1596, 1606]

private def ends64 : List ℕ :=
  [1616, 1626, 1636, 1647, 1658, 1670, 1683, 1696]

private def ends72 : List ℕ :=
  [1708, 1719, 1729, 1739, 1748, 1757, 1767, 1778]

private def ends80 : List ℕ :=
  [1792, 1812, 1841, 1886, 1911, 1928, 1941, 1951]

private def ends88 : List ℕ :=
  [1960, 1969, 1978, 1988, 1999, 2011, 2024, 2037]

private def ends96 : List ℕ :=
  [2050, 2062, 2074, 2085, 2095, 2104, 2113, 2122]

private def ends104 : List ℕ :=
  [2132, 2144, 2158, 2169, 2179, 2188, 2197, 2206]

private def ends112 : List ℕ :=
  [2216, 2226, 2237, 2248, 2260, 2272, 2284, 2295]

private def ends120 : List ℕ :=
  [2306, 2317, 2327, 2337, 2347, 2356, 2365, 2374]

private def ends128 : List ℕ :=
  [2383, 2392, 2402, 2412, 2423, 2435, 2450, 2462]

private theorem checked0 :
    check logs polys 0 (fourier 0) ends0 868 = true := by
  decide +kernel

private theorem checked8 :
    check logs polys 868 (fourier 868) ends8 971 = true := by
  decide +kernel

private theorem checked16 :
    check logs polys 971 (fourier 971) ends16 1063 = true := by
  decide +kernel

private theorem checked24 :
    check logs polys 1063 (fourier 1063) ends24 1186 = true := by
  decide +kernel

private theorem checked32 :
    check logs polys 1186 (fourier 1186) ends32 1280 = true := by
  decide +kernel

private theorem checked40 :
    check logs polys 1280 (fourier 1280) ends40 1424 = true := by
  decide +kernel

private theorem checked48 :
    check logs polys 1424 (fourier 1424) ends48 1524 = true := by
  decide +kernel

private theorem checked56 :
    check logs polys 1524 (fourier 1524) ends56 1606 = true := by
  decide +kernel

private theorem checked64 :
    check logs polys 1606 (fourier 1606) ends64 1696 = true := by
  decide +kernel

private theorem checked72 :
    check logs polys 1696 (fourier 1696) ends72 1778 = true := by
  decide +kernel

private theorem checked80 :
    check logs polys 1778 (fourier 1778) ends80 1951 = true := by
  decide +kernel

private theorem checked88 :
    check logs polys 1951 (fourier 1951) ends88 2037 = true := by
  decide +kernel

private theorem checked96 :
    check logs polys 2037 (fourier 2037) ends96 2122 = true := by
  decide +kernel

private theorem checked104 :
    check logs polys 2122 (fourier 2122) ends104 2206 = true := by
  decide +kernel

private theorem checked112 :
    check logs polys 2206 (fourier 2206) ends112 2295 = true := by
  decide +kernel

private theorem checked120 :
    check logs polys 2295 (fourier 2295) ends120 2374 = true := by
  decide +kernel

private theorem checked128 :
    check logs polys 2374 (fourier 2374) ends128 2462 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `0` and `2462`. -/
public def panels01 : Panels 0 2462 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends0 checked0) (Panels.block ends8 checked8))
          (Panels.join (Panels.block ends16 checked16) (Panels.block ends24 checked24)))
        (Panels.join
          (Panels.join (Panels.block ends32 checked32) (Panels.block ends40 checked40))
          (Panels.join (Panels.block ends48 checked48) (Panels.block ends56 checked56))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends64 checked64) (Panels.block ends72 checked72))
          (Panels.join (Panels.block ends80 checked80) (Panels.block ends88 checked88)))
        (Panels.join
          (Panels.join (Panels.block ends96 checked96) (Panels.block ends104 checked104))
          (Panels.join
            (Panels.block ends112 checked112)
            (Panels.join
              (Panels.block ends120 checked120)
              (Panels.block ends128 checked128))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
