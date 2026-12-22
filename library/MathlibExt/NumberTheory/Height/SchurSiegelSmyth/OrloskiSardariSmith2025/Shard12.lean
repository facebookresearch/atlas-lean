/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 12

The intervals cover scaled abscissae from `24195` to `26638`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1504 : List ℕ :=
  [24203, 24211, 24219, 24227, 24235, 24243, 24251, 24259]

private def ends1512 : List ℕ :=
  [24267, 24275, 24283, 24291, 24299, 24307, 24315, 24323]

private def ends1520 : List ℕ :=
  [24331, 24339, 24347, 24355, 24363, 24372, 24381, 24391]

private def ends1528 : List ℕ :=
  [24402, 24414, 24429, 24441, 24451, 24460, 24469, 24477]

private def ends1536 : List ℕ :=
  [24485, 24493, 24501, 24509, 24517, 24525, 24533, 24541]

private def ends1544 : List ℕ :=
  [24549, 24557, 24565, 24573, 24581, 24589, 24597, 24605]

private def ends1552 : List ℕ :=
  [24613, 24621, 24629, 24637, 24645, 24653, 24661, 24669]

private def ends1560 : List ℕ :=
  [24677, 24685, 24693, 24702, 24711, 24721, 24732, 24744]

private def ends1568 : List ℕ :=
  [24758, 24775, 24796, 24824, 24862, 24917, 24997, 25111]

private def ends1576 : List ℕ :=
  [25270, 25488, 25685, 25838, 25951, 26031, 26087, 26126]

private def ends1584 : List ℕ :=
  [26155, 26177, 26195, 26210, 26222, 26233, 26243, 26252]

private def ends1592 : List ℕ :=
  [26261, 26270, 26278, 26286, 26294, 26302, 26310, 26318]

private def ends1600 : List ℕ :=
  [26326, 26334, 26342, 26350, 26358, 26366, 26374, 26382]

private def ends1608 : List ℕ :=
  [26390, 26398, 26406, 26414, 26422, 26430, 26438, 26446]

private def ends1616 : List ℕ :=
  [26454, 26462, 26470, 26478, 26486, 26494, 26502, 26510]

private def ends1624 : List ℕ :=
  [26518, 26526, 26534, 26542, 26550, 26558, 26566, 26574]

private def ends1632 : List ℕ :=
  [26582, 26590, 26598, 26606, 26614, 26622, 26630, 26638]

private theorem checked1504 :
    check logs polys 24195 (fourier 24195) ends1504 24259 = true := by
  decide +kernel

private theorem checked1512 :
    check logs polys 24259 (fourier 24259) ends1512 24323 = true := by
  decide +kernel

private theorem checked1520 :
    check logs polys 24323 (fourier 24323) ends1520 24391 = true := by
  decide +kernel

private theorem checked1528 :
    check logs polys 24391 (fourier 24391) ends1528 24477 = true := by
  decide +kernel

private theorem checked1536 :
    check logs polys 24477 (fourier 24477) ends1536 24541 = true := by
  decide +kernel

private theorem checked1544 :
    check logs polys 24541 (fourier 24541) ends1544 24605 = true := by
  decide +kernel

private theorem checked1552 :
    check logs polys 24605 (fourier 24605) ends1552 24669 = true := by
  decide +kernel

private theorem checked1560 :
    check logs polys 24669 (fourier 24669) ends1560 24744 = true := by
  decide +kernel

private theorem checked1568 :
    check logs polys 24744 (fourier 24744) ends1568 25111 = true := by
  decide +kernel

private theorem checked1576 :
    check logs polys 25111 (fourier 25111) ends1576 26126 = true := by
  decide +kernel

private theorem checked1584 :
    check logs polys 26126 (fourier 26126) ends1584 26252 = true := by
  decide +kernel

private theorem checked1592 :
    check logs polys 26252 (fourier 26252) ends1592 26318 = true := by
  decide +kernel

private theorem checked1600 :
    check logs polys 26318 (fourier 26318) ends1600 26382 = true := by
  decide +kernel

private theorem checked1608 :
    check logs polys 26382 (fourier 26382) ends1608 26446 = true := by
  decide +kernel

private theorem checked1616 :
    check logs polys 26446 (fourier 26446) ends1616 26510 = true := by
  decide +kernel

private theorem checked1624 :
    check logs polys 26510 (fourier 26510) ends1624 26574 = true := by
  decide +kernel

private theorem checked1632 :
    check logs polys 26574 (fourier 26574) ends1632 26638 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `24195` and `26638`. -/
public def panels12 : Panels 24195 26638 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1504 checked1504)
            (Panels.block ends1512 checked1512))
          (Panels.join
            (Panels.block ends1520 checked1520)
            (Panels.block ends1528 checked1528)))
        (Panels.join
          (Panels.join
            (Panels.block ends1536 checked1536)
            (Panels.block ends1544 checked1544))
          (Panels.join
            (Panels.block ends1552 checked1552)
            (Panels.block ends1560 checked1560))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1568 checked1568)
            (Panels.block ends1576 checked1576))
          (Panels.join
            (Panels.block ends1584 checked1584)
            (Panels.block ends1592 checked1592)))
        (Panels.join
          (Panels.join
            (Panels.block ends1600 checked1600)
            (Panels.block ends1608 checked1608))
          (Panels.join
            (Panels.block ends1616 checked1616)
            (Panels.join
              (Panels.block ends1624 checked1624)
              (Panels.block ends1632 checked1632))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
