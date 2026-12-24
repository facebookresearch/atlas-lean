/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 14

The intervals cover scaled abscissae from `27772` to `29138`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1776 : List ℕ :=
  [27780, 27789, 27798, 27807, 27816, 27826, 27836, 27847]

private def ends1784 : List ℕ :=
  [27858, 27870, 27882, 27894, 27906, 27918, 27929, 27940]

private def ends1792 : List ℕ :=
  [27950, 27959, 27968, 27976, 27984, 27993, 28002, 28012]

private def ends1800 : List ℕ :=
  [28024, 28040, 28062, 28093, 28131, 28155, 28173, 28186]

private def ends1808 : List ℕ :=
  [28197, 28206, 28214, 28222, 28230, 28239, 28249, 28260]

private def ends1816 : List ℕ :=
  [28272, 28285, 28298, 28311, 28324, 28337, 28349, 28360]

private def ends1824 : List ℕ :=
  [28371, 28381, 28391, 28400, 28409, 28417, 28425, 28433]

private def ends1832 : List ℕ :=
  [28441, 28449, 28458, 28467, 28476, 28486, 28496, 28506]

private def ends1840 : List ℕ :=
  [28516, 28526, 28536, 28546, 28556, 28565, 28574, 28583]

private def ends1848 : List ℕ :=
  [28591, 28599, 28607, 28615, 28623, 28631, 28639, 28648]

private def ends1856 : List ℕ :=
  [28658, 28669, 28680, 28690, 28699, 28708, 28716, 28724]

private def ends1864 : List ℕ :=
  [28732, 28740, 28748, 28756, 28764, 28772, 28780, 28789]

private def ends1872 : List ℕ :=
  [28798, 28807, 28816, 28825, 28834, 28843, 28852, 28861]

private def ends1880 : List ℕ :=
  [28870, 28879, 28888, 28897, 28905, 28913, 28921, 28929]

private def ends1888 : List ℕ :=
  [28937, 28945, 28953, 28961, 28969, 28978, 28987, 28996]

private def ends1896 : List ℕ :=
  [29005, 29014, 29023, 29032, 29041, 29050, 29059, 29068]

private def ends1904 : List ℕ :=
  [29077, 29086, 29095, 29104, 29113, 29122, 29130, 29138]

private theorem checked1776 :
    check logs polys 27772 (fourier 27772) ends1776 27847 = true := by
  decide +kernel

private theorem checked1784 :
    check logs polys 27847 (fourier 27847) ends1784 27940 = true := by
  decide +kernel

private theorem checked1792 :
    check logs polys 27940 (fourier 27940) ends1792 28012 = true := by
  decide +kernel

private theorem checked1800 :
    check logs polys 28012 (fourier 28012) ends1800 28186 = true := by
  decide +kernel

private theorem checked1808 :
    check logs polys 28186 (fourier 28186) ends1808 28260 = true := by
  decide +kernel

private theorem checked1816 :
    check logs polys 28260 (fourier 28260) ends1816 28360 = true := by
  decide +kernel

private theorem checked1824 :
    check logs polys 28360 (fourier 28360) ends1824 28433 = true := by
  decide +kernel

private theorem checked1832 :
    check logs polys 28433 (fourier 28433) ends1832 28506 = true := by
  decide +kernel

private theorem checked1840 :
    check logs polys 28506 (fourier 28506) ends1840 28583 = true := by
  decide +kernel

private theorem checked1848 :
    check logs polys 28583 (fourier 28583) ends1848 28648 = true := by
  decide +kernel

private theorem checked1856 :
    check logs polys 28648 (fourier 28648) ends1856 28724 = true := by
  decide +kernel

private theorem checked1864 :
    check logs polys 28724 (fourier 28724) ends1864 28789 = true := by
  decide +kernel

private theorem checked1872 :
    check logs polys 28789 (fourier 28789) ends1872 28861 = true := by
  decide +kernel

private theorem checked1880 :
    check logs polys 28861 (fourier 28861) ends1880 28929 = true := by
  decide +kernel

private theorem checked1888 :
    check logs polys 28929 (fourier 28929) ends1888 28996 = true := by
  decide +kernel

private theorem checked1896 :
    check logs polys 28996 (fourier 28996) ends1896 29068 = true := by
  decide +kernel

private theorem checked1904 :
    check logs polys 29068 (fourier 29068) ends1904 29138 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `27772` and `29138`. -/
public def panels14 : Panels 27772 29138 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1776 checked1776)
            (Panels.block ends1784 checked1784))
          (Panels.join
            (Panels.block ends1792 checked1792)
            (Panels.block ends1800 checked1800)))
        (Panels.join
          (Panels.join
            (Panels.block ends1808 checked1808)
            (Panels.block ends1816 checked1816))
          (Panels.join
            (Panels.block ends1824 checked1824)
            (Panels.block ends1832 checked1832))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1840 checked1840)
            (Panels.block ends1848 checked1848))
          (Panels.join
            (Panels.block ends1856 checked1856)
            (Panels.block ends1864 checked1864)))
        (Panels.join
          (Panels.join
            (Panels.block ends1872 checked1872)
            (Panels.block ends1880 checked1880))
          (Panels.join
            (Panels.block ends1888 checked1888)
            (Panels.join
              (Panels.block ends1896 checked1896)
              (Panels.block ends1904 checked1904))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
