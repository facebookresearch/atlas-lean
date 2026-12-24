/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 17

The intervals cover scaled abscissae from `31692` to `33412`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2184 : List ℕ :=
  [31698, 31704, 31710, 31716, 31722, 31728, 31734, 31740]

private def ends2192 : List ℕ :=
  [31746, 31752, 31758, 31764, 31770, 31775, 31780, 31785]

private def ends2200 : List ℕ :=
  [31790, 31795, 31800, 31805, 31810, 31815, 31820, 31825]

private def ends2208 : List ℕ :=
  [31830, 31835, 31840, 31845, 31850, 31855, 31860, 31865]

private def ends2216 : List ℕ :=
  [31870, 31875, 31880, 31885, 31890, 31895, 31900, 31905]

private def ends2224 : List ℕ :=
  [31910, 31915, 31920, 31925, 31930, 31935, 31940, 31945]

private def ends2232 : List ℕ :=
  [31950, 31955, 31960, 31965, 31970, 31975, 31980, 31985]

private def ends2240 : List ℕ :=
  [31990, 31995, 32000, 32005, 32010, 32015, 32020, 32024]

private def ends2248 : List ℕ :=
  [32028, 32032, 32036, 32040, 32044, 32048, 32052, 32056]

private def ends2256 : List ℕ :=
  [32060, 32064, 32068, 32072, 32076, 32080, 32084, 32088]

private def ends2264 : List ℕ :=
  [32092, 32096, 32101, 32106, 32111, 32116, 32121, 32127]

private def ends2272 : List ℕ :=
  [32133, 32140, 32147, 32155, 32164, 32174, 32185, 32197]

private def ends2280 : List ℕ :=
  [32211, 32227, 32245, 32266, 32290, 32318, 32350, 32386]

private def ends2288 : List ℕ :=
  [32427, 32472, 32522, 32579, 32648, 32770, 32843, 32905]

private def ends2296 : List ℕ :=
  [32959, 33007, 33051, 33091, 33128, 33161, 33191, 33218]

private def ends2304 : List ℕ :=
  [33242, 33264, 33283, 33300, 33315, 33329, 33341, 33352]

private def ends2312 : List ℕ :=
  [33362, 33371, 33379, 33387, 33394, 33400, 33406, 33412]

private theorem checked2184 :
    check logs polys 31692 (fourier 31692) ends2184 31740 = true := by
  decide +kernel

private theorem checked2192 :
    check logs polys 31740 (fourier 31740) ends2192 31785 = true := by
  decide +kernel

private theorem checked2200 :
    check logs polys 31785 (fourier 31785) ends2200 31825 = true := by
  decide +kernel

private theorem checked2208 :
    check logs polys 31825 (fourier 31825) ends2208 31865 = true := by
  decide +kernel

private theorem checked2216 :
    check logs polys 31865 (fourier 31865) ends2216 31905 = true := by
  decide +kernel

private theorem checked2224 :
    check logs polys 31905 (fourier 31905) ends2224 31945 = true := by
  decide +kernel

private theorem checked2232 :
    check logs polys 31945 (fourier 31945) ends2232 31985 = true := by
  decide +kernel

private theorem checked2240 :
    check logs polys 31985 (fourier 31985) ends2240 32024 = true := by
  decide +kernel

private theorem checked2248 :
    check logs polys 32024 (fourier 32024) ends2248 32056 = true := by
  decide +kernel

private theorem checked2256 :
    check logs polys 32056 (fourier 32056) ends2256 32088 = true := by
  decide +kernel

private theorem checked2264 :
    check logs polys 32088 (fourier 32088) ends2264 32127 = true := by
  decide +kernel

private theorem checked2272 :
    check logs polys 32127 (fourier 32127) ends2272 32197 = true := by
  decide +kernel

private theorem checked2280 :
    check logs polys 32197 (fourier 32197) ends2280 32386 = true := by
  decide +kernel

private theorem checked2288 :
    check logs polys 32386 (fourier 32386) ends2288 32905 = true := by
  decide +kernel

private theorem checked2296 :
    check logs polys 32905 (fourier 32905) ends2296 33218 = true := by
  decide +kernel

private theorem checked2304 :
    check logs polys 33218 (fourier 33218) ends2304 33352 = true := by
  decide +kernel

private theorem checked2312 :
    check logs polys 33352 (fourier 33352) ends2312 33412 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `31692` and `33412`. -/
public def panels17 : Panels 31692 33412 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2184 checked2184)
            (Panels.block ends2192 checked2192))
          (Panels.join
            (Panels.block ends2200 checked2200)
            (Panels.block ends2208 checked2208)))
        (Panels.join
          (Panels.join
            (Panels.block ends2216 checked2216)
            (Panels.block ends2224 checked2224))
          (Panels.join
            (Panels.block ends2232 checked2232)
            (Panels.block ends2240 checked2240))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2248 checked2248)
            (Panels.block ends2256 checked2256))
          (Panels.join
            (Panels.block ends2264 checked2264)
            (Panels.block ends2272 checked2272)))
        (Panels.join
          (Panels.join
            (Panels.block ends2280 checked2280)
            (Panels.block ends2288 checked2288))
          (Panels.join
            (Panels.block ends2296 checked2296)
            (Panels.join
              (Panels.block ends2304 checked2304)
              (Panels.block ends2312 checked2312))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
