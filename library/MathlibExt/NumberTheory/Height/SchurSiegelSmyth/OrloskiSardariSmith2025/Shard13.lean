/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 13

The intervals cover scaled abscissae from `26638` to `27772`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends1640 : List ℕ :=
  [26646, 26654, 26662, 26670, 26678, 26686, 26694, 26702]

private def ends1648 : List ℕ :=
  [26710, 26718, 26726, 26734, 26742, 26750, 26758, 26766]

private def ends1656 : List ℕ :=
  [26774, 26782, 26790, 26798, 26806, 26814, 26822, 26830]

private def ends1664 : List ℕ :=
  [26838, 26846, 26854, 26862, 26870, 26878, 26886, 26894]

private def ends1672 : List ℕ :=
  [26902, 26910, 26918, 26926, 26934, 26942, 26950, 26958]

private def ends1680 : List ℕ :=
  [26966, 26974, 26982, 26990, 26999, 27008, 27017, 27025]

private def ends1688 : List ℕ :=
  [27033, 27041, 27049, 27057, 27065, 27073, 27081, 27089]

private def ends1696 : List ℕ :=
  [27097, 27105, 27113, 27121, 27129, 27137, 27145, 27153]

private def ends1704 : List ℕ :=
  [27161, 27169, 27178, 27186, 27195, 27204, 27212, 27221]

private def ends1712 : List ℕ :=
  [27229, 27237, 27245, 27253, 27261, 27269, 27277, 27285]

private def ends1720 : List ℕ :=
  [27293, 27301, 27310, 27319, 27328, 27337, 27345, 27353]

private def ends1728 : List ℕ :=
  [27361, 27369, 27377, 27385, 27393, 27402, 27411, 27420]

private def ends1736 : List ℕ :=
  [27429, 27438, 27447, 27456, 27465, 27474, 27483, 27492]

private def ends1744 : List ℕ :=
  [27501, 27510, 27519, 27528, 27536, 27544, 27552, 27560]

private def ends1752 : List ℕ :=
  [27568, 27577, 27586, 27595, 27604, 27613, 27622, 27631]

private def ends1760 : List ℕ :=
  [27640, 27649, 27658, 27667, 27676, 27685, 27694, 27703]

private def ends1768 : List ℕ :=
  [27712, 27721, 27730, 27739, 27748, 27756, 27764, 27772]

private theorem checked1640 :
    check logs polys 26638 (fourier 26638) ends1640 26702 = true := by
  decide +kernel

private theorem checked1648 :
    check logs polys 26702 (fourier 26702) ends1648 26766 = true := by
  decide +kernel

private theorem checked1656 :
    check logs polys 26766 (fourier 26766) ends1656 26830 = true := by
  decide +kernel

private theorem checked1664 :
    check logs polys 26830 (fourier 26830) ends1664 26894 = true := by
  decide +kernel

private theorem checked1672 :
    check logs polys 26894 (fourier 26894) ends1672 26958 = true := by
  decide +kernel

private theorem checked1680 :
    check logs polys 26958 (fourier 26958) ends1680 27025 = true := by
  decide +kernel

private theorem checked1688 :
    check logs polys 27025 (fourier 27025) ends1688 27089 = true := by
  decide +kernel

private theorem checked1696 :
    check logs polys 27089 (fourier 27089) ends1696 27153 = true := by
  decide +kernel

private theorem checked1704 :
    check logs polys 27153 (fourier 27153) ends1704 27221 = true := by
  decide +kernel

private theorem checked1712 :
    check logs polys 27221 (fourier 27221) ends1712 27285 = true := by
  decide +kernel

private theorem checked1720 :
    check logs polys 27285 (fourier 27285) ends1720 27353 = true := by
  decide +kernel

private theorem checked1728 :
    check logs polys 27353 (fourier 27353) ends1728 27420 = true := by
  decide +kernel

private theorem checked1736 :
    check logs polys 27420 (fourier 27420) ends1736 27492 = true := by
  decide +kernel

private theorem checked1744 :
    check logs polys 27492 (fourier 27492) ends1744 27560 = true := by
  decide +kernel

private theorem checked1752 :
    check logs polys 27560 (fourier 27560) ends1752 27631 = true := by
  decide +kernel

private theorem checked1760 :
    check logs polys 27631 (fourier 27631) ends1760 27703 = true := by
  decide +kernel

private theorem checked1768 :
    check logs polys 27703 (fourier 27703) ends1768 27772 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `26638` and `27772`. -/
public def panels13 : Panels 26638 27772 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1640 checked1640)
            (Panels.block ends1648 checked1648))
          (Panels.join
            (Panels.block ends1656 checked1656)
            (Panels.block ends1664 checked1664)))
        (Panels.join
          (Panels.join
            (Panels.block ends1672 checked1672)
            (Panels.block ends1680 checked1680))
          (Panels.join
            (Panels.block ends1688 checked1688)
            (Panels.block ends1696 checked1696))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends1704 checked1704)
            (Panels.block ends1712 checked1712))
          (Panels.join
            (Panels.block ends1720 checked1720)
            (Panels.block ends1728 checked1728)))
        (Panels.join
          (Panels.join
            (Panels.block ends1736 checked1736)
            (Panels.block ends1744 checked1744))
          (Panels.join
            (Panels.block ends1752 checked1752)
            (Panels.join
              (Panels.block ends1760 checked1760)
              (Panels.block ends1768 checked1768))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
