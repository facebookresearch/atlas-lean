/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 22

The intervals cover scaled abscissae from `38208` to `39895`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2864 : List ℕ :=
  [38219, 38230, 38241, 38252, 38263, 38274, 38285, 38296]

private def ends2872 : List ℕ :=
  [38307, 38318, 38329, 38340, 38351, 38362, 38373, 38384]

private def ends2880 : List ℕ :=
  [38395, 38406, 38417, 38428, 38439, 38450, 38461, 38472]

private def ends2888 : List ℕ :=
  [38483, 38494, 38505, 38516, 38528, 38540, 38552, 38564]

private def ends2896 : List ℕ :=
  [38576, 38588, 38600, 38612, 38624, 38636, 38647, 38658]

private def ends2904 : List ℕ :=
  [38669, 38680, 38691, 38702, 38713, 38724, 38735, 38746]

private def ends2912 : List ℕ :=
  [38757, 38768, 38779, 38791, 38803, 38815, 38827, 38839]

private def ends2920 : List ℕ :=
  [38851, 38863, 38875, 38887, 38899, 38911, 38923, 38935]

private def ends2928 : List ℕ :=
  [38947, 38959, 38971, 38983, 38995, 39007, 39019, 39031]

private def ends2936 : List ℕ :=
  [39043, 39055, 39067, 39079, 39091, 39103, 39115, 39127]

private def ends2944 : List ℕ :=
  [39139, 39151, 39163, 39175, 39187, 39199, 39211, 39223]

private def ends2952 : List ℕ :=
  [39235, 39247, 39259, 39271, 39283, 39295, 39307, 39319]

private def ends2960 : List ℕ :=
  [39331, 39343, 39355, 39367, 39379, 39391, 39403, 39415]

private def ends2968 : List ℕ :=
  [39427, 39439, 39451, 39463, 39475, 39487, 39499, 39511]

private def ends2976 : List ℕ :=
  [39523, 39535, 39547, 39559, 39571, 39583, 39595, 39607]

private def ends2984 : List ℕ :=
  [39619, 39631, 39643, 39655, 39667, 39679, 39691, 39703]

private def ends2992 : List ℕ :=
  [39715, 39727, 39739, 39751, 39763, 39775, 39787, 39799]

private def ends3000 : List ℕ :=
  [39811, 39823, 39835, 39847, 39859, 39871, 39883, 39895]

private theorem checked2864 :
    check logs polys 38208 (fourier 38208) ends2864 38296 = true := by
  decide +kernel

private theorem checked2872 :
    check logs polys 38296 (fourier 38296) ends2872 38384 = true := by
  decide +kernel

private theorem checked2880 :
    check logs polys 38384 (fourier 38384) ends2880 38472 = true := by
  decide +kernel

private theorem checked2888 :
    check logs polys 38472 (fourier 38472) ends2888 38564 = true := by
  decide +kernel

private theorem checked2896 :
    check logs polys 38564 (fourier 38564) ends2896 38658 = true := by
  decide +kernel

private theorem checked2904 :
    check logs polys 38658 (fourier 38658) ends2904 38746 = true := by
  decide +kernel

private theorem checked2912 :
    check logs polys 38746 (fourier 38746) ends2912 38839 = true := by
  decide +kernel

private theorem checked2920 :
    check logs polys 38839 (fourier 38839) ends2920 38935 = true := by
  decide +kernel

private theorem checked2928 :
    check logs polys 38935 (fourier 38935) ends2928 39031 = true := by
  decide +kernel

private theorem checked2936 :
    check logs polys 39031 (fourier 39031) ends2936 39127 = true := by
  decide +kernel

private theorem checked2944 :
    check logs polys 39127 (fourier 39127) ends2944 39223 = true := by
  decide +kernel

private theorem checked2952 :
    check logs polys 39223 (fourier 39223) ends2952 39319 = true := by
  decide +kernel

private theorem checked2960 :
    check logs polys 39319 (fourier 39319) ends2960 39415 = true := by
  decide +kernel

private theorem checked2968 :
    check logs polys 39415 (fourier 39415) ends2968 39511 = true := by
  decide +kernel

private theorem checked2976 :
    check logs polys 39511 (fourier 39511) ends2976 39607 = true := by
  decide +kernel

private theorem checked2984 :
    check logs polys 39607 (fourier 39607) ends2984 39703 = true := by
  decide +kernel

private theorem checked2992 :
    check logs polys 39703 (fourier 39703) ends2992 39799 = true := by
  decide +kernel

private theorem checked3000 :
    check logs polys 39799 (fourier 39799) ends3000 39895 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `38208` and `39895`. -/
public def panels22 : Panels 38208 39895 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2864 checked2864)
            (Panels.block ends2872 checked2872))
          (Panels.join
            (Panels.block ends2880 checked2880)
            (Panels.block ends2888 checked2888)))
        (Panels.join
          (Panels.join
            (Panels.block ends2896 checked2896)
            (Panels.block ends2904 checked2904))
          (Panels.join
            (Panels.block ends2912 checked2912)
            (Panels.join
              (Panels.block ends2920 checked2920)
              (Panels.block ends2928 checked2928)))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2936 checked2936)
            (Panels.block ends2944 checked2944))
          (Panels.join
            (Panels.block ends2952 checked2952)
            (Panels.block ends2960 checked2960)))
        (Panels.join
          (Panels.join
            (Panels.block ends2968 checked2968)
            (Panels.block ends2976 checked2976))
          (Panels.join
            (Panels.block ends2984 checked2984)
            (Panels.join
              (Panels.block ends2992 checked2992)
              (Panels.block ends3000 checked3000))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
