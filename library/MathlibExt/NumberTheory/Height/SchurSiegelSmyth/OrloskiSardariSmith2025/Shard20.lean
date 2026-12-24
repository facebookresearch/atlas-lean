/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 20

The intervals cover scaled abscissae from `35079` to `36748`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2592 : List ℕ :=
  [35087, 35095, 35103, 35111, 35119, 35127, 35135, 35143]

private def ends2600 : List ℕ :=
  [35151, 35159, 35167, 35175, 35183, 35191, 35199, 35207]

private def ends2608 : List ℕ :=
  [35215, 35223, 35231, 35239, 35247, 35255, 35263, 35271]

private def ends2616 : List ℕ :=
  [35279, 35287, 35295, 35303, 35311, 35319, 35327, 35335]

private def ends2624 : List ℕ :=
  [35343, 35351, 35359, 35367, 35375, 35383, 35391, 35399]

private def ends2632 : List ℕ :=
  [35407, 35415, 35422, 35429, 35436, 35443, 35450, 35457]

private def ends2640 : List ℕ :=
  [35464, 35471, 35478, 35486, 35494, 35502, 35511, 35520]

private def ends2648 : List ℕ :=
  [35530, 35542, 35553, 35563, 35572, 35580, 35588, 35595]

private def ends2656 : List ℕ :=
  [35602, 35609, 35616, 35623, 35630, 35637, 35644, 35652]

private def ends2664 : List ℕ :=
  [35660, 35668, 35677, 35686, 35695, 35705, 35715, 35725]

private def ends2672 : List ℕ :=
  [35735, 35745, 35754, 35763, 35772, 35780, 35788, 35796]

private def ends2680 : List ℕ :=
  [35803, 35810, 35817, 35824, 35831, 35839, 35847, 35857]

private def ends2688 : List ℕ :=
  [35869, 35884, 35903, 35930, 35970, 36033, 36127, 36254]

private def ends2696 : List ℕ :=
  [36327, 36381, 36421, 36452, 36476, 36495, 36511, 36524]

private def ends2704 : List ℕ :=
  [36535, 36545, 36554, 36563, 36571, 36579, 36587, 36595]

private def ends2712 : List ℕ :=
  [36603, 36612, 36621, 36630, 36639, 36649, 36659, 36669]

private def ends2720 : List ℕ :=
  [36679, 36689, 36699, 36709, 36719, 36729, 36739, 36748]

private theorem checked2592 :
    check logs polys 35079 (fourier 35079) ends2592 35143 = true := by
  decide +kernel

private theorem checked2600 :
    check logs polys 35143 (fourier 35143) ends2600 35207 = true := by
  decide +kernel

private theorem checked2608 :
    check logs polys 35207 (fourier 35207) ends2608 35271 = true := by
  decide +kernel

private theorem checked2616 :
    check logs polys 35271 (fourier 35271) ends2616 35335 = true := by
  decide +kernel

private theorem checked2624 :
    check logs polys 35335 (fourier 35335) ends2624 35399 = true := by
  decide +kernel

private theorem checked2632 :
    check logs polys 35399 (fourier 35399) ends2632 35457 = true := by
  decide +kernel

private theorem checked2640 :
    check logs polys 35457 (fourier 35457) ends2640 35520 = true := by
  decide +kernel

private theorem checked2648 :
    check logs polys 35520 (fourier 35520) ends2648 35595 = true := by
  decide +kernel

private theorem checked2656 :
    check logs polys 35595 (fourier 35595) ends2656 35652 = true := by
  decide +kernel

private theorem checked2664 :
    check logs polys 35652 (fourier 35652) ends2664 35725 = true := by
  decide +kernel

private theorem checked2672 :
    check logs polys 35725 (fourier 35725) ends2672 35796 = true := by
  decide +kernel

private theorem checked2680 :
    check logs polys 35796 (fourier 35796) ends2680 35857 = true := by
  decide +kernel

private theorem checked2688 :
    check logs polys 35857 (fourier 35857) ends2688 36254 = true := by
  decide +kernel

private theorem checked2696 :
    check logs polys 36254 (fourier 36254) ends2696 36524 = true := by
  decide +kernel

private theorem checked2704 :
    check logs polys 36524 (fourier 36524) ends2704 36595 = true := by
  decide +kernel

private theorem checked2712 :
    check logs polys 36595 (fourier 36595) ends2712 36669 = true := by
  decide +kernel

private theorem checked2720 :
    check logs polys 36669 (fourier 36669) ends2720 36748 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `35079` and `36748`. -/
public def panels20 : Panels 35079 36748 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2592 checked2592)
            (Panels.block ends2600 checked2600))
          (Panels.join
            (Panels.block ends2608 checked2608)
            (Panels.block ends2616 checked2616)))
        (Panels.join
          (Panels.join
            (Panels.block ends2624 checked2624)
            (Panels.block ends2632 checked2632))
          (Panels.join
            (Panels.block ends2640 checked2640)
            (Panels.block ends2648 checked2648))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2656 checked2656)
            (Panels.block ends2664 checked2664))
          (Panels.join
            (Panels.block ends2672 checked2672)
            (Panels.block ends2680 checked2680)))
        (Panels.join
          (Panels.join
            (Panels.block ends2688 checked2688)
            (Panels.block ends2696 checked2696))
          (Panels.join
            (Panels.block ends2704 checked2704)
            (Panels.join
              (Panels.block ends2712 checked2712)
              (Panels.block ends2720 checked2720))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
