/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 21

The intervals cover scaled abscissae from `36748` to `38208`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2728 : List ℕ :=
  [36757, 36766, 36775, 36784, 36793, 36802, 36811, 36820]

private def ends2736 : List ℕ :=
  [36829, 36838, 36847, 36856, 36866, 36876, 36886, 36896]

private def ends2744 : List ℕ :=
  [36906, 36916, 36926, 36936, 36946, 36956, 36966, 36976]

private def ends2752 : List ℕ :=
  [36985, 36994, 37003, 37013, 37023, 37033, 37044, 37056]

private def ends2760 : List ℕ :=
  [37069, 37084, 37102, 37118, 37132, 37144, 37156, 37167]

private def ends2768 : List ℕ :=
  [37177, 37187, 37197, 37207, 37217, 37227, 37237, 37247]

private def ends2776 : List ℕ :=
  [37257, 37267, 37277, 37287, 37297, 37308, 37319, 37330]

private def ends2784 : List ℕ :=
  [37342, 37354, 37367, 37381, 37394, 37406, 37417, 37428]

private def ends2792 : List ℕ :=
  [37439, 37449, 37459, 37469, 37479, 37489, 37499, 37509]

private def ends2800 : List ℕ :=
  [37519, 37529, 37539, 37549, 37560, 37571, 37582, 37593]

private def ends2808 : List ℕ :=
  [37604, 37615, 37626, 37637, 37648, 37659, 37670, 37681]

private def ends2816 : List ℕ :=
  [37692, 37703, 37714, 37725, 37736, 37747, 37758, 37769]

private def ends2824 : List ℕ :=
  [37779, 37790, 37801, 37812, 37823, 37834, 37845, 37856]

private def ends2832 : List ℕ :=
  [37867, 37878, 37889, 37900, 37911, 37922, 37933, 37944]

private def ends2840 : List ℕ :=
  [37955, 37966, 37977, 37988, 37999, 38010, 38021, 38032]

private def ends2848 : List ℕ :=
  [38043, 38054, 38065, 38076, 38087, 38098, 38109, 38120]

private def ends2856 : List ℕ :=
  [38131, 38142, 38153, 38164, 38175, 38186, 38197, 38208]

private theorem checked2728 :
    check logs polys 36748 (fourier 36748) ends2728 36820 = true := by
  decide +kernel

private theorem checked2736 :
    check logs polys 36820 (fourier 36820) ends2736 36896 = true := by
  decide +kernel

private theorem checked2744 :
    check logs polys 36896 (fourier 36896) ends2744 36976 = true := by
  decide +kernel

private theorem checked2752 :
    check logs polys 36976 (fourier 36976) ends2752 37056 = true := by
  decide +kernel

private theorem checked2760 :
    check logs polys 37056 (fourier 37056) ends2760 37167 = true := by
  decide +kernel

private theorem checked2768 :
    check logs polys 37167 (fourier 37167) ends2768 37247 = true := by
  decide +kernel

private theorem checked2776 :
    check logs polys 37247 (fourier 37247) ends2776 37330 = true := by
  decide +kernel

private theorem checked2784 :
    check logs polys 37330 (fourier 37330) ends2784 37428 = true := by
  decide +kernel

private theorem checked2792 :
    check logs polys 37428 (fourier 37428) ends2792 37509 = true := by
  decide +kernel

private theorem checked2800 :
    check logs polys 37509 (fourier 37509) ends2800 37593 = true := by
  decide +kernel

private theorem checked2808 :
    check logs polys 37593 (fourier 37593) ends2808 37681 = true := by
  decide +kernel

private theorem checked2816 :
    check logs polys 37681 (fourier 37681) ends2816 37769 = true := by
  decide +kernel

private theorem checked2824 :
    check logs polys 37769 (fourier 37769) ends2824 37856 = true := by
  decide +kernel

private theorem checked2832 :
    check logs polys 37856 (fourier 37856) ends2832 37944 = true := by
  decide +kernel

private theorem checked2840 :
    check logs polys 37944 (fourier 37944) ends2840 38032 = true := by
  decide +kernel

private theorem checked2848 :
    check logs polys 38032 (fourier 38032) ends2848 38120 = true := by
  decide +kernel

private theorem checked2856 :
    check logs polys 38120 (fourier 38120) ends2856 38208 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `36748` and `38208`. -/
public def panels21 : Panels 36748 38208 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2728 checked2728)
            (Panels.block ends2736 checked2736))
          (Panels.join
            (Panels.block ends2744 checked2744)
            (Panels.block ends2752 checked2752)))
        (Panels.join
          (Panels.join
            (Panels.block ends2760 checked2760)
            (Panels.block ends2768 checked2768))
          (Panels.join
            (Panels.block ends2776 checked2776)
            (Panels.block ends2784 checked2784))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2792 checked2792)
            (Panels.block ends2800 checked2800))
          (Panels.join
            (Panels.block ends2808 checked2808)
            (Panels.block ends2816 checked2816)))
        (Panels.join
          (Panels.join
            (Panels.block ends2824 checked2824)
            (Panels.block ends2832 checked2832))
          (Panels.join
            (Panels.block ends2840 checked2840)
            (Panels.join
              (Panels.block ends2848 checked2848)
              (Panels.block ends2856 checked2856))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
