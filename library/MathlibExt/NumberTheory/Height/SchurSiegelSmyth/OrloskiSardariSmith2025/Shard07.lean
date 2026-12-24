/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 7

The intervals cover scaled abscissae from `11527` to `12629`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends816 : List ℕ :=
  [11536, 11544, 11552, 11560, 11568, 11576, 11584, 11592]

private def ends824 : List ℕ :=
  [11600, 11608, 11616, 11624, 11632, 11640, 11648, 11656]

private def ends832 : List ℕ :=
  [11664, 11672, 11680, 11688, 11696, 11704, 11712, 11720]

private def ends840 : List ℕ :=
  [11728, 11736, 11744, 11752, 11760, 11768, 11776, 11784]

private def ends848 : List ℕ :=
  [11792, 11800, 11808, 11816, 11824, 11832, 11840, 11848]

private def ends856 : List ℕ :=
  [11856, 11864, 11872, 11880, 11888, 11896, 11904, 11912]

private def ends864 : List ℕ :=
  [11920, 11928, 11936, 11944, 11952, 11960, 11968, 11976]

private def ends872 : List ℕ :=
  [11984, 11992, 12000, 12008, 12016, 12024, 12032, 12040]

private def ends880 : List ℕ :=
  [12048, 12056, 12064, 12072, 12080, 12088, 12096, 12104]

private def ends888 : List ℕ :=
  [12112, 12120, 12128, 12136, 12144, 12152, 12160, 12168]

private def ends896 : List ℕ :=
  [12176, 12184, 12192, 12200, 12208, 12216, 12224, 12232]

private def ends904 : List ℕ :=
  [12240, 12249, 12258, 12268, 12279, 12290, 12300, 12309]

private def ends912 : List ℕ :=
  [12317, 12325, 12333, 12341, 12349, 12357, 12365, 12373]

private def ends920 : List ℕ :=
  [12381, 12389, 12397, 12405, 12413, 12421, 12429, 12437]

private def ends928 : List ℕ :=
  [12445, 12453, 12461, 12469, 12477, 12485, 12493, 12501]

private def ends936 : List ℕ :=
  [12509, 12517, 12525, 12533, 12541, 12549, 12557, 12565]

private def ends944 : List ℕ :=
  [12573, 12581, 12589, 12597, 12605, 12613, 12621, 12629]

private theorem checked816 :
    check logs polys 11527 (fourier 11527) ends816 11592 = true := by
  decide +kernel

private theorem checked824 :
    check logs polys 11592 (fourier 11592) ends824 11656 = true := by
  decide +kernel

private theorem checked832 :
    check logs polys 11656 (fourier 11656) ends832 11720 = true := by
  decide +kernel

private theorem checked840 :
    check logs polys 11720 (fourier 11720) ends840 11784 = true := by
  decide +kernel

private theorem checked848 :
    check logs polys 11784 (fourier 11784) ends848 11848 = true := by
  decide +kernel

private theorem checked856 :
    check logs polys 11848 (fourier 11848) ends856 11912 = true := by
  decide +kernel

private theorem checked864 :
    check logs polys 11912 (fourier 11912) ends864 11976 = true := by
  decide +kernel

private theorem checked872 :
    check logs polys 11976 (fourier 11976) ends872 12040 = true := by
  decide +kernel

private theorem checked880 :
    check logs polys 12040 (fourier 12040) ends880 12104 = true := by
  decide +kernel

private theorem checked888 :
    check logs polys 12104 (fourier 12104) ends888 12168 = true := by
  decide +kernel

private theorem checked896 :
    check logs polys 12168 (fourier 12168) ends896 12232 = true := by
  decide +kernel

private theorem checked904 :
    check logs polys 12232 (fourier 12232) ends904 12309 = true := by
  decide +kernel

private theorem checked912 :
    check logs polys 12309 (fourier 12309) ends912 12373 = true := by
  decide +kernel

private theorem checked920 :
    check logs polys 12373 (fourier 12373) ends920 12437 = true := by
  decide +kernel

private theorem checked928 :
    check logs polys 12437 (fourier 12437) ends928 12501 = true := by
  decide +kernel

private theorem checked936 :
    check logs polys 12501 (fourier 12501) ends936 12565 = true := by
  decide +kernel

private theorem checked944 :
    check logs polys 12565 (fourier 12565) ends944 12629 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `11527` and `12629`. -/
public def panels07 : Panels 11527 12629 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends816 checked816) (Panels.block ends824 checked824))
          (Panels.join (Panels.block ends832 checked832) (Panels.block ends840 checked840)))
        (Panels.join
          (Panels.join (Panels.block ends848 checked848) (Panels.block ends856 checked856))
          (Panels.join (Panels.block ends864 checked864) (Panels.block ends872 checked872))))
      (Panels.join
        (Panels.join
          (Panels.join (Panels.block ends880 checked880) (Panels.block ends888 checked888))
          (Panels.join (Panels.block ends896 checked896) (Panels.block ends904 checked904)))
        (Panels.join
          (Panels.join (Panels.block ends912 checked912) (Panels.block ends920 checked920))
          (Panels.join
            (Panels.block ends928 checked928)
            (Panels.join
              (Panels.block ends936 checked936)
              (Panels.block ends944 checked944))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
