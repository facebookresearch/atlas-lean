/-
Copyright (c) 2026 Katsutoshi Hashimoto

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

MIT License. This file is adapted from Katsutoshi Hashimoto's cap-set-flag-lean4
at commit 9aca1739840709fe9da9b51a40950cd1f8bd6851:
CapSetFlag/Basic.lean, CapSetFlag/HyperplaneIdentities.lean,
CapSetFlag/CodimTwoFlag.lean, CapSetFlag/GridSymmetry.lean,
CapSetFlag/ExactSmallCaps.lean, and CapSetFlag/ExactDim5.lean.

ATLAS retains only the dependency closure for dimension five, adjusts it to the
pinned toolchain, and connects it to Mathlib's progression-free sets and the
existing dimension-three and dimension-four bounds.
-/

module

public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Basic
import MathlibExt.Combinatorics.Additive.CapSetDimFive.DimFourSections
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Pencils0
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Pencils1
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Pencils2
import MathlibExt.Combinatorics.Additive.CapSetDimFive.Pencils3

/-!
# Largest cap set in dimension five

The upper bound uses Hashimoto's codimension-two affine-plane certificates.
A pair of independent functionals divides the cap into a three-by-three
array. The row constraints come from dimension-three and dimension-four caps.
For a hypothetical 46-point cap, integer weights on the cell counts give
incompatible bounds after summation over the arrays and the hyperplane pencils.
All finite checks are reductions in Lean's kernel. They are split over the
modules under `CapSetDimFive/` so that they build in parallel: `Basic` holds the
definitions, the identities and the certificate, `DimFourSections` the two
exclusions in dimension four, and `Pencils0` to `Pencils3` the 24 pencil checks.
The declarations these modules share are public, in `CapSetDimFive.Internal`.
This module imports them without re-exporting them: a module that imports this
one does not see them, but a file without a `module` header that imports it
does.

* Y. Edel, S. Ferret, I. Landjev, and L. Storme, *The classification of the
  largest caps in AG(5,3)*, J. Combin. Theory Ser. A 99 (2002), 95–110,
  Theorem 1.2, https://doi.org/10.1006/jcta.2002.3261.
* K. Hashimoto, *A Recursive Codimension-2 Affine-Plane Flag Hierarchy and
  Exact Integer Farkas Certificates for Cap Sets in AG(n,3)*, December 2026.
  Paper DOI: https://doi.org/10.5281/zenodo.24850387. The proof and certificate
  are from the [pinned Lean development](https://github.com/ramuza0113-sketch/cap-set-flag-lean4/tree/9aca1739840709fe9da9b51a40950cd1f8bd6851).
-/

namespace MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
namespace CapSetDimFive.Internal

private lemma cert5_all_pencils :
    checkGridsSymClamped 20 9 46 validLine4Clean (genSortedPencils 20 46) vl4Clean_sortedRows
      vl4Clean_rows
      595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC = true := by
  have hp_eq : genSortedPencils 20 46 = [(6, 20, 20), (7, 19, 20), (8, 18, 20), (8, 19, 19), (9,
    17, 20), (9, 18, 19), (10, 16, 20), (10, 17, 19), (10, 18, 18), (11, 15, 20), (11, 16, 19),
    (11, 17, 18), (12, 14, 20), (12, 15, 19), (12, 16, 18), (12, 17, 17), (13, 13, 20), (13, 14,
    19), (13, 15, 18), (13, 16, 17), (14, 14, 18), (14, 15, 17), (14, 16, 16), (15, 15, 16)] := rfl
  rw [hp_eq]
  exact (checkGrids_cons cert5_p0 (checkGrids_cons cert5_p1 (checkGrids_cons cert5_p2
    (checkGrids_cons cert5_p3 (checkGrids_cons cert5_p4 (checkGrids_cons cert5_p5 (checkGrids_cons
    cert5_p6 (checkGrids_cons cert5_p7 (checkGrids_cons cert5_p8 (checkGrids_cons cert5_p9
    (checkGrids_cons cert5_p10 (checkGrids_cons cert5_p11 (checkGrids_cons cert5_p12
    (checkGrids_cons cert5_p13 (checkGrids_cons cert5_p14 (checkGrids_cons cert5_p15
    (checkGrids_cons cert5_p16 (checkGrids_cons cert5_p17 (checkGrids_cons cert5_p18
    (checkGrids_cons cert5_p19 (checkGrids_cons cert5_p20 (checkGrids_cons cert5_p21
    (checkGrids_cons cert5_p22 (checkGrids_cons cert5_p23 rfl))))))))))))))))))))))))

private theorem upperBound_5 : UpperBound 5 45 :=
  codim2_flag_farkas_sym (n := 3) (R₁ := 20) (R₂ := 9) (M := 46) (by decide)
    upperBound_3 upperBound_4 validLine4Clean validLine4Clean_sym validLine4Clean_holds
    validLine4Clean_sum_le (genSortedPencils 20 46) vl4Clean_sortedRows vl4Clean_rows
    mem_genSortedPencils (sortedRows_of_check rfl) (allRows_of_check rfl)
    1000 (-1000) (-138741360) 595076 cert5_46_wCnt cert5_46_wPC cert5_46_wQ cert5_46_wC
    rfl cert5_all_pencils (by decide)

end CapSetDimFive.Internal

open CapSetDimFive.Internal

/-- **Largest cap set in dimension five.** Let $\mathbb{F}_3$ be the field with three elements.
The largest subset of $\mathbb{F}_3^5$ containing no three-term arithmetic progression, that is,
no elements $a, b, c$ of the subset with $a + c = 2b$ and $a \neq b$, has exactly $45$ elements.

Over $\mathbb{F}_3$ these subsets are exactly the caps: sets with no three distinct collinear
points.

Source: Y. Edel, S. Ferret, I. Landjev, and L. Storme, *The classification of
the largest caps in AG(5,3)*, J. Combin. Theory Ser. A 99 (2002), 95–110;
OEIS A090245; listed in SqueezeBench `SqueezeBench/Problems/CapSet/README.md`. -/
public theorem capSet_dim_five :
    addRothNumber (Finset.univ : Finset (Fin 5 → ZMod 3)) = 45 := by
  apply le_antisymm
  · obtain ⟨s, _, hc, hf⟩ := addRothNumber_spec (Finset.univ : Finset (Fin 5 → ZMod 3))
    rw [← hc]
    exact upperBound_5 s ((isCap_iff_threeAPFree s).mpr hf)
  · obtain ⟨s, hf, hc⟩ := lowerBound_5
    exact hc.trans (((isCap_iff_threeAPFree s).mp hf).le_addRothNumber (Finset.subset_univ _))

end MathlibExt.Combinatorics.Additive.ThreeAPFreeValuesWanted
