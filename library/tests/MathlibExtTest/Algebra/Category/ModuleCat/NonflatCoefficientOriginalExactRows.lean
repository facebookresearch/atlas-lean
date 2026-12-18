/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.NonflatCoefficientZFourZEightData
public import MathlibExt.Algebra.Category.ModuleCat.TensorCoefficientReductionExactness

/-!
# Actual original coefficient exact rows before nonflat tensoring

The original injection Z/4 → Z/8 and original reduction Z/8 → Z/2 form
a native short exact sequence. Their original actual range and kernel
agree. The zero-first-map coefficient complex 0 → Z/4 → Z/8 is exact
and its native homology is zero, because the original injection is monic.

All original finite coefficient classes are retained. No tensor exactness
or tensor monicity is assumed in these original coefficient statements.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor

namespace MathlibExtTest.NonflatCoefficientOriginalExactRows

open NonflatCoefficientZFourZEightData

/-- **The original coefficient injection followed by reduction is zero.**
One has \(i\gg q=0\) for \(\mathbb Z/4\to\mathbb Z/8\to\mathbb Z/2\).

**Context.** The original images \(0,2,4,6\) all reduce to zero;
all four actual source classes retain their finite original values.

Source: derived here. -/
theorem inclusion_reduction_zero : inclusion ≫ reduction = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have h0 : inclusion (0 : ZMod 4) = 0 := inclusion.hom.map_zero
  fin_cases a <;>
    simp only [ModuleCat.comp_apply, h0, inclusion_one, inclusion_two, inclusion_three,
      reduction_natCast, map_zero] <;> decide

/-- **The original coefficient maps form an actual native short complex.**
The row is \(A\xrightarrow{i}B\xrightarrow{q}M\), with \(qi=0\).

**Context.** Both maps and all three integer module objects are the
original coefficient data; the zero square was proved from actual values.

Source: derived here. -/
def originalRow : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk inclusion reduction inclusion_reduction_zero

/-- **The original coefficient row is exact at its middle object.**
One has \(\operatorname{range}(i)=\ker(q)\subseteq\mathbb Z/8\).

**Context.** Every actual reduction-kernel class is one of
\(0,2,4,6\), with original preimage \(0,1,2,3\) modulo four.

Source: derived here. -/
theorem originalRow_exact : originalRow.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro b hb
  change reduction b = 0 at hb
  change ∃ a : ZMod 4, inclusion a = b
  fin_cases b
  · exact ⟨0, inclusion.hom.map_zero⟩
  · rw [reduction_natCast 1] at hb
    exact False.elim (one_ne_zero hb)
  · exact ⟨1, inclusion_one⟩
  · rw [reduction_natCast 3] at hb
    exact False.elim ((by decide : (3 : ZMod 2) ≠ 0) hb)
  · exact ⟨2, inclusion_two⟩
  · rw [reduction_natCast 5] at hb
    exact False.elim ((by decide : (5 : ZMod 2) ≠ 0) hb)
  · exact ⟨3, inclusion_three⟩
  · rw [reduction_natCast 7] at hb
    exact False.elim ((by decide : (7 : ZMod 2) ≠ 0) hb)

/-- **The actual original coefficient reduction is surjective.**
Every class modulo two has an original preimage in \(\mathbb Z/8\).

**Context.** The original classes zero and one give the two actual
target classes, retaining the published reduction value at one.

Source: derived here. -/
theorem reduction_surjective : Function.Surjective reduction := by
  intro x
  fin_cases x
  · exact ⟨0, reduction.hom.map_zero⟩
  · exact ⟨1, NonflatTensorBocksteinCoefficients.reduction_one⟩

/-- **The original integer coefficient row is genuinely short exact.**
The native row \(0\to\mathbb Z/4\xrightarrow{i}\mathbb Z/8\xrightarrow{q}\mathbb Z/2\to0\)
is short exact.

**Context.** Original injectivity, middle exactness and surjectivity
were proved from actual original coefficient classes, without tensoring.

Source: derived here. -/
theorem originalRow_shortExact : originalRow.ShortExact where
  exact := originalRow_exact
  mono_f := inclusion_mono
  epi_g := (ModuleCat.epi_iff_surjective _).mpr reduction_surjective

/-- **The original short exact coefficient row has no right section.**
There is no original integer-linear \(s:\mathbb Z/2\to\mathbb Z/8\)
with \(s\gg q=1_{\mathbb Z/2}\).

**Context.** The actual value \(s(1)\) would reduce to one and be
killed by integer two. The only two-torsion values in \(\mathbb Z/8\)
are zero and four, and both have original reduction zero. All eight
original coefficient values are retained in the native finite calculation.

Source: derived here. -/
theorem originalRow_has_no_rightSection :
    ¬ ∃ s : M ⟶ B, s ≫ reduction = 𝟙 M := by
  rintro ⟨s, hs⟩
  have hv := congrArg (fun f : M ⟶ M => f (1 : ZMod 2)) hs
  change reduction (s (1 : ZMod 2)) = (1 : ZMod 2) at hv
  have hz : (2 : ℤ) • s (1 : ZMod 2) = 0 := by
    rw [← s.hom.map_smul, show (2 : ℤ) • (1 : ZMod 2) = 0 from by decide, s.hom.map_zero]
  generalize hb : s (1 : ZMod 2) = b at hv hz
  fin_cases b
  · rw [reduction.hom.map_zero] at hv
    exact (by decide : (0 : ZMod 2) ≠ 1) hv
  · exact (by decide : (2 : ℤ) • (1 : ZMod 8) ≠ 0) hz
  · exact (by decide : (2 : ℤ) • (2 : ZMod 8) ≠ 0) hz
  · exact (by decide : (2 : ℤ) • (3 : ZMod 8) ≠ 0) hz
  · rw [reduction_natCast 4] at hv
    exact (by decide : (4 : ZMod 2) ≠ 1) hv
  · exact (by decide : (2 : ℤ) • (5 : ZMod 8) ≠ 0) hz
  · exact (by decide : (2 : ℤ) • (6 : ZMod 8) ≠ 0) hz
  · exact (by decide : (2 : ℤ) • (7 : ZMod 8) ≠ 0) hz

/-- **The original coefficient image is exactly the reduction kernel.**
One has \(\operatorname{range}(i)=\ker(q)\).

**Context.** This is the actual linear-map range/kernel equality
of the original native exact row, and is used by the later quotient model.

Source: derived here. -/
theorem inclusion_range_eq_reduction_kernel :
    LinearMap.range inclusion.hom = LinearMap.ker reduction.hom :=
  originalRow_exact.moduleCat_range_eq_ker

/-- **The original monicity complex has first map zero and second map i.**
The actual native complex is \(0\to A\xrightarrow{i}B\).

**Context.** The native zero object and original injective coefficient
map form this actual coefficient complex; no End complex is duplicated.

Source: derived here. -/
def originalMonicityComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (0 : (0 : ModuleCat.{0} ℤ) ⟶ A) inclusion zero_comp

/-- **The original monicity complex has zero actual native homology.**
One has \(H(0\to A\xrightarrow{i}B)=0\).

**Context.** The actual coefficient injection is monic, so native
zero-first-map exactness earns this original homology vanishing.

Source: derived here. -/
theorem original_monicity_homology_isZero : IsZero originalMonicityComplex.homology :=
  MathlibExt.TensorCoefficientQuotient.originalCoefficientHomology_isZero _ rfl

end MathlibExtTest.NonflatCoefficientOriginalExactRows
