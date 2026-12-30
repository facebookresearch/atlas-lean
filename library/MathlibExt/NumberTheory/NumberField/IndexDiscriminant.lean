/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.FieldTheory.PrimitiveElement

/-!
# The index–discriminant formula

The discriminant of a full-rank sublattice, the index of a power order and the
squarefree-discriminant criterion for number fields. The lemmas on discriminants of monic
polynomials that the proof uses, as a resultant, under ring maps and for a power basis, are stated
in the namespace `NumberField.CubicIntegralBasis` of
`MathlibExt.NumberTheory.NumberField.CubicIntegralBases211107`, which restates the other results
of this module there.

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08 (July 19, 2020), Proposition 2.24 and
  Remark 2.25, pp. 33–34; Proposition 2.34, p. 37; equation (8) and the preceding paragraph,
  p. 38. https://www.jmilne.org/math/CourseNotes/ANT.pdf
-/

public section

open Module Polynomial NumberField
open scoped IntermediateField

/-- **Discriminant of a full-rank sublattice.** In a commutative ring $B$ free of finite rank over
$\mathbb Z$, let $b$ be a basis and $c$ a basis of a submodule $N$ of the same rank. The
discriminant of $c$ computed with the trace of $B$ equals $[B:N]^2$ times the discriminant of
$b$. Generalising Milne, *Algebraic Number Theory*, Remark 2.25, p. 34, which states it for an
integral domain $B$ with nonzero discriminant. -/
theorem Algebra.discr_eq_index_sq_mul {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℤ B) (N : Submodule ℤ B) (c : Basis ι ℤ N) :
    Algebra.discr ℤ (fun i ↦ (c i : B)) =
      (N.toAddSubgroup.index : ℤ) ^ 2 * Algebra.discr ℤ b := by
  let v : ι → B := fun i ↦ c i
  have h : N.toAddSubgroup.index = (b.det v).natAbs :=
    AddSubgroup.index_eq_natAbs_det b N.toAddSubgroup c
  rw [h, Int.natCast_natAbs, sq_abs, Basis.det_apply]
  change Algebra.discr ℤ v = _
  conv_lhs => rw [← b.toMatrix_map_vecMul v]
  exact Algebra.discr_of_matrix_vecMul b _

/-- **Finite index detected by the trace form.** Let $B$ be a commutative ring with an integral
basis of $m$ elements and nonzero basis discriminant. A tuple of $m$ elements of $B$ generates
an additive subgroup of finite index if and only if its discriminant is nonzero. Generalising
Milne, *Algebraic Number Theory*, Remark 2.25, p. 34, which states it for an integral domain
$B$. -/
theorem Algebra.finiteIndex_span_iff_discr_ne_zero {B ι : Type*} [CommRing B] [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ B) (hb : Algebra.discr ℤ b ≠ 0) (v : ι → B) :
    (Submodule.span ℤ (Set.range v)).toAddSubgroup.FiniteIndex ↔ Algebra.discr ℤ v ≠ 0 := by
  let N := Submodule.span ℤ (Set.range v)
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have h : N.toAddSubgroup.FiniteIndex ↔ LinearIndependent ℤ v := by
    rw [AddSubgroup.finiteIndex_iff_finite_quotient, linearIndependent_iff_card_eq_finrank_span]
    change Finite (B ⧸ N) ↔ Fintype.card ι = finrank ℤ N
    rw [Submodule.finiteQuotient_iff, finrank_eq_card_basis b, eq_comm]
  refine ⟨fun hf ↦ ?_, fun hv ↦ h.mpr (by
    by_contra hli
    exact hv (Algebra.discr_zero_of_not_linearIndependent ℤ hli))⟩
  have hc := Basis.coe_span_apply (h.mp hf)
  have hd := Algebra.discr_eq_index_sq_mul b N (Basis.span (h.mp hf))
  rw [show (fun i ↦ ((Basis.span (h.mp hf) i : N) : B)) = v from funext hc] at hd
  exact hd.trans_ne (mul_ne_zero
    (pow_ne_zero _ (Int.natCast_ne_zero.mpr (AddSubgroup.finiteIndex_iff.mp hf))) hb)

namespace NumberField.CubicIntegralBasis

/-- **Discriminant as a resultant.** For a monic polynomial $f$ of positive degree $n$,
$\operatorname{disc} f=(-1)^{n(n-1)/2}\operatorname{Res}(f,f')$, the resultant taken with
degrees $n$ and $n-1$. -/
theorem discr_as_resultant {R : Type*} [CommRing R] {f : R[X]} (hm : f.Monic)
    (hd : 0 < f.degree) : f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      f.resultant f.derivative f.natDegree (f.natDegree - 1) := by
  rw [resultant_deriv hd, hm.leadingCoeff, mul_one, ← mul_assoc, ← mul_pow]
  simp

/-- **Discriminants of monic polynomials commute with ring maps.** For a ring map $\varphi$ to a
nontrivial ring and a monic $f$ of positive degree, $\varphi(\operatorname{disc} f)$ is the
discriminant of the image of $f$. -/
theorem map_monic_discr {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {f : R[X]} (hm : f.Monic) (hd : 0 < f.natDegree) :
    φ f.discr = (f.map φ).discr := by
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd),
    discr_as_resultant (hm.map φ) (natDegree_pos_iff_degree_pos.mp (by rwa [hm.natDegree_map])),
    hm.natDegree_map, derivative_map, resultant_map_map, map_mul, map_pow, map_neg, map_one]

/-- **Discriminant of a power basis.** For a finite separable field extension with a power basis,
the discriminant of the minimal polynomial of the generator equals the discriminant of the
power basis. -/
theorem discr_minpoly_powerBasis {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L] (pb : PowerBasis F L) :
    (minpoly F pb.gen).discr = Algebra.discr F pb.basis := by
  classical
  let E := AlgebraicClosure F
  let p := minpoly F pb.gen
  have hm : p.Monic := minpoly.monic pb.isIntegral_gen
  have hd : 0 < p.natDegree := minpoly.natDegree_pos pb.isIntegral_gen
  have hn : p.natDegree = finrank F L := pb.natDegree_minpoly.trans pb.finrank.symm
  rw [discr_as_resultant hm (natDegree_pos_iff_degree_pos.mp hd), Algebra.discr_powerBasis_eq_norm,
    ← hn]
  congr 1
  apply (algebraMap F E).injective
  rw [← resultant_map_map, Algebra.norm_eq_prod_embeddings _ E,
    ← hm.natDegree_map (algebraMap F E)]
  rw [resultant_eq_prod_eval _ _ _ (by
    simpa only [natDegree_map] using p.natDegree_derivative_le) (IsAlgClosed.splits _),
    (hm.map _).leadingCoeff, one_pow, one_mul]
  let g := p.derivative.map (algebraMap F E)
  change ((p.aroots E).map g.eval).prod = ∏ σ : L →ₐ[F] E, σ (aeval pb.gen p.derivative)
  rw [Fintype.prod_equiv pb.liftEquiv' _ (fun r ↦ g.eval r.1) (by
    intro σ; simp [g, eval_map_algebraMap, aeval_algHom_apply])]
  rw [Finset.prod_mem_multiset _ _ g.eval (fun _ ↦ rfl), Finset.prod_eq_multiset_prod,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots
      (Separable.map (Algebra.IsSeparable.isSeparable F pb.gen)))]

end NumberField.CubicIntegralBasis

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Index of a power order.** If $\alpha$ is an algebraic integer generating the number field
$K$ over $\mathbb Q$, then the discriminant of its monic minimal polynomial is
$[\mathcal O_K:\mathbb Z[\alpha]]^2 d_K$, where $d_K$ is the signed field discriminant.
Milne, *Algebraic Number Theory*, Proposition 2.34, p. 37, and equation (8), p. 38. -/
theorem discr_minpoly_eq_index_sq_mul_discr (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤) :
    (minpoly ℤ α).discr = ((Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup.index : ℤ) ^ 2 *
      discr K := by
  classical
  let A := Algebra.adjoin ℤ {α}
  let c := Algebra.adjoin.powerBasis' (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  let b := PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := ℚ) (α : K))
    (IntermediateField.adjoin_eq_top_iff.mp hα)
  have hmin : (minpoly ℤ α).map (algebraMap ℤ ℚ) = minpoly ℚ b.gen := by
    rw [PowerBasis.ofAdjoinEqTop_gen,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ α.isIntegral_coe]
    congr 1
    exact α.minpoly_coe.symm
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℤ) α)
  have hc : c.dim = b.dim := by
    rw [← b.natDegree_minpoly, ← hmin, hm.natDegree_map]; rfl
  let z := Module.finBasisOfFinrankEq ℤ (𝓞 K)
    ((RingOfIntegers.rank K).trans (b.finrank.trans hc.symm))
  rw [← discr_eq_discr K z, ← Algebra.discr_eq_index_sq_mul z A.toSubmodule c.basis]
  apply (Int.cast_injective (α := ℚ))
  change algebraMap ℤ ℚ _ = algebraMap ℤ ℚ _
  rw [CubicIntegralBasis.map_monic_discr _ hm
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral α)), hmin,
    CubicIntegralBasis.discr_minpoly_powerBasis, ← Algebra.discr_reindex ℚ b.basis
      (finCongr hc.symm)]
  rw [Algebra.discr_def, Algebra.discr_def, RingHom.map_det]
  congr 1
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Function.comp_apply,
    PowerBasis.basis_eq_pow, Matrix.map_apply, RingHom.mapMatrix_apply,
    Subalgebra.coe_pow, c, Algebra.adjoin.powerBasis'_gen, b, PowerBasis.ofAdjoinEqTop_gen]
  exact (Algebra.coe_trace_int (α ^ (i : ℕ) * α ^ (j : ℕ))).symm

/-- **Squarefree-discriminant criterion.** If $\alpha$ is an algebraic integer generating a number
field $K$ over $\mathbb Q$ and its monic minimal polynomial has squarefree discriminant, then
$\mathbb Z[\alpha]=\mathcal O_K$. Milne, *Algebraic Number Theory*, p. 38, equation (8) and the
preceding paragraph. -/
theorem adjoin_eq_top_of_squarefree_discr_minpoly (α : 𝓞 K) (hα : ℚ⟮(α : K)⟯ = ⊤)
    (hs : Squarefree (minpoly ℤ α).discr) : Algebra.adjoin ℤ {α} = ⊤ := by
  let H := (Algebra.adjoin ℤ {α}).toSubmodule.toAddSubgroup
  have hu : IsUnit (H.index : ℤ) := hs _ <| by
    rw [discr_minpoly_eq_index_sq_mul_discr α hα, pow_two]
    exact dvd_mul_right _ _
  have hi : H.index = 1 := by simpa using Int.natAbs_of_isUnit hu
  have ht := AddSubgroup.index_eq_one.mp hi
  exact Algebra.eq_top_iff.mpr fun x ↦ show x ∈ H from ht ▸ AddSubgroup.mem_top x

end NumberField
