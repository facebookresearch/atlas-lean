/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Smooth.LocalizationQuotientBaseChange
public import MathlibExt.RingTheory.Smooth.IsSmoothAtOfAway
public import MathlibExt.RingTheory.Smooth.PlaneCurveSingular
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Smooth.Locus

/-!
# The converse of the Jacobian criterion for a plane curve over a ring

Let `A` be a ring and `f ∈ A[x, y]` with nonzero image in `κ(P)[x, y]` for every prime `P` of `A`,
and `B = A[x, y]/(f)`. If `A → B` is smooth at a prime `q`, then `f_x ∉ q` or `f_y ∉ q`
(`MvPolynomial.pderiv_notMem_or_of_isSmoothAt`).

The proof reduces to a rational point over a residue field. If `f_x, f_y ∈ q`, choose `g ∉ q` with
`B_g` smooth over `A` (Mathlib's `Algebra.IsSmoothAt.exists_notMem_smooth`), and let `L` be the
residue field of `B_g` at the prime over `q`. The images of `x, y` form an `L`-rational point `p` of
the curve `f_L = 0` over `L`, at which `f_L` has vanishing partial derivatives and `g_L` does not
vanish. The localization of `L[x, y]/(f_L)` away from `g_L` is smooth over `L` by base change
(`MvPolynomial.formallySmooth_localization_away_map`), so `L[x, y]/(f_L)` is smooth over `L` at `p`
(`Algebra.isSmoothAt_of_formallySmooth_localizationAway`), against the case of a rational point
over a field (`MvPolynomial.eval_pderiv_ne_zero_or_of_isSmoothAt`); here `f_L ≠ 0` by the
hypothesis at the kernel of `A → L`.
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

-- Over a field `L`, at an `L`-rational point `p` of the curve `f_L = 0` where `g_L` does not
-- vanish, smoothness of `A[x, y]/(f)_g` over `A` forces a nonvanishing partial derivative.
private theorem eval_pderiv_ne_zero_or_of_formallySmooth_away {A L : Type*} [CommRing A] [Field L]
    [Algebra A L] (f g : MvPolynomial (Fin 2) A)
    [Algebra.FormallySmooth A (Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) g))]
    (hfL : map (algebraMap A L) f ≠ 0) (p : Fin 2 → L) (hf : eval p (map (algebraMap A L) f) = 0)
    (hg : eval p (map (algebraMap A L) g) ≠ 0) :
    eval p (pderiv 0 (map (algebraMap A L) f)) ≠ 0 ∨
      eval p (pderiv 1 (map (algebraMap A L) f)) ≠ 0 := by
  set fL := map (algebraMap A L) f
  set gL := map (algebraMap A L) g
  have : Algebra.FormallySmooth L
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {fL}) gL)) :=
    formallySmooth_localization_away_map f g
  -- the prime of the rational point `p`
  let J : Ideal (MvPolynomial (Fin 2) L) := Ideal.span (Set.range fun i => X i - C (p i))
  have hJ : J = RingHom.ker (eval p) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) fun h hh => ?_
    · rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    · have := sub_C_eval_mem_span_X_sub_C p h
      rwa [RingHom.mem_ker.mp hh, C_0, sub_zero] at this
  have : J.IsPrime := hJ ▸ RingHom.ker_isPrime _
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {fL})) ≤ J := by
    rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hJ,
      RingHom.mem_ker]
    exact hf
  set Qp := J.map (Ideal.Quotient.mk (Ideal.span {fL}))
  have : Qp.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hQp : Qp.comap (Ideal.Quotient.mk (Ideal.span {fL})) = J := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.mpr hker]
  -- smoothness at `p`, and the rational case
  have hgQ : Ideal.Quotient.mk (Ideal.span {fL}) gL ∉ Qp := by
    intro hm
    have hgJ : gL ∈ J := by rw [← hQp]; exact hm
    rw [hJ, RingHom.mem_ker] at hgJ
    exact hg hgJ
  have : Algebra.IsSmoothAt L Qp := Algebra.isSmoothAt_of_formallySmooth_localizationAway _ Qp hgQ
  exact eval_pderiv_ne_zero_or_of_isSmoothAt hfL p Qp hQp

/-- **The converse of the Jacobian criterion for a plane curve over a ring.** Let `A` be a ring,
`f ∈ A[x, y]` with nonzero image in `κ(P)[x, y]` for every prime `P` of `A`, and
`B = A[x, y]/(f)`. If `A → B` is smooth at a prime `q` of `B`, then `∂f/∂x ∉ q` or `∂f/∂y ∉ q`.

This is the "only if" direction of the Jacobian criterion, The Stacks Project, Lemma 10.137.15
(Tag 00TE), for one equation in two variables. There `B` is a relative global complete
intersection (Definition 10.136.5, Tag 00SP): every nonempty fibre of `Spec B → Spec A` has
dimension `1`, which here says exactly that `f` has nonzero image in every `κ(P)[x, y]`, a nonzero
constant image giving an empty fibre. Smoothness at `q` is Definition 10.137.10 (Tag 00TB), which
`Algebra.IsSmoothAt A q` matches here because `B` is finitely presented over `A`.

Source: The Stacks Project, Lemma 10.137.15 (Tag 00TE), Definition 10.136.5 (Tag 00SP) and
Definition 10.137.10 (Tag 00TB). -/
theorem pderiv_notMem_or_of_isSmoothAt {A : Type*} [CommRing A] (f : MvPolynomial (Fin 2) A)
    (hf : ∀ (P : Ideal A) [P.IsPrime], map (algebraMap A P.ResidueField) f ≠ 0)
    (q : Ideal (MvPolynomial (Fin 2) A ⧸ Ideal.span {f})) [q.IsPrime] [Algebra.IsSmoothAt A q] :
    Ideal.Quotient.mk (Ideal.span {f}) (pderiv 0 f) ∉ q ∨
      Ideal.Quotient.mk (Ideal.span {f}) (pderiv 1 f) ∉ q := by
  set B := MvPolynomial (Fin 2) A ⧸ Ideal.span {f}
  by_contra! h
  have : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton f)
  obtain ⟨g', hg'q, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A q
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g'
  set S := Localization.Away (Ideal.Quotient.mk (Ideal.span {f}) g)
  -- the prime of `B_g` over `q`, and its residue field `L`
  have hdisj : Disjoint (Submonoid.powers (Ideal.Quotient.mk (Ideal.span {f}) g) : Set B) q := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hg'q (Ideal.IsPrime.mem_of_pow_mem ‹_› n hn)
  set Q : Ideal S := q.map (algebraMap B S)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ q ‹_› hdisj
  set L := Q.ResidueField
  set ψ : MvPolynomial (Fin 2) A →+* L :=
    (algebraMap S L).comp ((algebraMap B S).comp (Ideal.Quotient.mk _))
  set p : Fin 2 → L := fun i => ψ (X i)
  have hev : ∀ h, eval p (map (algebraMap A L) h) = ψ h := by
    intro h
    rw [eval_map]
    induction h using MvPolynomial.induction_on with
    | C a =>
      rw [eval₂_C, IsScalarTower.algebraMap_apply A S L, IsScalarTower.algebraMap_apply A B S,
        ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      simp only [ψ, RingHom.comp_apply]
    | add a b ha hb => rw [eval₂_add, ha, hb, map_add]
    | mul_X a i ha => rw [eval₂_mul, ha, eval₂_X, map_mul]
  have hψ : ∀ h, Ideal.Quotient.mk (Ideal.span {f}) h ∈ q → ψ h = 0 := fun h hq =>
    Ideal.algebraMap_residueField_eq_zero.mpr (Ideal.mem_map_of_mem _ hq)
  -- the curve over `L`
  set fL := map (algebraMap A L) f
  have hfL : fL ≠ 0 := by
    intro h0
    set P := RingHom.ker (algebraMap A L)
    have : P.IsPrime := RingHom.ker_isPrime _
    refine hf P ?_
    have hc : ∀ m, f.coeff m ∈ P := fun m => by
      have := congrArg (fun x : MvPolynomial (Fin 2) L => x.coeff m) h0
      rw [coeff_map, AddMonoidAlgebra.coeff_zero] at this
      exact RingHom.mem_ker.mpr this
    ext m
    refine (coeff_map _ f m).trans ((Ideal.algebraMap_residueField_eq_zero.mpr (hc m)).trans ?_)
    rw [AddMonoidAlgebra.coeff_zero]
    rfl
  have : Algebra.FormallySmooth A S := inferInstance
  have hfZ : ψ f = 0 := by
    refine hψ f ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
    exact q.zero_mem
  have hgZ : ψ g ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := S) (Ideal.Quotient.mk (Ideal.span {f}) g)).map
      (algebraMap S L)).ne_zero
  rcases eval_pderiv_ne_zero_or_of_formallySmooth_away f g hfL p (by rw [hev, hfZ])
      (by rw [hev]; exact hgZ) with h0 | h1
  · exact h0 (by rw [pderiv_map, hev]; exact hψ _ h.1)
  · exact h1 (by rw [pderiv_map, hev]; exact hψ _ h.2)

end MvPolynomial
