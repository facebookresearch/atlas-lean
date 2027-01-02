/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Bernstein.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Generic coefficient vectors

A property of the coefficient vectors of two sparse Laurent polynomials holds generically when it
holds off the zero set of a nonzero polynomial in the coefficients. Such a property holds
generically when every coefficient vector violating it is the value of a polynomial map, divided
by a power of a polynomial that does not vanish there, at a point of a hypersurface in a space
with no more coordinates than there are coefficients.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.Bernstein

open MathlibExt.AlgebraicGeometry.BernsteinWanted

/-- **Generic property of two coefficient vectors.** For finite supports `A, B ⊆ ℤ²`, a property `P`
of coefficient vectors `a : A → ℂ` and `b : B → ℂ` holds generically when there is a nonzero
polynomial `D` over `ℂ`, in one variable for each element of `A` and one for each element of `B`,
such that `P a b` holds for all `a` and `b` with `D(a, b) ≠ 0`. -/
def IsGeneric (A B : Finset (Fin 2 → ℤ)) (P : (A → ℂ) → (B → ℂ) → Prop) : Prop :=
  ∃ D : MvPolynomial (A ⊕ B) ℂ, D ≠ 0 ∧
    ∀ (a : A → ℂ) (b : B → ℂ), MvPolynomial.eval (Sum.elim a b) D ≠ 0 → P a b

/-- If `P` holds generically and `P a b` implies `Q a b` for all coefficient vectors `a` and `b`,
then `Q` holds generically. -/
theorem IsGeneric.mono {A B : Finset (Fin 2 → ℤ)} {P Q : (A → ℂ) → (B → ℂ) → Prop}
    (h : IsGeneric A B P) (hPQ : ∀ a b, P a b → Q a b) : IsGeneric A B Q := by
  obtain ⟨D, hD, h⟩ := h
  exact ⟨D, hD, fun a b hab ↦ hPQ a b (h a b hab)⟩

/-- If `P` and `Q` hold generically for the supports `A` and `B`, then so does their conjunction. -/
theorem IsGeneric.and {A B : Finset (Fin 2 → ℤ)} {P Q : (A → ℂ) → (B → ℂ) → Prop}
    (hP : IsGeneric A B P) (hQ : IsGeneric A B Q) :
    IsGeneric A B (fun a b ↦ P a b ∧ Q a b) := by
  obtain ⟨D, hD, h⟩ := hP
  obtain ⟨E, hE, h'⟩ := hQ
  refine ⟨D * E, mul_ne_zero hD hE, fun a b hab ↦ ?_⟩
  rw [map_mul] at hab
  exact ⟨h a b (left_ne_zero_of_mul hab), h' a b (right_ne_zero_of_mul hab)⟩

private theorem IsGeneric.of_forall {A B : Finset (Fin 2 → ℤ)} {P : (A → ℂ) → (B → ℂ) → Prop}
    (h : ∀ a b, P a b) : IsGeneric A B P :=
  ⟨1, one_ne_zero, fun a b _ ↦ h a b⟩

/-- Let `s` be a finite set of indices. If the property `P i` holds generically for every `i ∈ s`,
then generically `P i a b` holds for all `i ∈ s` at once. -/
theorem IsGeneric.finset_forall {A B : Finset (Fin 2 → ℤ)} {ι : Type*} (s : Finset ι)
    {P : ι → (A → ℂ) → (B → ℂ) → Prop} (h : ∀ i ∈ s, IsGeneric A B (P i)) :
    IsGeneric A B (fun a b ↦ ∀ i ∈ s, P i a b) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsGeneric.of_forall fun a b i hi ↦ absurd hi (Finset.notMem_empty i)
  | insert j s hj ih =>
    refine ((h j (Finset.mem_insert_self j s)).and
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).mono ?_
    rintro a b ⟨h1, h2⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h1
    · exact h2 i hi

/-- Generically, all coefficients of both vectors are nonzero. -/
theorem generic_coeffs_ne_zero (A B : Finset (Fin 2 → ℤ)) :
    IsGeneric A B (fun a b ↦ (∀ u, a u ≠ 0) ∧ ∀ v, b v ≠ 0) := by
  refine ⟨∏ i, MvPolynomial.X i, Finset.prod_ne_zero_iff.mpr fun i _ ↦ MvPolynomial.X_ne_zero i,
    fun a b hab ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hab
  exact ⟨fun u ↦ by simpa using hab (Sum.inl u) (Finset.mem_univ _),
    fun v ↦ by simpa using hab (Sum.inr v) (Finset.mem_univ _)⟩

section Criterion

variable {σ : Type} [Fintype σ]

open Cardinal

-- The quotient of a polynomial ring by a nonzero prime has transcendence degree smaller than
-- the number of variables.
private theorem trdeg_quotient_lt (f : MvPolynomial σ ℂ) (hf : f ≠ 0)
    [hprime : (Ideal.span {f}).IsPrime] :
    Algebra.trdeg ℂ (MvPolynomial σ ℂ ⧸ Ideal.span {f}) < Fintype.card σ := by
  set Q := MvPolynomial σ ℂ ⧸ Ideal.span {f}
  let x : σ → Q := fun i ↦ Ideal.Quotient.mk _ (MvPolynomial.X i)
  have hx : ¬ AlgebraicIndependent ℂ x := by
    intro h
    apply hf
    apply h.eq_zero_of_aeval_eq_zero
    have : MvPolynomial.aeval x f = Ideal.Quotient.mk (Ideal.span {f}) f := by
      rw [show x = fun i ↦ (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) (MvPolynomial.X i) from rfl,
        ← MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_X_left_apply]
      rfl
    rw [this, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have htop : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have : Ideal.Quotient.mk (Ideal.span {f}) p = MvPolynomial.aeval x p := by
      rw [show x = fun i ↦ (Ideal.Quotient.mkₐ ℂ (Ideal.span {f})) (MvPolynomial.X i) from rfl,
        ← MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_X_left_apply]
      rfl
    rw [this, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) Q := by
    refine ⟨fun y ↦ ?_⟩
    have hy : y ∈ Algebra.adjoin ℂ (Set.range x) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (R := Algebra.adjoin ℂ (Set.range x)) ⟨y, hy⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  rw [← ht.cardinalMk_eq_trdeg]
  by_contra hle
  push Not at hle
  have : Finite t := ((Set.finite_range x).subset hts).to_subtype
  have hle' : Nat.card σ ≤ Nat.card t := by
    rw [← Nat.cast_card (α := t)] at hle
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hle
  choose g hg using fun s : t ↦ hts s.2
  have ginj : Function.Injective g := fun s s' h ↦ Subtype.ext (by rw [← hg s, ← hg s', h])
  have gbij := ginj.bijective_of_nat_card_le hle'
  apply hx
  have hxe : x = Subtype.val ∘ (Equiv.ofBijective g gbij).symm := by
    funext i
    obtain ⟨s, rfl⟩ := gbij.2 i
    simp only [Function.comp_apply]
    rw [hg s]
    congr 1
    exact ((Equiv.ofBijective g gbij).symm_apply_apply s).symm
  rw [hxe]
  exact ht.1.comp _ (Equiv.injective _)

-- One prime factor of the hypersurface: a nonzero polynomial relation among the values of
-- the map on its zero set, where the denominator does not vanish.
private theorem exists_relation_of_prime {ι : Type} [Fintype ι]
    (hcard : Fintype.card σ ≤ Fintype.card ι)
    (f r : MvPolynomial σ ℂ) (hf : Prime f) (hfr : ¬ f ∣ r) (p : ι → MvPolynomial σ ℂ) (k : ℕ) :
    ∃ D : MvPolynomial ι ℂ, D ≠ 0 ∧ ∀ w : σ → ℂ, MvPolynomial.eval w f = 0 →
      MvPolynomial.eval w r ≠ 0 →
        MvPolynomial.eval (fun i ↦ MvPolynomial.eval w (p i) / MvPolynomial.eval w r ^ k) D =
          0 := by
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  set Q := MvPolynomial σ ℂ ⧸ Ideal.span {f}
  set rr : Q := Ideal.Quotient.mk _ r
  have hrr : rr ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact hfr h
  set L := Localization.Away rr
  have hle : Submonoid.powers rr ≤ nonZeroDivisors Q :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hrr
  have : IsDomain L := IsLocalization.isDomain_localization hle
  have : FaithfulSMul Q L :=
    (faithfulSMul_iff_algebraMap_injective Q L).mpr (IsLocalization.injective L hle)
  have : FaithfulSMul ℂ Q :=
    (faithfulSMul_iff_algebraMap_injective ℂ Q).mpr (algebraMap ℂ Q).injective
  have : Algebra.IsAlgebraic Q L := IsLocalization.isAlgebraic L (Submonoid.powers rr)
  have htr : Algebra.trdeg ℂ L = Algebra.trdeg ℂ Q := by
    have h := trdeg_add_eq ℂ Q (A := L)
    rw [trdeg_eq_zero (R := Q) (A := L), add_zero] at h
    exact h.symm
  let e : ι → L := fun i ↦
    algebraMap Q L (Ideal.Quotient.mk _ (p i)) * (IsLocalization.Away.invSelf rr) ^ k
  have hne : ¬ AlgebraicIndependent ℂ e := by
    intro h
    have h1 := h.cardinalMk_le_trdeg
    rw [htr, Cardinal.mk_fintype] at h1
    have h2 : (Fintype.card ι : Cardinal) < Fintype.card σ :=
      lt_of_le_of_lt h1 (trdeg_quotient_lt f hf.ne_zero)
    exact absurd (by exact_mod_cast h2 : Fintype.card ι < Fintype.card σ) (not_lt.mpr hcard)
  rw [algebraicIndependent_iff] at hne
  push Not at hne
  obtain ⟨D, hD0, hD⟩ := hne
  refine ⟨D, hD, fun w hfw hrw ↦ ?_⟩
  let ev : Q →+* ℂ := Ideal.Quotient.lift (Ideal.span {f}) (MvPolynomial.eval w) (by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hfw])
  have hev : ∀ x, ev (Ideal.Quotient.mk _ x) = MvPolynomial.eval w x := fun x ↦
    Ideal.Quotient.lift_mk _ _ _
  have hu : IsUnit (ev rr) := by
    rw [hev]
    exact isUnit_iff_ne_zero.mpr hrw
  let evL : L →+* ℂ := IsLocalization.Away.lift rr hu
  have hC : evL.comp (algebraMap ℂ L) = RingHom.id ℂ := by
    ext c
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
    rw [IsScalarTower.algebraMap_apply ℂ Q L, IsLocalization.Away.lift_eq]
    change ev (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
    rw [hev, MvPolynomial.eval_C]
  have hinv : evL (IsLocalization.Away.invSelf rr) = (MvPolynomial.eval w r)⁻¹ := by
    have h1 := congrArg evL (IsLocalization.Away.mul_invSelf (S := L) rr)
    rw [map_mul, IsLocalization.Away.lift_eq, map_one, hev] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have he : ∀ i, evL (e i) = MvPolynomial.eval w (p i) / MvPolynomial.eval w r ^ k := by
    intro i
    simp only [e, map_mul, map_pow, evL, IsLocalization.Away.lift_eq]
    rw [show IsLocalization.Away.lift rr hu (IsLocalization.Away.invSelf rr) =
      (MvPolynomial.eval w r)⁻¹ from hinv, hev, div_eq_mul_inv, inv_pow]
  have := congrArg evL hD0
  rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, hC] at this
  rw [← this]
  simp only [he]
  rfl

/-- **Criterion for genericity.** Let `σ` be a finite type with at most as many elements as `A ⊕ B`,
let `q ≠ 0`, `r` and `p i`, for `i` in `A ⊕ B`, be complex polynomials in variables indexed by `σ`,
and let `k` be a natural number. Suppose that for all coefficient vectors `(a, b)` violating `P`
there is a point `w` with `q(w) = 0` and `r(w) ≠ 0` such that the coefficient of index `i` times
`r(w)^k` equals `p i (w)` for every `i`. Then `P` holds generically. -/
theorem isGeneric_of_cover {A B : Finset (Fin 2 → ℤ)}
    (hcard : Fintype.card σ ≤ Fintype.card (A ⊕ B)) (q r : MvPolynomial σ ℂ) (hq : q ≠ 0)
    (p : A ⊕ B → MvPolynomial σ ℂ) (k : ℕ) {P : (A → ℂ) → (B → ℂ) → Prop}
    (hP : ∀ a b, ¬ P a b → ∃ w : σ → ℂ, MvPolynomial.eval w q = 0 ∧
      MvPolynomial.eval w r ≠ 0 ∧
      ∀ i, Sum.elim a b i * MvPolynomial.eval w r ^ k = MvPolynomial.eval w (p i)) :
    IsGeneric A B P := by
  classical
  let Dfun : MvPolynomial σ ℂ → MvPolynomial (A ⊕ B) ℂ := fun f ↦
    if h : Prime f ∧ ¬ f ∣ r then
      Classical.choose (exists_relation_of_prime hcard f r h.1 h.2 p k) else 1
  have hDfun : ∀ f, Dfun f ≠ 0 := by
    intro f
    simp only [Dfun]
    split_ifs with h
    · exact (Classical.choose_spec (exists_relation_of_prime hcard f r h.1 h.2 p k)).1
    · exact one_ne_zero
  refine ⟨((UniqueFactorizationMonoid.factors q).map Dfun).prod, ?_, fun a b hab ↦ ?_⟩
  · rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map]
    rintro ⟨f, -, hf⟩
    exact hDfun f hf
  by_contra hPab
  obtain ⟨w, hqw, hrw, hw⟩ := hP a b hPab
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hq
  have hprod : MvPolynomial.eval w (UniqueFactorizationMonoid.factors q).prod = 0 := by
    have h1 := congrArg (MvPolynomial.eval w) hu
    rw [map_mul, hqw] at h1
    have h2 : MvPolynomial.eval w (u : MvPolynomial σ ℂ) ≠ 0 :=
      ((u.isUnit).map (MvPolynomial.eval w)).ne_zero
    exact (mul_eq_zero.mp h1).resolve_right h2
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
  obtain ⟨f, hf, hfw⟩ := hprod
  have hfp : Prime f := UniqueFactorizationMonoid.prime_of_factor f hf
  have hfr : ¬ f ∣ r := by
    rintro ⟨c, rfl⟩
    apply hrw
    rw [map_mul, hfw, zero_mul]
  have hval : Sum.elim a b = fun i ↦ MvPolynomial.eval w (p i) / MvPolynomial.eval w r ^ k := by
    funext i
    rw [← hw i, mul_div_cancel_right₀ _ (pow_ne_zero _ hrw)]
  apply hab
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map]
  refine Multiset.mem_map.mpr ⟨f, hf, ?_⟩
  have hcond : Prime f ∧ ¬ f ∣ r := ⟨hfp, hfr⟩
  simp only [Function.comp_apply, Dfun, hcond]
  rw [hval]
  exact (Classical.choose_spec (exists_relation_of_prime hcard f r hfp hfr p k)).2 w hfw hrw

/-- **Criterion for genericity, without a hypersurface.** Let `σ` be a finite type with fewer
elements than `A ⊕ B`, let `r` and `p i`, for `i` in `A ⊕ B`, be complex polynomials in variables
indexed by `σ`, and let `k` be a natural number. Suppose that for all coefficient vectors `(a, b)`
violating `P` there is a point `w` with `r(w) ≠ 0` such that the coefficient of index `i` times
`r(w)^k` equals `p i (w)` for every `i`. Then `P` holds generically. -/
theorem isGeneric_of_cover' {A B : Finset (Fin 2 → ℤ)}
    (hcard : Fintype.card σ < Fintype.card (A ⊕ B)) (r : MvPolynomial σ ℂ)
    (p : A ⊕ B → MvPolynomial σ ℂ) (k : ℕ) {P : (A → ℂ) → (B → ℂ) → Prop}
    (hP : ∀ a b, ¬ P a b → ∃ w : σ → ℂ, MvPolynomial.eval w r ≠ 0 ∧
      ∀ i, Sum.elim a b i * MvPolynomial.eval w r ^ k = MvPolynomial.eval w (p i)) :
    IsGeneric A B P := by
  refine isGeneric_of_cover (σ := Option σ) (by rw [Fintype.card_option]; omega)
    (MvPolynomial.X none) (MvPolynomial.rename some r) (MvPolynomial.X_ne_zero _)
    (fun i ↦ MvPolynomial.rename some (p i)) k fun a b h ↦ ?_
  obtain ⟨w, hr, hw⟩ := hP a b h
  refine ⟨fun o ↦ o.elim 0 w, by simp, ?_, fun i ↦ ?_⟩
  · rw [MvPolynomial.eval_rename]
    exact hr
  · rw [MvPolynomial.eval_rename, MvPolynomial.eval_rename]
    exact hw i

end Criterion

end MathlibExt.AlgebraicGeometry.Bernstein
