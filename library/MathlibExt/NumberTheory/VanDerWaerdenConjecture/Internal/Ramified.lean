/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.Imprimitive
public import MathlibExt.NumberTheory.DisjointUnitSums.PowerOrdering
import MathlibExt.NumberTheory.FunctionField.Multiplicity

/-!
# Van der Waerden's conjecture: ramified primes

For `p ∈ exceptional n H` with `noSwap p`, reduction at a prime ramified in the splitting field
has at most `n - 2` distinct geometric roots. We count singular polynomials over a finite field
and sieve over products of odd ramified primes comparable to `H`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}
open NumberField
open scoped NumberField

/-- The splitting field of `p` over `ℚ`. -/
abbrev L (p : ℤ[X]) := (qpoly p).SplittingField

/-- The splitting field of `p` is a number field. -/
local instance nf (p : ℤ[X]) : NumberField (L p) := by
  exact ⟨⟩

/-- The splitting field of `p` is Galois over `ℚ`. -/
local instance galL (p : ℤ[X]) : IsGalois ℚ (L p) := by
  have : Normal ℚ (L p) := SplittingField.instNormal (qpoly p)
  exact ⟨⟩

/-- If a prime `ℓ` divides the discriminant of a Galois number field `F`, then some prime ideal `P`
containing `ℓ` has an automorphism `σ ≠ 1` with `σ x - x ∈ P` for every algebraic integer `x` of
`F`. -/
lemma inertia_of_dvd {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
    {ℓ : ℤ} (hℓ : Prime ℓ) (hd : ℓ ∣ NumberField.discr F) :
    ∃ (P : Ideal (𝓞 F)), P.IsPrime ∧ (ℓ : 𝓞 F) ∈ P ∧ ∃ σ : Gal(F/ℚ), σ ≠ 1 ∧
      ∀ x : 𝓞 F, galRestrict ℤ ℚ F (𝓞 F) σ x - x ∈ P := by
  let : MulSemiringAction Gal(F/ℚ) (𝓞 F) := IsIntegralClosure.MulSemiringAction ℤ ℚ F (𝓞 F)
  have : IsGaloisGroup Gal(F/ℚ) ℤ (𝓞 F) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ F
  have hram : ¬ Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {ℓ}) := by
    rw [← NumberField.not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hℓ]; exact not_not.mpr hd
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one] at hram
  push Not at hram
  obtain ⟨P, hp, hpo, hidx⟩ := hram
  have h₀ : (Ideal.span {ℓ}).IsPrime := (Ideal.span_singleton_prime hℓ.ne_zero).mpr hℓ
  have he : Nat.card (P.inertia Gal(F/ℚ)) ≠ 1 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {ℓ}),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(F/ℚ)]
    exact hidx
  obtain ⟨σ, hσ⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (mt Subgroup.card_eq_one.mpr he)
  refine ⟨P, hp, ?_, σ.val, (fun h ↦ hσ (Subtype.ext h)), ?_⟩
  · have hm : ℓ ∈ P.under ℤ := by
      rw [← hpo.over]
      exact Ideal.subset_span (Set.mem_singleton _)
    change algebraMap ℤ (𝓞 F) ℓ ∈ P at hm
    simpa using hm
  · exact Ideal.mem_inertia.mp σ.property

/-- If a permutation `σ ≠ 1` of a finite set `α` is not a transposition and satisfies `f (σ x) = f
x` for every `x`, then `f` takes at most `|α| - 2` values. -/
lemma drop_two {α β : Type*} [Fintype α] [DecidableEq α] (f : α → β)
    (σ : Equiv.Perm α) (hσ : σ ≠ 1) (hs : ¬ σ.IsSwap) (hf : ∀ x, f (σ x) = f x) :
    (Set.range f).ncard + 2 ≤ Fintype.card α := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra! h
    exact hσ (Equiv.ext h)
  obtain ⟨y, hy, hyx, hys⟩ : ∃ y, σ y ≠ y ∧ y ≠ x ∧ y ≠ σ x := by
    by_contra! h
    apply hs
    refine ⟨x, σ x, hx.symm, ?_⟩
    have fix (z : α) (hz : z ≠ x) (hz' : z ≠ σ x) : σ z = z := by
      by_contra hn
      exact hz' (h z hn hz)
    ext z
    by_cases hz : z = x
    · subst z; simp
    by_cases hz' : z = σ x
    · subst z
      rw [Equiv.swap_apply_right]
      by_contra he
      have hn : σ (σ x) ≠ σ x := σ.injective.ne hx
      exact hn (σ.injective (fix _ he hn))
    rw [fix _ hz hz', Equiv.swap_apply_of_ne_of_ne hz hz']
  let S := (Finset.univ.erase x).erase y
  have hmem : σ x ∈ S := Finset.mem_erase.mpr ⟨hys.symm,
    Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩⟩
  have hsub : Set.range f ⊆ f '' (S : Set α) := by
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = x
    · subst z; exact ⟨σ x, hmem, hf x⟩
    by_cases hzy : z = y
    · subst z
      by_cases hy' : σ y = x
      · exact ⟨σ x, hmem, by rw [hf, ← hy', hf]⟩
      exact ⟨σ y, Finset.mem_erase.mpr ⟨hy, Finset.mem_erase.mpr ⟨hy', Finset.mem_univ _⟩⟩, hf y⟩
    exact ⟨z, Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩⟩, rfl⟩
  have hl := (Set.ncard_le_ncard hsub (S.finite_toSet.image _)).trans
    (Set.ncard_image_le S.finite_toSet)
  have hy' : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩
  have hpos : 0 < (Finset.univ.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
  rw [Set.ncard_coe_finset, show S = (Finset.univ.erase x).erase y from rfl,
    Finset.card_erase_of_mem hy', Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at hl
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hpos
  omega

/-- The root `x` of `p` in `K`, seen in the splitting field of `p`. -/
abbrev inL (x : R p) : L p := ((Gal.rootsEquivRootsAux (qpoly p) K).symm x).val

/-- `inL x` is a root of `p` in its splitting field. -/
lemma root_L (x : R p) : (p.map (algebraMap ℤ (L p))).eval (inL x) = 0 := by
  have hr := (mem_rootSet.mp ((Gal.rootsEquivRootsAux (qpoly p) K).symm x).property).2
  rw [aeval_def, ← eval_map] at hr
  unfold qpoly at hr
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
  exact hr

/-- For monic `p`, the root `inL x` as an algebraic integer of the splitting field of `p`. -/
def intRoot (hm : p.Monic) (x : R p) : 𝓞 (L p) :=
  ⟨inL x, ⟨p, hm, by rw [← eval_map]; exact root_L x⟩⟩

private lemma intRoot_action (hm : p.Monic) (σ : (qpoly p).Gal) (x : R p) :
    intRoot hm (Gal.galActionHom (qpoly p) K σ x) = galRestrict ℤ ℚ (L p) (𝓞 (L p)) σ
      (intRoot hm x) := by
  apply RingOfIntegers.ext
  refine Eq.trans ?_ (algebraMap_galRestrict_apply ℤ (show Gal(L p/ℚ) from σ) (intRoot hm x)).symm
  change inL (σ • x) = σ (inL x)
  unfold inL
  rw [Gal.smul_def, Equiv.symm_apply_apply]
  rfl

/-- A polynomial of `exceptional n H` is the product of `X - intRoot x` over its roots `x`. -/
lemma intRoot_prod (hp : p ∈ exceptional n H) :
    (∏ x : R p, (X - C (intRoot hp.1.1 x))) = p.map (algebraMap ℤ (𝓞 (L p))) := by
  classical
  apply Polynomial.map_injective (algebraMap (𝓞 (L p)) (L p)) (fun _ _ h ↦ RingOfIntegers.ext h)
  rw [Polynomial.map_prod, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  simp only [Polynomial.map_sub, map_X, map_C]
  change (∏ x : R p, (X - C (inL x))) = p.map (algebraMap ℤ (L p))
  have hmon := monic_prod_X_sub_C (inL (p := p)) Finset.univ
  have hd : (∏ x : R p, (X - C (inL x))).degree = ↑n := by
    rw [degree_eq_natDegree hmon.ne_zero, natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, root_card hp]
  have hin : Injective (inL (p := p)) :=
    Subtype.val_injective.comp (Gal.rootsEquivRootsAux _ _).symm.injective
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ hin.injOn ?_ ?_ ?_ ?_
  · rw [hd, Finset.card_univ, root_card hp]
  · rw [hd, hp.1.1.degree_map, hp.1.2.1]
  · rw [hmon.leadingCoeff, (hp.1.1.map _).leadingCoeff]
  · intro x _
    rw [root_L x, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)

/-- Over some domain in which `ℓ` is zero, `p` is a product of `n` monic linear factors and the
number of distinct roots plus two is at most `n`. -/
def strong (p : ℤ[X]) (n : ℕ) (ℓ : ℤ) : Prop :=
  ∃ (F : Type) (_ : CommRing F) (_ : IsDomain F), (ℓ : F) = 0 ∧
    ∃ r : Fin n → F, p.map (algebraMap ℤ F) = ∏ i, (X - C (r i)) ∧
      (Set.range r).ncard + 2 ≤ n

/-- If `p ∈ exceptional n H` satisfies `noSwap p` and a prime `ℓ` divides the discriminant of `L p`,
then `p` is strong at `ℓ`. -/
theorem strong_of_ramified (hp : p ∈ exceptional n H) (hs : noSwap p) {ℓ : ℤ}
    (hℓ : Prime ℓ) (hd : ℓ ∣ NumberField.discr (L p)) : strong p n ℓ := by
  classical
  obtain ⟨P, hP, hℓP, σ, hσ, hi⟩ := inertia_of_dvd hℓ hd
  let F := 𝓞 (L p) ⧸ P
  let red := Ideal.Quotient.mk P
  let f := fun x ↦ red (intRoot hp.1.1 x)
  let π := Gal.galActionHom (qpoly p) K σ
  have hπ : π ≠ 1 := by
    intro h
    exact hσ (Gal.galActionHom_injective (qpoly p) K (h.trans (map_one _).symm))
  have hinv (x : R p) : f (π x) = f x := by
    unfold f π red
    apply Ideal.Quotient.eq.mpr
    exact (congrArg (fun y ↦ y - intRoot hp.1.1 x ∈ P)
      (intRoot_action hp.1.1 σ x)).mpr (hi _)
  let e := Fintype.equivFinOfCardEq (root_card hp)
  refine ⟨F, inferInstance, inferInstance, ?_, f ∘ e.symm, ?_, ?_⟩
  · simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hℓP
  · have h := congrArg (Polynomial.map red) (intRoot_prod hp)
    rw [Polynomial.map_map, Polynomial.map_prod] at h
    simp only [Polynomial.map_sub, map_X, map_C] at h
    have hcomp : red.comp (algebraMap ℤ (𝓞 (L p))) = algebraMap ℤ F := Subsingleton.elim _ _
    rw [hcomp] at h
    refine h.symm.trans (Fintype.prod_equiv e _ _ ?_)
    intro x
    simp [f]
  · rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact (drop_two f π hπ (hs π ⟨σ, rfl⟩) hinv).trans_eq (root_card hp)

private lemma dvd_derivative_times_distinct {F : Type} [CommRing F] [Nontrivial F] (r : Fin n → F) :
    ∃ D : F[X], D.Monic ∧ D.natDegree = (Set.range r).ncard ∧
    (∏ i, (X - C (r i))) ∣ derivative (∏ i, (X - C (r i))) * D := by
  classical
  let S := Finset.univ.image r
  let D := ∏ x ∈ S, (X - C x)
  refine ⟨D, monic_prod_X_sub_C id S, ?_, ?_⟩
  · nontriviality F
    have he : Set.range r = (S : Set F) := by simp [S]
    rw [he, Set.ncard_coe_finset]
    exact natDegree_finsetProd_X_sub_C_eq_card S id
  · rw [derivative_prod_finset, Finset.sum_mul]
    apply Finset.dvd_sum
    intro i hi
    have hh : X - C (r i) ∣ D := Finset.dvd_prod_of_mem (fun x ↦ X - C x)
      (Finset.mem_image_of_mem r hi)
    rw [derivative_X_sub_C, mul_one, mul_comm, ← Finset.mul_prod_erase _ _ hi]
    exact mul_dvd_mul hh (dvd_refl _)

/-- The reduction of `p` modulo `ℓ`. -/
abbrev reduce (p : ℤ[X]) (ℓ : ℕ) := p.map (algebraMap ℤ (ZMod ℓ))

/-- If `p ∈ box n H` is strong at a prime `ℓ`, then the gcd of `p` and its derivative modulo `ℓ` has
degree at least two. -/
lemma gcd_degree {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hp : p ∈ box n H) (hs : strong p n ℓ) :
    2 ≤ (EuclideanDomain.gcd (reduce p ℓ) (derivative (reduce p ℓ))).natDegree := by
  classical
  obtain ⟨F, hF, hdom, hzero, r, hr, hc⟩ := hs
  rw [Int.cast_natCast] at hzero
  have : CharP F ℓ := ringChar.of_eq (((Nat.dvd_prime hℓ.out).mp (ringChar.dvd hzero)).resolve_left
    CharP.ringChar_ne_one)
  let φ := ZMod.castHom (dvd_refl ℓ) F
  let f := reduce p ℓ
  have hmap : f.map φ = ∏ i, (X - C (r i)) := by
    unfold f reduce
    rw [Polynomial.map_map, show φ.comp (algebraMap ℤ (ZMod ℓ)) = algebraMap ℤ F from
      Subsingleton.elim _ _, hr]
  obtain ⟨D, hD, hd, hdiv⟩ := dvd_derivative_times_distinct r
  rw [← hmap] at hdiv
  let d := EuclideanDomain.gcd f (derivative f)
  have hm : f.Monic := hp.1.map _
  have hne : d ≠ 0 := ne_zero_of_dvd_ne_zero hm.ne_zero (EuclideanDomain.gcd_dvd_left _ _)
  have ht : f.map φ ∣ d.map φ * D := by
    unfold d
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, ← derivative_map, add_mul, mul_right_comm (derivative _) _ D]
    exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (dvd_mul_of_dvd_left hdiv _)
  have hl := natDegree_le_of_dvd ht (mul_ne_zero (map_ne_zero hne) hD.ne_zero)
  rw [hm.natDegree_map, natDegree_mul (map_ne_zero hne) hD.ne_zero, hd] at hl
  have hd' : f.natDegree = n := (hp.1.natDegree_map _).trans
    (natDegree_eq_of_degree_eq_some hp.2.1)
  have hle : (d.map φ).natDegree ≤ d.natDegree := natDegree_map_le
  change 2 ≤ d.natDegree
  omega

section Local

variable {F : Type} [Field F] {f q : F[X]}

private lemma square_of_separable (hq : q.Separable) (h : q ∣ f) (h' : q ∣ derivative f) :
    q ^ 2 ∣ f := by
  obtain ⟨r, rfl⟩ := h
  rw [derivative_mul] at h'
  have hc : IsCoprime q (derivative q) := hq
  have hr : q ∣ r := hc.dvd_of_dvd_mul_left ((dvd_add_left (dvd_mul_right _ _)).mp h')
  rw [sq]
  exact mul_dvd_mul (dvd_refl _) hr

private lemma cube_of_separable (h2 : (2 : F) ≠ 0) (hq : q.Separable) (hne : q ≠ 0)
    (h : q ^ 2 ∣ f) (h' : q ^ 2 ∣ derivative f) : q ^ 3 ∣ f := by
  obtain ⟨r, rfl⟩ := h
  rw [derivative_mul] at h'
  have hd : q ^ 2 ∣ derivative (q ^ 2) * r := (dvd_add_left (dvd_mul_right _ _)).mp h'
  have hc : IsCoprime q (derivative q) := hq
  have hunit : IsUnit (C (2 : F)) := (isUnit_iff_ne_zero.mpr h2).map C
  have he : derivative (q ^ 2) * r = q * (C (2 : F) * (derivative q * r)) := by
    rw [derivative_pow]; norm_num; ring
  rw [he, sq, mul_dvd_mul_iff_left hne] at hd
  have hr := hc.dvd_of_dvd_mul_left ((hunit.dvd_mul_left).mp hd)
  rw [pow_succ]
  exact mul_dvd_mul (dvd_refl _) hr

/-- The monic polynomials of degree `n` over `F` divisible by the square of a monic polynomial of
degree at least two or by the cube of a monic linear one. -/
def singular (n : ℕ) (F : Type) [Field F] : Set F[X] :=
  {f | f.Monic ∧ f.natDegree = n ∧
    ∃ q : F[X], q.Monic ∧ ((2 ≤ q.natDegree ∧ q ^ 2 ∣ f) ∨ (q.natDegree = 1 ∧ q ^ 3 ∣ f))}

/-- Over a perfect field with `2 ≠ 0`, a monic `f` of degree `n` whose gcd with its derivative has
degree at least two lies in `singular n F`. -/
lemma singular_of_gcd [DecidableEq F] [PerfectField F] (h2 : (2 : F) ≠ 0)
    (hf : f.Monic) (hd : f.natDegree = n)
    (hk : 2 ≤ (EuclideanDomain.gcd f (derivative f)).natDegree) : f ∈ singular n F := by
  let d := EuclideanDomain.gcd f (derivative f)
  have hd₁ : d ∣ f := EuclideanDomain.gcd_dvd_left _ _
  have hd₂ : d ∣ derivative f := EuclideanDomain.gcd_dvd_right _ _
  have hd₀ : d ≠ 0 := ne_zero_of_dvd_ne_zero hf.ne_zero hd₁
  refine ⟨hf, hd, ?_⟩
  by_cases hsq : Squarefree d
  · refine ⟨normalize d, monic_normalize hd₀, Or.inl ⟨by rw [natDegree_normalize]; exact hk, ?_⟩⟩
    have h : Squarefree (normalize d) := hsq.squarefree_of_dvd (normalize_dvd_iff.mpr (dvd_refl _))
    exact square_of_separable (PerfectField.separable_iff_squarefree.mpr h)
      (normalize_dvd_iff.mpr hd₁) (normalize_dvd_iff.mpr hd₂)
  · unfold Squarefree at hsq
    push Not at hsq
    obtain ⟨q, hq, hqu⟩ := hsq
    have hq₀ : q ≠ 0 := by rintro rfl; simp [hd₀] at hq
    have hqn : q.natDegree ≠ 0 := by
      intro h; apply hqu
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hq₀, h, Nat.cast_zero]
    have hq' : (normalize q) ^ 2 ∣ d := by
      rw [sq]; exact (mul_dvd_mul (normalize_dvd_iff.mpr (dvd_refl q))
        (normalize_dvd_iff.mpr (dvd_refl q))).trans hq
    refine ⟨normalize q, monic_normalize hq₀, ?_⟩
    rw [natDegree_normalize]
    by_cases hq1 : q.natDegree = 1
    · have hirr := irreducible_of_degree_eq_one (p := normalize q) (by
        rw [degree_eq_natDegree (monic_normalize hq₀).ne_zero, natDegree_normalize, hq1,
          Nat.cast_one])
      exact Or.inr
        ⟨hq1, cube_of_separable h2 (PerfectField.separable_of_irreducible hirr) hirr.ne_zero
        (hq'.trans hd₁) (hq'.trans hd₂)⟩
    · exact Or.inl ⟨by omega, hq'.trans hd₁⟩

/-- The monic polynomials of degree `d` over `F`. -/
def monicSet (F : Type) [Field F] (d : ℕ) := {f : F[X] | f.Monic ∧ f.natDegree = d}

private lemma monicSet_eq (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    monicSet F d = ↑(MetaMathlibExt.fixedDegreeMonic F d) := by
  ext; simp [monicSet, MetaMathlibExt.mem_fixedDegreeMonic]

variable [Finite F]

/-- Over a finite field, `monicSet F d` is finite. -/
lemma monicSet_finite (F : Type) [Field F] [Finite F] (d : ℕ) : (monicSet F d).Finite := by
  classical
  let _ := Fintype.ofFinite F
  rw [monicSet_eq]
  exact Finset.finite_toSet _

/-- Over a finite field `F`, `monicSet F d` has `|F| ^ d` elements. -/
lemma monicSet_card (F : Type) [Field F] [Finite F] (d : ℕ) :
    (monicSet F d).ncard = (Nat.card F) ^ d := by
  classical
  let _ := Fintype.ofFinite F
  rw [monicSet_eq, Set.ncard_coe_finset, MetaMathlibExt.card_fixedDegreeMonic,
    Nat.card_eq_fintype_card]

private def mult (d : ℕ) : ℕ := if d = 1 then 3 else 2

private def repeated (n d : ℕ) (F : Type) [Field F] : Set F[X] :=
  Set.image2 (fun q r ↦ q ^ mult d * r) (monicSet F d) (monicSet F (n - mult d * d))

private lemma repeated_finite (F : Type) [Field F] [Finite F] (n d : ℕ) :
    (repeated n d F).Finite :=
  Set.Finite.image2 _ (monicSet_finite _ _) (monicSet_finite _ _)

private lemma repeated_card (F : Type) [Field F] [Finite F] (n d : ℕ)
    (hd : d ∈ Finset.Icc 1 (n - 2)) :
    (repeated n d F).ncard ≤ Nat.card F ^ (n - 2) := by
  refine (Set.ncard_image2_le (monicSet_finite _ _) (monicSet_finite _ _)).trans ?_
  rw [monicSet_card, monicSet_card, ← pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hd
  unfold mult
  split <;> omega

private lemma singular_cover (F : Type) [Field F] (n : ℕ) :
    singular n F ⊆ ⋃ d ∈ Finset.Icc 1 (n - 2), repeated n d F := by
  rintro f ⟨hf, hd, q, hq, h⟩
  have hpos : 1 ≤ q.natDegree := by rcases h with h|h <;> omega
  have hdvd : q ^ mult q.natDegree ∣ f := by
    unfold mult
    split <;> rcases h with h|h <;> first | exact h.2 | omega
  obtain ⟨r, rfl⟩ := hdvd
  have hr := (hq.pow _).of_mul_monic_left hf
  rw [(hq.pow _).natDegree_mul hr, natDegree_pow] at hd
  have hdeg : q.natDegree ≤ n - 2 := by
    unfold mult at hd
    split at hd <;> omega
  refine Set.mem_iUnion₂.mpr ⟨q.natDegree, Finset.mem_Icc.mpr ⟨hpos, hdeg⟩,
    q, ⟨hq, rfl⟩, r, ⟨hr, by omega⟩, rfl⟩

private lemma singular_finite (F : Type) [Field F] [Finite F] (n : ℕ) : (singular n F).Finite :=
  (monicSet_finite F n).subset fun _ h ↦ ⟨h.1, h.2.1⟩

private theorem singular_card (F : Type) [Field F] [Finite F] (n : ℕ) :
    (singular n F).ncard ≤ (n - 2) * Nat.card F ^ (n - 2) := by
  let I := Finset.Icc 1 (n - 2)
  have hf : (⋃ d ∈ I, repeated n d F).Finite :=
    I.finite_toSet.biUnion fun d _ ↦ repeated_finite F n d
  refine (Set.ncard_le_ncard (singular_cover F n) hf).trans
    ((I.set_ncard_biUnion_le (fun d ↦ repeated n d F)).trans ?_)
  refine (Finset.sum_le_sum fun d hd ↦ repeated_card F n d hd).trans_eq ?_
  simp [Nat.card_Icc]

end Local

private lemma singular_of_ramified {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ' : 2 < ℓ)
    (hp : p ∈ exceptional n H) (hs : noSwap p) (hd : (ℓ : ℤ) ∣ NumberField.discr (L p)) :
    reduce p ℓ ∈ singular n (ZMod ℓ) := by
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    have h : ¬ ℓ ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hℓ'
    simpa using mt (CharP.cast_eq_zero_iff (ZMod ℓ) ℓ 2).mp h
  refine singular_of_gcd h2 (hp.1.1.map _) ?_ (gcd_degree hp.1
    (strong_of_ramified hp hs (Nat.prime_iff_prime_int.mp hℓ.out) hd))
  rw [hp.1.1.natDegree_map]
  exact natDegree_eq_of_degree_eq_some hp.1.2.1

/-- The polynomials of `primitiveExceptions n H` whose splitting field has discriminant divisible by
every element of `s`. -/
def ramSet (n H : ℕ) (s : Finset ℕ) : Set ℤ[X] :=
  {p ∈ primitiveExceptions n H | ∀ ℓ ∈ s, (ℓ : ℤ) ∣ NumberField.discr (L p)}

/-- The product of the elements of `s`. -/
abbrev modulus (s : Finset ℕ) : ℕ := DisjointUnitSums.label s

/-- For a set `s` of primes, two integers congruent modulo every element of `s` and with the same
quotient `(x + H) / modulus s` are equal. -/
lemma div_code_inj {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) {x y : ℤ}
    (h : ∀ ℓ ∈ s, (x : ZMod ℓ) = (y : ZMod ℓ))
    (he : (x + H) / (modulus s : ℤ) = (y + H) / (modulus s : ℤ)) : x = y := by
  have hd : (modulus s : ℤ) ∣ y - x := by
    rw [modulus, DisjointUnitSums.label, Nat.cast_prod]
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hne
      change IsCoprime (i : ℤ) (j : ℤ)
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (Nat.coprime_primes (hs i hi) (hs j hj)).mpr hne
    · intro i hi
      exact Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ _).mp (h i hi))
  have heq : x + H ≡ y + H [ZMOD (modulus s : ℤ)] :=
    (Int.modEq_iff_dvd.mpr hd).add_right _
  have hxy : x + H = y + H := by
    calc
      _ = (x + H) % (modulus s : ℤ) + modulus s * ((x + H) / (modulus s : ℤ)) :=
        (Int.emod_add_mul_ediv _ _).symm
      _ = _ := by rw [show (x + H) % (modulus s : ℤ) = (y + H) % (modulus s : ℤ) from heq,
        he, Int.emod_add_mul_ediv]
  exact add_right_cancel hxy

/-- The product of a set of primes is positive. -/
lemma modulus_pos {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) : 0 < modulus s :=
  Finset.prod_pos fun ℓ h ↦ (hs ℓ h).pos

private lemma ramSet_card (n H : ℕ) {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime)
    (hs' : ∀ ℓ ∈ s, 2 < ℓ) :
    (ramSet n H s).ncard ≤
      (2 * H / modulus s + 1) ^ n * ((n - 2) ^ s.card * (modulus s) ^ (n - 2)) := by
  classical
  let A := ramSet n H s
  let m := modulus s
  have hm : 0 < (m : ℤ) := by exact_mod_cast modulus_pos hs
  let inst (ℓ : s) : Fact ℓ.val.Prime := ⟨hs ℓ.val ℓ.property⟩
  let T (ℓ : s) := singular n (ZMod ℓ.val)
  have hf (ℓ : s) : Finite ↥(T ℓ) := singular_finite _ _
  let code₁ : A → Fin n → Fin (2 * H / m + 1) := fun p i ↦
    ⟨((p.val.coeff i + H) / (m : ℤ)).toNat, by
      have hc := (abs_le.mp (p.property.1.1.1.2.2 i.val i.isLt)).2
      have hu : (p.val.coeff i + H) / (m : ℤ) ≤ ((2 * H / m : ℕ) : ℤ) := by
        rw [Int.natCast_ediv, Nat.cast_mul, Nat.cast_ofNat]
        exact Int.ediv_le_ediv hm (by omega)
      exact Nat.lt_succ_of_le (Int.toNat_le.mpr hu)⟩
  let code₂ : A → (∀ ℓ : s, ↥(T ℓ)) := fun p ℓ ↦
    ⟨reduce p.val ℓ.val, singular_of_ramified (hs' ℓ.val ℓ.property)
      p.property.1.1 p.property.1.2.2 (p.property.2 _ ℓ.property)⟩
  let code (p : A) := (code₁ p, code₂ p)
  have inj : Injective code := by
    intro p q he
    have hp : p.val ∈ box n H := p.property.1.1.1
    have hq : q.val ∈ box n H := q.property.1.1.1
    have dp := natDegree_eq_of_degree_eq_some hp.2.1
    have dq := natDegree_eq_of_degree_eq_some hq.2.1
    apply Subtype.ext
    ext i
    rcases lt_trichotomy i n with hi | hi | hi
    · refine div_code_inj (H := H) hs ?_ ?_
      · intro ℓ hℓ
        have he' : reduce p.val ℓ = reduce q.val ℓ :=
          congrArg (fun z ↦ (z.2 ⟨ℓ, hℓ⟩).val) he
        simpa [reduce, coeff_map] using congrArg (fun r : (ZMod ℓ)[X] ↦ r.coeff i) he'
      · have he' : ((p.val.coeff i + H) / (m : ℤ)).toNat =
            ((q.val.coeff i + H) / (m : ℤ)).toNat :=
          congrArg (fun z ↦ (z.1 ⟨i, hi⟩).val) he
        have h₁ := (abs_le.mp (hp.2.2 i hi)).1
        have h₂ := (abs_le.mp (hq.2.2 i hi)).1
        have u := Int.ediv_nonneg (show 0 ≤ p.val.coeff i + H by omega) hm.le
        have v := Int.ediv_nonneg (show 0 ≤ q.val.coeff i + H by omega) hm.le
        change (p.val.coeff i + H) / (m : ℤ) = (q.val.coeff i + H) / (m : ℤ)
        omega
    · rw [hi, ← dp, hp.1.coeff_natDegree, dp, ← dq, hq.1.coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt (dp.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt (dq.trans_lt hi)]
  have hcard : Nat.card (∀ ℓ : s, ↥(T ℓ)) ≤ (n - 2) ^ s.card * (modulus s) ^ (n - 2) := by
    rw [Nat.card_pi]
    refine (Finset.prod_le_prod
      (fun ℓ _ ↦ show Nat.card ↥(T ℓ) ≤ (n - 2) * ℓ.val ^ (n - 2) from ?_)).trans_eq ?_
    · rw [Nat.card_coe_set_eq]
      simpa [T, Nat.card_eq_fintype_card, ZMod.card] using singular_card (ZMod ℓ.val) n
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Finset.prod_pow, modulus, DisjointUnitSums.label]
      exact congrArg (fun t : ℕ ↦ (n - 2) ^ s.card * t ^ (n - 2)) (Finset.prod_attach s id)
  have hl := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_coe_set_eq] at hl
  exact hl.trans (Nat.mul_le_mul_left _ hcard)

private lemma ramSet_bound (hn : 3 ≤ n) {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime)
    (hs' : ∀ ℓ ∈ s, 2 < ℓ) {k D : ℕ} (hk : s.card ≤ k) (hl : H ≤ D * modulus s)
    (hu : modulus s ≤ D * H) :
    (ramSet n H s).ncard ≤ (2 * D + 1) ^ n * ((n - 2) ^ k * D ^ (n - 2)) * H ^ (n - 2) := by
  have hm := modulus_pos hs
  have hq : 2 * H / modulus s ≤ 2 * D := by
    rw [Nat.div_le_iff_le_mul_add_pred hm]
    nlinarith
  refine (ramSet_card n H hs hs').trans ?_
  rw [mul_assoc _ (_ * _) (H ^ _), mul_assoc ((n - 2) ^ k), ← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ hq) _)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hk) (Nat.pow_le_pow_left hu _))

/-- The polynomials of `ramSet n H s` for a set `s` of at most `k` primes above `2` with `H ≤ D
modulus s` and `modulus s ≤ D H`. -/
def medium (n H k D : ℕ) : Set ℤ[X] :=
  {p | ∃ s : Finset ℕ, (∀ ℓ ∈ s, ℓ.Prime) ∧ (∀ ℓ ∈ s, 2 < ℓ) ∧ s.card ≤ k ∧
    H ≤ D * modulus s ∧ modulus s ≤ D * H ∧ p ∈ ramSet n H s}

/-- The prime factors of the product of a set of primes are its elements. -/
lemma modulus_factors {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) :
    (modulus s).primeFactors = s := by
  exact Nat.primeFactors_prod hs

private def intervalModuli (H k D : ℕ) := (Finset.Icc 1 (D * H)).filter fun m ↦
  (∀ ℓ ∈ m.primeFactors, 2 < ℓ) ∧ m.primeFactors.card ≤ k ∧ H ≤ D * m ∧
    modulus m.primeFactors = m

private lemma medium_bound (hn : 3 ≤ n) (H k D : ℕ) :
    (medium n H k D).ncard ≤
      (D * ((2 * D + 1) ^ n * ((n - 2) ^ k * D ^ (n - 2)))) * H ^ (n - 1) := by
  let I := intervalModuli H k D
  let A := fun m : ℕ ↦ ramSet n H m.primeFactors
  have hsub : medium n H k D ⊆ ⋃ m ∈ I, A m := by
    rintro p ⟨s, hs, hs', hcard, hl, hu, hp⟩
    have he := modulus_factors hs
    refine Set.mem_iUnion₂.mpr ⟨modulus s, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨modulus_pos hs, hu⟩, ?_⟩, ?_⟩
    · rw [he]; exact ⟨hs', hcard, hl, rfl⟩
    · unfold A; rwa [he]
  have hf : (⋃ m ∈ I, A m).Finite := by
    refine (box_finite n H).subset fun p hp ↦ ?_
    obtain ⟨_, _, hm⟩ := Set.mem_iUnion₂.mp hp
    exact hm.1.1.1
  have hi : I.card ≤ D * H := by
    refine (Finset.card_filter_le _ _).trans ?_
    simp [Nat.card_Icc]
  let c := (2 * D + 1) ^ n * ((n - 2) ^ k * D ^ (n - 2))
  refine (Set.ncard_le_ncard hsub hf).trans ((I.set_ncard_biUnion_le A).trans ?_)
  calc
    _ ≤ ∑ _m ∈ I, c * H ^ (n - 2) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      obtain ⟨hu, hs', hk, hl, he⟩ := Finset.mem_filter.mp hm
      exact ramSet_bound hn (fun _ h ↦ Nat.prime_of_mem_primeFactors h) hs' hk
        (by rwa [he]) (he.trans_le (Finset.mem_Icc.mp hu).2)
    _ ≤ D * H * (c * H ^ (n - 2)) := by rw [Finset.sum_const, smul_eq_mul]; gcongr
    _ = _ := by rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]; unfold c; ring

/-- For `n ≥ 3`, `medium n H k D` has `O(H ^ (n - 1))` elements. -/
theorem medium_isBigO (hn : 3 ≤ n) (k D : ℕ) :
    (fun H ↦ ((medium n H k D).ncard : ℝ)) =O[atTop] (fun H ↦ (H ^ (n - 1) : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨((D * ((2 * D + 1) ^ n * ((n - 2) ^ k * D ^ (n - 2))) : ℕ) : ℝ),
      Eventually.of_forall fun H ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast medium_bound hn H k D

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
