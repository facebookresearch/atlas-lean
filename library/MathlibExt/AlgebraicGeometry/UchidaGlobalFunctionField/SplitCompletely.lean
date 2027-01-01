/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.EffectiveDivisors
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalType
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Henselian
public import Mathlib.FieldTheory.Galois.Infinite
import MathlibExt.RingTheory.Valuation.CommonExtension

/-!
# No nontrivial extension splits at every place

Let `M/K` be a finite Galois extension of function fields of curves over a finite field `F`, both
finitely generated over `F`. If every place of `M` has trivial decomposition group, then `M = K`.
Consequently a homomorphism with open kernel from the absolute Galois group of a global function
field to a group is trivial as soon as it is trivial on the decomposition group of every nontrivial
valuation subring of the separable closure.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open AlgebraicCurve

open scoped Pointwise

open Polynomial in
-- A finite extension of the rational function field `F(X)` is essentially of finite type over `F`.
theorem essFiniteType_of_functionField (F M : Type*) [Field F] [Field M] [Algebra F M]
    [Algebra (RatFunc F) M] [IsScalarTower F (RatFunc F) M] [FunctionField F M] :
    Algebra.EssFiniteType F M := by
  have : Algebra.EssFiniteType F[X] (RatFunc F) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc F) (nonZeroDivisors F[X])
  have : Algebra.EssFiniteType F (RatFunc F) := Algebra.EssFiniteType.comp F F[X] (RatFunc F)
  have : Module.Finite (RatFunc F) M := inferInstanceAs (FiniteDimensional (RatFunc F) M)
  exact Algebra.EssFiniteType.comp F (RatFunc F) M

variable (F : Type*) [Field F] [Finite F] {K M : Type*}
    [Field K] [Field M] [Algebra F K] [Algebra F M] [Algebra K M] [IsScalarTower F K M]
    [IsCurveOver F K] [IsCurveOver F M] [FiniteDimensional K M] [IsGalois K M]
    [Algebra.EssFiniteType F K] [Algebra.EssFiniteType F M]

omit [Finite F] [IsCurveOver F M] [Algebra.EssFiniteType F K] [Algebra.EssFiniteType F M] in
-- If `M/K` is a finite Galois extension with `M ≠ K` and every place of `M` has trivial
-- decomposition group, every place of `K` has two distinct places of `M` above it, both of the
-- degree of that place.
private theorem exists_two_sections
    (h : ∀ (w : Place F M) (σ : M ≃ₐ[K] M), σ • w.toValuationSubring = w.toValuationSubring →
      σ = 1)
    (hn : 1 < Module.finrank K M) :
    ∃ s₁ s₂ : Place F K → Place F M, (∀ v, (s₁ v).restrict K = v) ∧
      (∀ v, (s₂ v).restrict K = v) ∧ (∀ v, s₁ v ≠ s₂ v) ∧ (∀ v, (s₁ v).deg = v.deg) ∧
      ∀ v, (s₂ v).deg = v.deg := by
  classical
  have : Algebra.IsSeparable K M := IsGalois.to_isSeparable
  have hef : ∀ w : Place F M, w.ramificationIndex K * w.inertiaDeg K = 1 := by
    intro w
    rw [← card_stabilizer_eq_ramificationIndex_mul_inertiaDeg (F₀ := F) (K := K) w,
      Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext ((h w a a.2).trans (h w b b.2).symm)⟩, ⟨1⟩⟩
  have hcard : ∀ v : Place F K, (v.fiberOver M).card = Module.finrank K M := by
    intro v
    have hsum := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := F) (F := K)
      (F' := M) v
    have hterm : ∀ w ∈ v.fiberOver M,
        ((w.ramificationIndex K : ℤ) * (w.inertiaDeg K : ℤ)) = 1 := fun w _ => by
      exact_mod_cast hef w
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  have h2 : ∀ v : Place F K, ∃ w₁ w₂ : Place F M, w₁ ∈ v.fiberOver M ∧ w₂ ∈ v.fiberOver M ∧
      w₁ ≠ w₂ := by
    intro v
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp (by rw [hcard v]; exact hn)
    exact ⟨w₁, w₂, hw₁, hw₂, hne⟩
  choose s₁ s₂ hs₁ hs₂ hne using h2
  have hdeg : ∀ w : Place F M, w.deg = (w.restrict K).deg := fun w => by
    have h1 := w.deg_restrict_mul_inertiaDeg (F := K)
    have hf : w.inertiaDeg K = 1 := Nat.eq_one_of_mul_eq_one_left (hef w)
    rw [hf, mul_one] at h1
    exact h1.symm
  refine ⟨s₁, s₂, fun v => Place.restrict_eq_of_mem_fiberOver v (hs₁ v),
    fun v => Place.restrict_eq_of_mem_fiberOver v (hs₂ v), hne, fun v => ?_, fun v => ?_⟩
  · rw [hdeg, Place.restrict_eq_of_mem_fiberOver v (hs₁ v)]
  · rw [hdeg, Place.restrict_eq_of_mem_fiberOver v (hs₂ v)]

-- The number of effective divisors of degree `d`.
private noncomputable def effCount (F X : Type*) [Field F] [Field X] [Algebra F X] (d : ℤ) : ℕ :=
  Nat.card {D : Divisor F X // 0 ≤ D ∧ Divisor.degree D = d}

-- On a curve over a finite field, there are finitely many effective divisors of each degree.
private theorem finite_effective (F X : Type*) [Field F] [Finite F] [Field X] [Algebra F X]
    [Algebra.EssFiniteType F X] [IsCurveOver F X] (d : ℤ) :
    Finite {D : Divisor F X // 0 ≤ D ∧ Divisor.degree D = d} :=
  Set.Finite.to_subtype (s := {D : Divisor F X | 0 ≤ D ∧ Divisor.degree D = d})
    ((Divisor.finite_setOf_effective_degree_le F X d).subset
      fun D (hD : 0 ≤ D ∧ Divisor.degree D = d) => ⟨hD.1, hD.2.le⟩)

-- On a curve over a finite field `F`, some `e > 0` and some `B` have
-- `#F ^ (j * e) ≤ B * effCount F X (j * e)` for every `j`.
private theorem exists_pow_le_mul_effCount (F X : Type*) [Field F] [Finite F] [Field X]
    [Algebra F X] [Algebra.EssFiniteType F X] [IsCurveOver F X] :
    ∃ e B : ℕ, 0 < e ∧ ∀ j : ℕ, Nat.card F ^ (j * e) ≤ B * effCount F X (j * e : ℕ) := by
  have := infinite_place F X
  obtain ⟨P⟩ : Nonempty (Place F X) := inferInstance
  obtain ⟨B, hB⟩ := Divisor.exists_pow_le_mul_natCard_effective F X
  refine ⟨P.deg, B, IsCurveOver.one_le_deg P, fun j => hB _ (Finsupp.single P (j : ℤ))
    (Finsupp.single_nonneg.mpr (Int.natCast_nonneg j)) ?_⟩
  rw [Divisor.degree_single]
  push_cast
  rfl

omit [FiniteDimensional K M] in
-- On curves over a finite field, if `s₁` and `s₂` send every place `v` of `K` to distinct places of
-- `M` above `v` of the same degree as `v`, then the sum over `j ≤ k` of
-- `effCount F K (j * e) * effCount F K ((k - j) * e)` is at most `effCount F M (k * e)`, for every
-- `e > 0`.
private theorem sum_effCount_mul_le (s₁ s₂ : Place F K → Place F M)
    (h₁ : ∀ v, (s₁ v).restrict K = v) (h₂ : ∀ v, (s₂ v).restrict K = v)
    (h₁₂ : ∀ v, s₁ v ≠ s₂ v) (hd₁ : ∀ v, (s₁ v).deg = v.deg) (hd₂ : ∀ v, (s₂ v).deg = v.deg)
    (k : ℕ) {e : ℕ} (he : 0 < e) :
    ∑ j ∈ Finset.range (k + 1), effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ) ≤
      effCount F M (k * e : ℕ) := by
  classical
  have hinj₁ : Function.Injective s₁ := fun v v' h => by rw [← h₁ v, ← h₁ v', h]
  have hinj₂ : Function.Injective s₂ := fun v v' h => by rw [← h₂ v, ← h₂ v', h]
  have hr₁ : ∀ v, s₁ v ∉ Set.range s₂ := by
    rintro v ⟨v', hv'⟩
    have : v' = v := by rw [← h₂ v', hv', h₁ v]
    exact h₁₂ v (by rw [← hv', this])
  have hr₂ : ∀ v, s₂ v ∉ Set.range s₁ := by
    rintro v ⟨v', hv'⟩
    have : v' = v := by rw [← h₁ v', hv', h₂ v]
    exact h₁₂ v (by rw [← hv', this])
  -- transport of divisors along a section
  have hnonneg : ∀ (s : Place F K → Place F M), Function.Injective s → ∀ D : Divisor F K,
      0 ≤ D → 0 ≤ Finsupp.mapDomain s D := by
    intro s hs D hD w
    by_cases hw : w ∈ Set.range s
    · obtain ⟨v, rfl⟩ := hw
      rw [Finsupp.mapDomain_apply_of_injective hs]
      exact hD v
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
      exact le_rfl
  have hdeg : ∀ (s : Place F K → Place F M), (∀ v, (s v).deg = v.deg) → ∀ D : Divisor F K,
      Divisor.degree (Finsupp.mapDomain s D) = Divisor.degree D := by
    intro s hs D
    have h : (Divisor.degree (K := F) (F := M)).comp (Finsupp.mapDomain.addMonoidHom s) =
        Divisor.degree (K := F) (F := K) := by
      refine Finsupp.addHom_ext fun v n => ?_
      simp [Finsupp.mapDomain_single, hs v]
    exact DFunLike.congr_fun h D
  have hfin : ∀ d : ℤ, Finite {D : Divisor F K // 0 ≤ D ∧ Divisor.degree D = d} :=
    fun d => finite_effective F K d
  have := finite_effective F M (k * e : ℕ)
  let T := Σ j : Finset.range (k + 1),
    {D : Divisor F K // 0 ≤ D ∧ Divisor.degree D = ((j : ℕ) * e : ℕ)} ×
      {D : Divisor F K // 0 ≤ D ∧ Divisor.degree D = ((k - j) * e : ℕ)}
  let Φ : T → {D : Divisor F M // 0 ≤ D ∧ Divisor.degree D = (k * e : ℕ)} := fun t =>
    ⟨Finsupp.mapDomain s₁ t.2.1.1 + Finsupp.mapDomain s₂ t.2.2.1,
      add_nonneg (hnonneg s₁ hinj₁ _ t.2.1.2.1) (hnonneg s₂ hinj₂ _ t.2.2.2.1), by
      have hj : (t.1 : ℕ) ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp t.1.2)
      rw [map_add, hdeg s₁ hd₁, hdeg s₂ hd₂, t.2.1.2.2, t.2.2.2.2, ← Nat.cast_add, ← add_mul,
        Nat.add_sub_cancel' hj]⟩
  have hΦ₁ : ∀ (t : T) v, (Φ t).1 (s₁ v) = t.2.1.1 v := by
    intro t v
    change (Finsupp.mapDomain s₁ t.2.1.1 + Finsupp.mapDomain s₂ t.2.2.1) (s₁ v) = _
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinj₁,
      Finsupp.mapDomain_of_notMem_range _ _ (hr₁ v), add_zero]
  have hΦ₂ : ∀ (t : T) v, (Φ t).1 (s₂ v) = t.2.2.1 v := by
    intro t v
    change (Finsupp.mapDomain s₁ t.2.1.1 + Finsupp.mapDomain s₂ t.2.2.1) (s₂ v) = _
    rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinj₂,
      Finsupp.mapDomain_of_notMem_range _ _ (hr₂ v), zero_add]
  have hΦ : Function.Injective Φ := by
    intro t t' h
    have e₁ : t.2.1.1 = t'.2.1.1 := Finsupp.ext fun v => by rw [← hΦ₁, ← hΦ₁, h]
    have e₂ : t.2.2.1 = t'.2.2.1 := Finsupp.ext fun v => by rw [← hΦ₂, ← hΦ₂, h]
    obtain ⟨j, ⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩⟩ := t
    obtain ⟨j', ⟨D₁', hD₁'⟩, ⟨D₂', hD₂'⟩⟩ := t'
    dsimp only at e₁ e₂
    subst e₁ e₂
    have hj : j = j' := by
      have h1 := hD₁.2.symm.trans hD₁'.2
      have h2 : (j : ℕ) * e = j' * e := by exact_mod_cast h1
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_right he h2)
    subst hj
    rfl
  calc ∑ j ∈ Finset.range (k + 1), effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ)
      = ∑ j : Finset.range (k + 1),
          effCount F K ((j : ℕ) * e : ℕ) * effCount F K ((k - j) * e : ℕ) :=
        (Finset.sum_coe_sort (Finset.range (k + 1)) fun j =>
          effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ)).symm
    _ = Nat.card T := by
        rw [Nat.card_sigma]
        exact Finset.sum_congr rfl fun j _ => (Nat.card_prod _ _).symm
    _ ≤ effCount F M (k * e : ℕ) := Nat.card_le_card_of_injective Φ hΦ

-- Splitting completely. A finite Galois extension `M/K` of finitely generated function fields of
-- curves over a finite field in which every place of `M` has trivial decomposition group has degree
-- one.
private theorem finrank_eq_one_of_splitsCompletely
    (h : ∀ (w : Place F M) (σ : M ≃ₐ[K] M), σ • w.toValuationSubring = w.toValuationSubring →
      σ = 1) :
    Module.finrank K M = 1 := by
  by_contra hne
  have hpos : 0 < Module.finrank K M := Module.finrank_pos
  have hn : 1 < Module.finrank K M := by omega
  obtain ⟨e, B, he, hB⟩ := exists_pow_le_mul_effCount F K
  obtain ⟨C, hC⟩ := Divisor.exists_natCard_effective_le F M
  obtain ⟨s₁, s₂, h₁, h₂, h₁₂, hd₁, hd₂⟩ := exists_two_sections F h hn
  set q := Nat.card F with hq
  have hq0 : 0 < q := Nat.card_pos
  have key : ∀ k : ℕ, (k + 1) * q ^ (k * e) ≤ B ^ 2 * C * q ^ (k * e) := by
    intro k
    have hsum := sum_effCount_mul_le F s₁ s₂ h₁ h₂ h₁₂ hd₁ hd₂ k he
    have hterm : ∀ j ∈ Finset.range (k + 1), q ^ (k * e) ≤
        B ^ 2 * (effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have e1 := hB j
      have e2 := hB (k - j)
      calc q ^ (k * e) = q ^ (j * e) * q ^ ((k - j) * e) := by
            rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hjk]
        _ ≤ (B * effCount F K (j * e : ℕ)) * (B * effCount F K ((k - j) * e : ℕ)) :=
            Nat.mul_le_mul e1 e2
        _ = B ^ 2 * (effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ)) := by ring
    calc (k + 1) * q ^ (k * e) = ∑ _j ∈ Finset.range (k + 1), q ^ (k * e) := by simp
      _ ≤ ∑ j ∈ Finset.range (k + 1),
          B ^ 2 * (effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ)) :=
            Finset.sum_le_sum hterm
      _ = B ^ 2 * ∑ j ∈ Finset.range (k + 1),
          effCount F K (j * e : ℕ) * effCount F K ((k - j) * e : ℕ) := by
            rw [Finset.mul_sum]
      _ ≤ B ^ 2 * effCount F M (k * e : ℕ) := Nat.mul_le_mul_left _ hsum
      _ ≤ B ^ 2 * (C * q ^ (k * e)) := Nat.mul_le_mul_left _ (hC (k * e))
      _ = B ^ 2 * C * q ^ (k * e) := by ring
  have := key (B ^ 2 * C)
  have hpow : 0 < q ^ (B ^ 2 * C * e) := pow_pos hq0 _
  have := Nat.le_of_mul_le_mul_right this hpow
  omega

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

-- A homomorphism with open kernel from the absolute Galois group of a global function field that is
-- trivial on the decomposition group of every nontrivial valuation subring is trivial.
theorem eq_one_of_forall_decompositionSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] {Q : Type*} [Group Q]
    (ρ : Gal(K'/K) →* Q) (hρ : IsOpen (ρ.ker : Set Gal(K'/K)))
    (h : ∀ A : ValuationSubring K', A ≠ ⊤ → ∀ g ∈ A.decompositionSubgroup K, ρ g = 1) :
    ρ = 1 := by
  classical
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hHc : IsClosed (ρ.ker : Set Gal(K'/K)) := Subgroup.isClosed_of_isOpen _ hρ
  set M := IntermediateField.fixedField ρ.ker with hMdef
  have hMfix : M.fixingSubgroup = ρ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨ρ.ker, hHc⟩
  have : FiniteDimensional K M := (InfiniteGalois.isOpen_iff_finite M).mp (hMfix ▸ hρ)
  have : IsGalois K M := (InfiniteGalois.normal_iff_isGalois M).mp (hMfix ▸ ρ.normal_ker)
  -- `M` as a function field
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  let : Algebra (RatFunc F) M := ((algebraMap K M).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K M := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F M := Module.Finite.trans K M
  let : Algebra F M := ((algebraMap (RatFunc F) M).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) M := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K M (algebraMap (RatFunc F) K (algebraMap F (RatFunc F) x)) =
      algebraMap (RatFunc F) M (algebraMap F (RatFunc F) x)
    rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := M)
  have := essFiniteType_of_functionField F K
  have := essFiniteType_of_functionField F M
  -- every place of `M` splits completely
  have hsplit : ∀ (w : Place F M) (σ : M ≃ₐ[K] M),
      σ • w.toValuationSubring = w.toValuationSubring → σ = 1 := by
    intro w σ hσ
    obtain ⟨A, hA⟩ := w.toValuationSubring.exists_comap_eq (algebraMap M K')
    have hAtop : A ≠ ⊤ := by
      rintro rfl
      apply w.ne_top'
      rw [← hA]
      ext x
      simp
    have hmem : ∀ x : M, ((σ x : M) : K') ∈ A ↔ (x : K') ∈ A := by
      intro x
      have e : ∀ y : M, (y : K') ∈ A ↔ y ∈ w.toValuationSubring := fun y => by
        rw [← hA]
        rfl
      rw [e, e]
      exact (w.toValuationSubring.subMulAction K).smul_mem_iff'
        (⟨σ, hσ⟩ : w.toValuationSubring.decompositionSubgroup K)
    obtain ⟨t, htD, ht⟩ := exists_lift_mem_decompositionSubgroup F A hAtop M σ hmem
    have htk : t ∈ ρ.ker := h A hAtop t htD
    rw [← hMfix] at htk
    ext x
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).mp htk x x.2
    rw [ht x] at this
    exact this
  have hfin := finrank_eq_one_of_splitsCompletely F hsplit
  have hbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp hfin
  have htop : ρ.ker = ⊤ := by
    rw [← hMfix, hbot, IntermediateField.fixingSubgroup_bot]
  ext g
  have : g ∈ ρ.ker := htop ▸ Subgroup.mem_top g
  simpa using this

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
