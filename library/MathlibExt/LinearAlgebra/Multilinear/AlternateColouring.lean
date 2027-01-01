/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Alternations of a multilinear map along a colouring

Over a field of characteristic zero, if a nonzero multilinear map vanishes whenever more than `d`
of its arguments are equal, then some colouring of the arguments with `d` colours gives a nonzero
signed sum over the permutations that preserve the colouring.
-/

@[expose] public section

namespace MultilinearMap

open Equiv Finset

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

section Internal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The permutations that move only slots of `J`. -/
private def fixing (J : Finset ι) : Finset (Perm ι) := univ.filter fun π => ∀ i ∉ J, π i = i

private theorem mem_fixing {J : Finset ι} {π : Perm ι} : π ∈ fixing J ↔ ∀ i ∉ J, π i = i := by
  simp [fixing]

/-- Signed sum of `T` over the permutations moving only the slots of `J`. -/
private def alt (J : Finset ι) (T : ((ι → V) →ₘₗ[K] W)) :
    ((ι → V) →ₘₗ[K] W) :=
  ∑ π ∈ fixing J, ((Perm.sign π : ℤ) : K) • T.domDomCongr π

private theorem alt_apply (J : Finset ι) (T : ((ι → V) →ₘₗ[K] W)) (x : ι → V) :
    alt J T x = ∑ π ∈ fixing J, ((Perm.sign π : ℤ) : K) • T (fun i => x (π i)) := by
  simp only [alt, sum_apply, smul_apply]
  rfl

private theorem fixing_empty : fixing (∅ : Finset ι) = {1} := by
  ext π
  simp only [mem_fixing, notMem_empty, not_false_eq_true, forall_const, mem_singleton]
  exact ⟨fun h => Perm.ext h, fun h i => by rw [h]; rfl⟩

private theorem alt_empty (T : ((ι → V) →ₘₗ[K] W)) : alt ∅ T = T := by
  ext x
  rw [alt_apply, fixing_empty, sum_singleton]
  simp

/-- Signed sum of `T` over the permutations preserving the colouring `c`. -/
private def colAlt {κ : Type} [DecidableEq κ] (c : ι → κ) (T : ((ι → V) →ₘₗ[K] W))
    (x : ι → V) : W :=
  ∑ π ∈ univ.filter (fun π : Perm ι => ∀ i, c (π i) = c i),
    ((Perm.sign π : ℤ) : K) • T (fun i => x (π i))

/-- Each term of `alt J T` sees `d + 2` equal arguments when the slot `j ∈ J` and `d + 1` slots
outside `J` carry one value. -/
private theorem alt_vanish {F J S : Finset ι} {d : ℕ} {T : ((ι → V) →ₘₗ[K] W)}
    (hT : ∀ (x : ι → V) (y : V) (S : Finset ι), S ⊆ F → d + 1 < S.card → (∀ i ∈ S, x i = y) →
      T x = 0)
    (hJ : J ⊆ F) (hS : S ⊆ F) (hSJ : Disjoint S J) (hcard : d < S.card) {j : ι} (hj : j ∈ J)
    (x : ι → V) (y : V) (hx : ∀ i ∈ insert j S, x i = y) : alt J T x = 0 := by
  rw [alt_apply]
  refine sum_eq_zero fun π hπ => ?_
  rw [mem_fixing] at hπ
  have hinv : π⁻¹ j ∈ J := by
    by_contra h
    have := hπ _ h
    rw [show π (π⁻¹ j) = j by simp] at this
    exact h (this ▸ hj)
  have hnot : π⁻¹ j ∉ S := fun h => disjoint_left.mp hSJ h hinv
  rw [hT (fun i => x (π i)) y (insert (π⁻¹ j) S) (insert_subset (hJ hinv) hS)
    (by rw [card_insert_of_notMem hnot]; omega) ?_, smul_zero]
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · simpa using hx j (mem_insert_self j S)
  · have hiJ : i ∉ J := fun h => disjoint_left.mp hSJ hi h
    rw [hπ i hiJ]
    exact hx i (mem_insert_of_mem hi)

omit [Fintype ι] in
/-- The linear part of a multilinear map vanishing on equal arguments in the slots `S`. -/
private theorem polarize [CharZero K] (U : ((ι → V) →ₘₗ[K] W)) (S : Finset ι)
    (x : ι → V) (h : ∀ v : V, U (S.piecewise (fun _ => v) x) = 0) (y z : V) :
    ∑ l ∈ S, U (S.piecewise (Function.update (fun _ => y) l z) x) = 0 := by
  set m' : ι → V := S.piecewise (fun _ => y) x with hm'
  set w : Finset ι → W := fun A => U (A.piecewise (fun _ => z) m') with hw
  have hexp (s : K) : ∑ A ∈ S.powerset, s ^ A.card • w A = 0 := by
    have e1 : S.piecewise ((fun _ => s • z) + m') m' = S.piecewise (fun _ => y + s • z) x := by
      ext i
      by_cases hi : i ∈ S <;> simp [hm', hi, add_comm]
    have he := U.map_piecewise_add (fun _ => s • z) m' S
    rw [e1, h] at he
    rw [he]
    refine sum_congr rfl fun A _ => ?_
    have e2 : A.piecewise (fun _ => s • z) m' =
        A.piecewise (fun i => (fun _ => s) i • (A.piecewise (fun _ => z) m') i)
          (A.piecewise (fun _ => z) m') := by
      ext i
      by_cases hi : i ∈ A <;> simp [hi]
    rw [e2, U.map_piecewise_smul]
    simp [hw, prod_const]
  have hcoef : ∀ φ : Module.Dual K W,
      ∑ A ∈ S.powerset, (if 1 = A.card then φ (w A) else 0) = 0 := by
    intro φ
    let p : Polynomial K := ∑ A ∈ S.powerset, Polynomial.C (φ (w A)) * Polynomial.X ^ A.card
    have hp : p = 0 := by
      apply Polynomial.funext
      intro s
      have := congrArg φ (hexp s)
      simp only [_root_.map_sum, map_smul, smul_eq_mul, _root_.map_zero] at this
      rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, _root_.map_sum, ← this]
      refine sum_congr rfl fun A _ => ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm]
    have := congrArg (Polynomial.lcoeff K 1) hp
    rw [_root_.map_sum, _root_.map_zero] at this
    simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] using this
  have hsingle : ∀ φ : Module.Dual K W, ∑ l ∈ S, φ (w {l}) = 0 := by
    intro φ
    rw [← hcoef φ, ← sum_filter]
    have hf : S.powerset.filter (fun A => 1 = A.card) = S.powersetCard 1 := by
      rw [powersetCard_eq_filter]
      exact filter_congr fun A _ => eq_comm
    rw [hf, powersetCard_one, sum_map]
    rfl
  have hval : ∀ l ∈ S, w {l} = U (S.piecewise (Function.update (fun _ => y) l z) x) := by
    intro l hl
    simp only [hw]
    congr 1
    ext i
    by_cases hil : i = l
    · subst hil; simp [hl]
    · by_cases hi : i ∈ S <;> simp [hm', hil, hi]
  rw [← sum_congr rfl hval]
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  rw [_root_.map_sum]
  exact hsingle φ

/-- Splitting the permutations of `insert k J` by the image of `k`. -/
private theorem alt_insert (J : Finset ι) {k : ι} (hk : k ∉ J)
    (T : ((ι → V) →ₘₗ[K] W)) (x : ι → V) :
    alt (insert k J) T x = alt J T x - ∑ j ∈ J, alt J T (fun i => x (swap j k i)) := by
  have hbij : alt (insert k J) T x = ∑ p ∈ (insert k J) ×ˢ fixing J,
      ((Perm.sign (swap p.1 k * p.2) : ℤ) : K) • T (fun i => x ((swap p.1 k * p.2) i)) := by
    rw [alt_apply]
    symm
    refine sum_nbij' (fun p => swap p.1 k * p.2) (fun π => (π k, swap (π k) k * π))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, σ⟩ hp
      simp only [mem_product, mem_fixing] at hp ⊢
      intro a ha
      have hak : a ≠ k := fun h => ha (h ▸ mem_insert_self k J)
      have haJ : a ∉ J := fun h => ha (mem_insert_of_mem h)
      have hai : a ≠ i := fun h => ha (h ▸ hp.1)
      rw [Perm.mul_apply, hp.2 a haJ, swap_apply_of_ne_of_ne hai hak]
    · intro π hπ
      simp only [mem_product, mem_fixing] at hπ ⊢
      have hk' : π k ∈ insert k J := by
        by_contra h
        have h2 : π k = k := π.injective (hπ _ h)
        rw [h2] at h
        exact h (mem_insert_self k J)
      refine ⟨hk', fun a ha => ?_⟩
      by_cases hak : a = k
      · subst hak; rw [Perm.mul_apply, swap_apply_left]
      · have haJ : a ∉ insert k J := by simp [hak, ha]
        rw [Perm.mul_apply, hπ a haJ]
        refine swap_apply_of_ne_of_ne (fun h => hak (π.injective ?_)) hak
        rw [hπ a haJ, h]
    · rintro ⟨i, σ⟩ hp
      simp only [mem_product, mem_fixing] at hp
      have hσk : σ k = k := hp.2 k hk
      simp only [Perm.mul_apply, hσk, swap_apply_right, swap_mul_self_mul]
    · intro π _
      simp only [swap_mul_self_mul]
    · intro p _
      rfl
  rw [hbij, sum_product, sum_insert hk, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · rw [alt_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [swap_self, ← Perm.one_def, one_mul]
  · refine sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [alt_apply, ← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [Perm.sign_mul, Perm.sign_swap hjk]
    simp only [Units.val_neg, neg_mul, one_mul, Int.cast_neg, neg_smul, Perm.mul_apply]

private theorem key [CharZero K] {F J : Finset ι} {d : ℕ} {T : ((ι → V) →ₘₗ[K] W)}
    (hT : ∀ (x : ι → V) (y : V) (S : Finset ι), S ⊆ F → d + 1 < S.card → (∀ i ∈ S, x i = y) →
      T x = 0)
    (hJ : J ⊆ F) (hmax : ∀ k ∈ F \ J, alt (insert k J) T = 0) :
    ∀ (x : ι → V) (y : V) (S : Finset ι), S ⊆ F \ J → d < S.card → (∀ i ∈ S, x i = y) →
      alt J T x = 0 := by
  intro x y S hS hcard hx
  have hSF : S ⊆ F := fun i hi => (mem_sdiff.mp (hS hi)).1
  have hSJ : Disjoint S J := disjoint_left.mpr fun i hi hiJ => (mem_sdiff.mp (hS hi)).2 hiJ
  have h1 : ∀ j ∈ J, alt J T x + ∑ k ∈ S, alt J T (fun i => x (swap j k i)) = 0 := by
    intro j hj
    have hjS : j ∉ S := fun h => disjoint_left.mp hSJ h hj
    have hpol := polarize (alt J T) (insert j S) x (fun v => alt_vanish hT hJ hSF hSJ hcard hj _ v
      (fun i hi => by simp [hi])) y (x j)
    rw [sum_insert hjS] at hpol
    convert hpol using 2
    · congr 1
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hi : i ∈ S
        · simp [hij, hi, hx i hi]
        · simp [hij, hi]
    · refine sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hjS (h ▸ hk)
      congr 1
      ext i
      by_cases hik : i = k
      · subst hik; simp [hk, swap_apply_right]
      · by_cases hij : i = j
        · subst hij; simp [hik, swap_apply_left, hx k hk]
        · rw [swap_apply_of_ne_of_ne hij hik]
          by_cases hi : i ∈ S
          · simp [hij, hik, hi, hx i hi]
          · simp [hij, hi]
  have h2 : ∀ k ∈ S, alt J T x = ∑ j ∈ J, alt J T (fun i => x (swap j k i)) := by
    intro k hk
    have hkJ : k ∉ J := fun h => disjoint_left.mp hSJ hk h
    have he := alt_insert J hkJ T x
    rw [hmax k (hS hk), zero_apply] at he
    exact sub_eq_zero.mp he.symm
  have h3 : (J.card + S.card) • alt J T x = 0 := by
    have hsum : ∑ j ∈ J, (alt J T x + ∑ k ∈ S, alt J T (fun i => x (swap j k i))) = 0 :=
      sum_eq_zero h1
    rw [sum_add_distrib, sum_const, sum_comm, ← sum_congr rfl h2, sum_const] at hsum
    rw [add_nsmul]
    exact hsum
  have hne : ((J.card + S.card : ℕ) : K) ≠ 0 := by
    exact_mod_cast (show J.card + S.card ≠ 0 by omega)
  rw [← Nat.cast_smul_eq_nsmul K] at h3
  exact (smul_eq_zero.mp h3).resolve_left hne

/-- Adding the slots of `J` as a new colour to a colouring that freezes them. -/
private theorem colAlt_alt (J : Finset ι) (d : ℕ) (c : ι → ℕ ⊕ ι)
    (h1 : ∀ i ∈ J, c i = Sum.inr i) (h2 : ∀ j k, c j = Sum.inr k → j = k)
    (h3 : ∀ j, c j ≠ Sum.inl d) (T : ((ι → V) →ₘₗ[K] W)) (x : ι → V) :
    colAlt (fun i => if i ∈ J then Sum.inl d else c i) T x = colAlt c (alt J T) x := by
  have hfixJ : ∀ σ : Perm ι, (∀ i, c (σ i) = c i) → ∀ a ∈ J, σ a = a := by
    intro σ hσ a ha
    exact h2 _ _ ((hσ a).trans (h1 a ha))
  have hmapJ : ∀ τ ∈ fixing J, ∀ a ∈ J, τ a ∈ J := by
    intro τ hτ a ha
    by_contra h
    have h2 : τ a = a := τ.injective ((mem_fixing.mp hτ) _ h)
    rw [h2] at h
    exact h ha
  rw [colAlt, colAlt]
  simp_rw [alt_apply, smul_sum, smul_smul]
  rw [← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨σ, τ⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
    intro a
    by_cases ha : a ∈ J
    · have hτa := hmapJ τ hp.2 a ha
      simp [Perm.mul_apply, hfixJ σ hp.1 _ hτa, hτa, ha]
    · have hτa : τ a = a := (mem_fixing.mp hp.2) a ha
      have hσa : σ a ∉ J := by
        intro h
        have := hfixJ σ hp.1 _ h
        exact ha (σ.injective this ▸ h)
      simp [Perm.mul_apply, hτa, hσa, ha, hp.1 a]
  · rintro ⟨σ, τ⟩ hp ⟨σ', τ'⟩ hp' he
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp hp'
    have hτ : τ = τ' := by
      ext a
      by_cases ha : a ∈ J
      · have e := congrArg (fun π : Perm ι => π a) he
        simp only [Perm.mul_apply] at e
        rwa [hfixJ σ hp.1 _ (hmapJ τ hp.2 a ha), hfixJ σ' hp'.1 _ (hmapJ τ' hp'.2 a ha)] at e
      · rw [(mem_fixing.mp hp.2) a ha, (mem_fixing.mp hp'.2) a ha]
    subst hτ
    simp only [Prod.mk.injEq, and_true]
    exact mul_right_cancel he
  · intro π hπ
    simp only [mem_filter, mem_univ, true_and] at hπ
    have hiff : ∀ a, π a ∈ J ↔ a ∈ J := by
      intro a
      have e := hπ a
      constructor
      · intro h
        by_contra ha
        simp only [h, ha, ↓reduceIte] at e
        exact h3 _ e.symm
      · intro ha
        by_contra h
        simp only [h, ha, ↓reduceIte] at e
        exact h3 _ e
    let τ : Perm ι := Perm.ofSubtype (π.subtypePerm hiff)
    have hτin : ∀ a ∉ J, τ a = a := fun a ha => Perm.ofSubtype_apply_of_not_mem _ ha
    have hτJ : ∀ a ∈ J, τ a = π a := fun a ha => by
      simp [τ, Perm.ofSubtype_apply_of_mem _ ha]
    refine ⟨(π * τ⁻¹, τ), ?_, by simp⟩
    simp only [mem_product, mem_filter, mem_univ, true_and]
    refine ⟨fun a => ?_, mem_fixing.mpr hτin⟩
    by_cases ha : a ∈ J
    · have hb : τ⁻¹ a ∈ J := by
        by_contra h
        have := hτin _ h
        rw [show τ (τ⁻¹ a) = a by simp] at this
        exact h (this ▸ ha)
      have : π (τ⁻¹ a) = a := by rw [← hτJ _ hb]; simp
      rw [Perm.mul_apply, this]
    · have hb : τ⁻¹ a = a := by
        conv_lhs => rw [← hτin a ha]
        simp
      have hπa : π a ∉ J := fun h => ha ((hiff a).mp h)
      have e := hπ a
      simp only [hπa, ha, ↓reduceIte] at e
      rw [Perm.mul_apply, hb, e]
  · rintro ⟨σ, τ⟩ _
    simp only [Perm.sign_mul, Units.val_mul, Int.cast_mul, Perm.mul_apply]

private theorem main [CharZero K] (d : ℕ) : ∀ (F : Finset ι) (T : ((ι → V) →ₘₗ[K] W)),
    (∀ (x : ι → V) (y : V) (S : Finset ι), S ⊆ F → d < S.card → (∀ i ∈ S, x i = y) → T x = 0) →
    T ≠ 0 → ∃ c : ι → ℕ ⊕ ι, (∀ i ∉ F, c i = Sum.inr i) ∧ (∀ i ∈ F, ∃ n < d, c i = Sum.inl n) ∧
      ∃ x, colAlt c T x ≠ 0 := by
  classical
  induction d with
  | zero =>
    intro F T hT hne
    have hF : F = ∅ := by
      by_contra hF
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hF
      exact hne (MultilinearMap.ext fun x =>
        hT x (x i) {i} (singleton_subset_iff.mpr hi) (by simp) (by simp))
    subst hF
    obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
      by_contra! h
      exact hne (MultilinearMap.ext h)
    refine ⟨Sum.inr, fun _ _ => rfl, fun i hi => (notMem_empty i hi).elim, x, ?_⟩
    have hfilt :
        (univ.filter fun π : Perm ι => ∀ i, (Sum.inr (π i) : ℕ ⊕ ι) = Sum.inr i) = {1} := by
      ext π
      simp only [mem_filter, mem_univ, true_and, Sum.inr.injEq, mem_singleton]
      exact ⟨fun h => Perm.ext h, fun h i => by rw [h]; rfl⟩
    rw [colAlt, hfilt, sum_singleton]
    simpa using hx
  | succ d ih =>
    intro F T hT hne
    obtain ⟨J, hJmem, hJmax⟩ := exists_max_image (F.powerset.filter fun J => alt J T ≠ 0) card
      ⟨∅, by simp [alt_empty, hne]⟩
    rw [mem_filter, mem_powerset] at hJmem
    obtain ⟨hJF, hJne⟩ := hJmem
    have hmax : ∀ k ∈ F \ J, alt (insert k J) T = 0 := by
      intro k hk
      rw [mem_sdiff] at hk
      by_contra h
      have := hJmax (insert k J) (by
        rw [mem_filter, mem_powerset]
        exact ⟨insert_subset hk.1 hJF, h⟩)
      rw [card_insert_of_notMem hk.2] at this
      omega
    obtain ⟨c, hc1, hc2, x, hx⟩ := ih (F \ J) (alt J T) (key hT hJF hmax) hJne
    refine ⟨fun i => if i ∈ J then Sum.inl d else c i, ?_, ?_, x, ?_⟩
    · intro i hi
      have hiJ : i ∉ J := fun h => hi (hJF h)
      simp only [hiJ, ↓reduceIte]
      exact hc1 i (fun h => hi (mem_sdiff.mp h).1)
    · intro i hi
      by_cases hiJ : i ∈ J
      · exact ⟨d, by omega, by simp [hiJ]⟩
      · obtain ⟨n, hn, hcn⟩ := hc2 i (mem_sdiff.mpr ⟨hi, hiJ⟩)
        exact ⟨n, by omega, by simp [hiJ, hcn]⟩
    · rw [colAlt_alt J d c (fun i hi => hc1 i (fun h => (mem_sdiff.mp h).2 hi)) ?_ ?_ T x]
      · exact hx
      · intro j k hjk
        by_cases hj : j ∈ F \ J
        · obtain ⟨n, _, hn⟩ := hc2 j hj
          rw [hn] at hjk
          exact (Sum.inl_ne_inr hjk).elim
        · rw [hc1 j hj] at hjk
          exact Sum.inr_injective hjk
      · intro j hj
        by_cases hjF : j ∈ F \ J
        · obtain ⟨n, hn, hcn⟩ := hc2 j hjF
          rw [hcn] at hj
          exact absurd (Sum.inl_injective hj) (by omega)
        · rw [hc1 j hjF] at hj
          exact Sum.inr_ne_inl hj

end Internal

/-- A nonzero `T` vanishing when `d + 1` arguments agree has a nonzero `d`-colour alternation. -/
theorem exists_colouring_alternation_ne_zero [CharZero K] (t d : ℕ)
    (T : MultilinearMap (RingHom.id K) (fun _ : Fin t => V) W)
    (hT : ∀ x : Fin t → V, ∀ y : V, ∀ J : Finset (Fin t), d < J.card → (∀ i ∈ J, x i = y) →
      T x = 0)
    (hne : T ≠ 0) :
    ∃ (c : Fin t → Fin d) (x : Fin t → V),
      (∑ σ : Equiv.Perm (Fin t),
        if ∀ i, c (σ i) = c i then Equiv.Perm.sign σ • T (x ∘ σ) else 0) ≠ 0 := by
  obtain ⟨c, -, hc2, x, hx⟩ := main d univ T (fun x y S _ hS hc => hT x y S hS hc) hne
  choose n hn hcn using fun i => hc2 i (mem_univ i)
  refine ⟨fun i => ⟨n i, hn i⟩, x, ?_⟩
  have hiff (σ : Perm (Fin t)) :
      (∀ i, (⟨n (σ i), hn (σ i)⟩ : Fin d) = ⟨n i, hn i⟩) ↔ ∀ i, c (σ i) = c i := by
    simp only [Fin.mk.injEq, hcn, Sum.inl.injEq]
  convert hx using 1
  rw [colAlt, sum_filter]
  refine sum_congr rfl fun σ _ => ?_
  by_cases hσ : ∀ i, c (σ i) = c i
  · rw [ite_eq_left ((hiff σ).mpr hσ), ite_eq_left hσ, Units.smul_def,
      ← Int.cast_smul_eq_zsmul K]
    rfl
  · rw [ite_eq_right (fun h => hσ ((hiff σ).mp h)), ite_eq_right hσ]

end MultilinearMap
