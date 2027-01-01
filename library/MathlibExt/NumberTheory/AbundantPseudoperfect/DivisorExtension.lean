/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbundantPseudoperfect.ProductClasses
import Mathlib.Tactic

/-!
# Extending a divisor interval through larger products

For a product of at least four but fewer than all the primes in a block,
trade two factors for one outside the product or three for two outside.
Vary the two factors on the larger side. Under the size and scale bounds
of `le_layer_sum`, the preceding layer then has sum at least this product.
-/

open scoped ArithmeticFunction.sigma

namespace MathlibExt.NumberTheory.AbundantPseudoperfect

variable {P Q R T : Finset ℕ} {C X m k v w l : ℕ}

private lemma replace_factors (hC : 0 < C)
    (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ C * X) (hq : Q ⊆ P)
    (hr : R ⊆ Q) (ht : T ⊆ P \ Q) (hc : R.card = T.card + 1) (h : R.card ≤ 3) :
    (Q \ R) ∪ T ∈ P.powersetCard (Q.card - 1) ∧
      (∏ q ∈ Q, q) ≤ (∏ p ∈ (Q \ R) ∪ T, p) * (C ^ 3 * X) := by
  have hd : Disjoint (Q \ R) T :=
    Finset.disjoint_left.mpr fun _ hp hp' ↦ (Finset.mem_sdiff.mp (ht hp')).2
      (Finset.mem_sdiff.mp hp).1
  have ht' := ht.trans Finset.sdiff_subset
  refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset
    (Finset.sdiff_subset.trans hq) ht', ?_⟩, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hr]
    have := Finset.card_le_card hr
    omega
  · have hr' : (∏ p ∈ R, p) ≤ (C * X) ^ R.card :=
      (layer_bounds hP (k := R.card) (Finset.mem_image.mpr
        ⟨R, Finset.mem_powersetCard.mpr ⟨hr.trans hq, rfl⟩, rfl⟩)).2
    have htX : X ^ T.card ≤ ∏ p ∈ T, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod fun p hp ↦ (hP p (ht' hp)).1
    rw [Finset.prod_union hd, mul_assoc, ← Finset.prod_sdiff (f := fun x ↦ x) hr]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ (C * X) ^ R.card := hr'
      _ = X ^ T.card * (C ^ R.card * X) := by rw [mul_pow, hc, pow_succ X]; ring
      _ ≤ _ := Nat.mul_le_mul htX (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC h))

private lemma many_products (hp : ∀ p ∈ P, Nat.Prime p)
    {E : Finset (Finset ℕ)} {f : Finset ℕ → Finset ℕ} {M : ℕ}
    (hM : 0 < M) (hc : M ≤ E.card) (hi : Set.InjOn f E)
    (hf : ∀ t ∈ E, f t ∈ P.powersetCard k ∧ v ≤ (∏ p ∈ f t, p) * M) :
    v ≤ ∑ x ∈ layer P k, x := by
  let g (t) := ∏ p ∈ f t, p
  have hg : Set.InjOn g E := by
    intro s hs t ht he
    exact hi hs ht (prod_injective hp (Finset.mem_powersetCard.mp (hf s hs).1).1
      (Finset.mem_powersetCard.mp (hf t ht).1).1 he)
  have hsub : E.image g ⊆ layer P k := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨f s, (hf s hs).1, rfl⟩
  apply Nat.le_of_mul_le_mul_right _ hM
  calc
    v * M ≤ v * E.card := Nat.mul_le_mul_left _ hc
    _ = ∑ _ ∈ E, v := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ E, g t * M := Finset.sum_le_sum fun t ht ↦ (hf t ht).2
    _ = (∑ x ∈ E.image g, x) * M := by rw [Finset.sum_image hg, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset hsub)

/-- Suppose `P` consists of primes in `[X,C X]`, with `X,C > 0`, `2m ≤ #P`
and `C³ X ≤ choose(m,2)`. Each product of `k+1` of them, for
`3 ≤ k` and `k+1 < #P`, is at most the sum of the products of `k` of them. -/
public theorem le_layer_sum (hC : 0 < C) (hX : 0 < X)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ C * X)
    (hm : 2 * m ≤ P.card) (hc : C ^ 3 * X ≤ m.choose 2)
    (hk : 3 ≤ k) (hlt : k + 1 < P.card) (hv : v ∈ layer P (k + 1)) :
    v ≤ ∑ x ∈ layer P k, x := by
  obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hq, hcard⟩ := Finset.mem_powersetCard.mp hQ
  have he : Q.card - 1 = k := by omega
  by_cases h : m ≤ Q.card
  · obtain ⟨p, hp', hpQ⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard ▸ hlt : Q.card < P.card)
    have ht : ({p} : Finset ℕ) ⊆ P \ Q :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hp', hpQ⟩)
    refine many_products hp (E := Q.powersetCard 2) (M := C ^ 3 * X)
      (f := fun R ↦ (Q \ R) ∪ {p}) (by positivity) ?_ ?_ ?_
    · rw [Finset.card_powersetCard]
      exact hc.trans (Nat.choose_le_choose 2 h)
    · intro R hR R' hR' hrr
      have hr := (Finset.mem_powersetCard.mp hR).1
      have hr' := (Finset.mem_powersetCard.mp hR').1
      ext z
      simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton] at hrr
      grind
    · intro R hR
      obtain ⟨hr, hrc⟩ := Finset.mem_powersetCard.mp hR
      simpa only [he] using replace_factors hC hP hq hr ht (by simp [hrc]) (by omega)
  · obtain ⟨R, hr, hrc⟩ := Finset.exists_subset_card_eq (s := Q) (n := 3) (by omega)
    have hm' : m ≤ (P \ Q).card := by rw [Finset.card_sdiff_of_subset hq]; omega
    refine many_products hp (E := (P \ Q).powersetCard 2) (M := C ^ 3 * X)
      (f := fun T ↦ (Q \ R) ∪ T) (by positivity) ?_ ?_ ?_
    · rw [Finset.card_powersetCard]
      exact hc.trans (Nat.choose_le_choose 2 hm')
    · intro T hT T' hT' htt
      have ht := (Finset.mem_powersetCard.mp hT).1
      have ht' := (Finset.mem_powersetCard.mp hT').1
      ext z
      simp only [Finset.ext_iff, Finset.mem_union, Finset.mem_sdiff] at htt
      grind
    · intro T hT
      obtain ⟨ht, htc⟩ := Finset.mem_powersetCard.mp hT
      simpa only [he] using replace_factors hC hP hq hr ht (by omega) (by omega)

private def through (P : Finset ℕ) (k : ℕ) :=
  (∏ p ∈ P, p).properDivisors.filter fun v ↦ v.primeFactors.card ≤ k

private lemma add_layer (hp : ∀ p ∈ P, Nat.Prime p) (hlt : k + 1 < P.card)
    (hcov : Cover (through P k) l w) (h : ∀ v ∈ layer P (k + 1), v ≤ w) :
    Cover (through P (k + 1)) l (w + ∑ v ∈ layer P (k + 1), v) := by
  have hd : Disjoint (through P k) (layer P (k + 1)) := by
    refine Finset.disjoint_left.mpr fun v h₁ h₂ ↦ ?_
    have hl := (Finset.mem_filter.mp h₁).2
    rw [layer_rank hp h₂] at hl
    omega
  apply (hcov.extend hd fun v hv ↦ ⟨Nat.pos_of_mem_properDivisors
    (layer_proper hp hlt hv), (h v hv).trans (Nat.le_succ _)⟩).mono
  refine Finset.union_subset (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨h₁, h₂.trans (Nat.le_succ _)⟩
  · exact Finset.mem_filter.mpr ⟨layer_proper hp hlt hv, (layer_rank hp hv).le⟩

/-- Suppose `P` consists of at least four primes in `[X,C X]`, where `X,C > 0`,
`2m ≤ #P`, and `C³ X ≤ choose(m,2)`. From an interval covered by primes
and pair products of width at least `(C X)³`, the proper divisors of the
full product cover an interval at the same start whose normalized width
is at least the reciprocal sum of the primes. -/
public theorem extend_layers (hC : 0 < C) (hX : 0 < X)
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : ∀ p ∈ P, X ≤ p ∧ p ≤ C * X)
    (hm : 2 * m ≤ P.card) (hc : C ^ 3 * X ≤ m.choose 2)
    (hcard : 4 ≤ P.card) (hcov : Cover (P ∪ layer P 2) l w) (hw : (C * X) ^ 3 ≤ w) :
    let a := ∏ p ∈ P, p
    ∃ W, Cover a.properDivisors l W ∧ (∑ p ∈ P, (1 : ℝ) / p) ≤ (W : ℝ) / a := by
  have h₂ : Cover (through P 2) l w := by
    have hsub (j) (hj : j ≤ 2) : layer P j ⊆ through P 2 :=
      fun _ hv ↦ Finset.mem_filter.mpr ⟨layer_proper hp (by omega : j < P.card) hv,
        (layer_rank hp hv).trans_le hj⟩
    exact hcov.mono (Finset.union_subset (by simpa only [layer_one] using hsub 1 (by decide))
      (hsub 2 le_rfl))
  have step (k : ℕ) (hk : 3 ≤ k) (hk' : k < P.card) :
      ∃ W, Cover (through P k) l W ∧ ∑ v ∈ layer P k, v ≤ W := by
    induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨_, add_layer hp hk' h₂ (fun _ hv ↦ (layer_bounds hP hv).2.trans hw),
        Nat.le_add_left ..⟩
    | succ k hk ih =>
      obtain ⟨W, hW, hs⟩ := ih (by omega)
      exact ⟨_, add_layer hp hk' hW (fun _ hv ↦
        (le_layer_sum hC hX hp hP hm hc hk hk' hv).trans hs), Nat.le_add_left ..⟩
  obtain ⟨W, hW, hs⟩ := step (P.card - 1) (by omega) (by omega)
  refine ⟨W, hW.mono (Finset.filter_subset ..), ?_⟩
  have ha : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p h ↦ (hp p h).pos
  rw [← sum_quotients ha (P := P) (fun p h ↦ Finset.dvd_prod_of_mem (fun x ↦ x) h)]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.sum_le_sum_of_subset (quotients_subset_layer hp)).trans hs)) (Nat.cast_nonneg _)

end MathlibExt.NumberTheory.AbundantPseudoperfect
