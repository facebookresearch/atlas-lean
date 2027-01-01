/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic

/-!
# The local lemma for random subsets, with the expectation of a local function
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α ι : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem ex_nonneg {E : Finset α} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f : Finset α → ℝ}
    (hf : ∀ S ⊆ E, 0 ≤ f S) : 0 ≤ ex E ρ f := by
  have h := ex_mono (E := E) h0 h1 (f := fun _ => 0) (g := f) hf
  rwa [ex_const] at h

/-- The product-weight expectation of a product factors when the two functions depend on disjoint
sets of coordinates. -/
theorem ex_mul_of_disjoint (E : Finset α) (ρ : ℝ) {N M : Finset α} (hNM : Disjoint N M) :
    ∀ f g : Finset α → ℝ, (∀ S, f S = f (S ∩ N)) → (∀ S, g S = g (S ∩ M)) →
      ex E ρ (fun S => f S * g S) = ex E ρ f * ex E ρ g := by
  induction E using Finset.induction_on with
  | empty => intro f g _ _; simp [ex]
  | insert e E he ih =>
    intro f g hf hg
    have key : ∀ (N : Finset α) (f : Finset α → ℝ), (∀ S, f S = f (S ∩ N)) →
        (∀ S, f (insert e S) = f (insert e (S ∩ N))) ∧
          (e ∉ N → ∀ S, f (insert e S) = f S) := by
      intro N f hf
      refine ⟨fun S => ?_, fun h S => ?_⟩
      · rw [hf (insert e S), hf (insert e (S ∩ N))]
        congr 1
        ext x; simp only [mem_inter, mem_insert]; tauto
      · rw [hf (insert e S), hf S, insert_inter_of_notMem h]
    obtain ⟨f1, f2⟩ := key N f hf
    obtain ⟨g1, g2⟩ := key M g hg
    have e1 := ih (fun S => f (insert e S)) (fun S => g (insert e S)) f1 g1
    have e2 := ih f g hf hg
    rw [ex_insert he, ex_insert he f, ex_insert he g, e1, e2]
    by_cases hN : e ∈ N
    · have hM : e ∉ M := fun h => disjoint_left.mp hNM hN h
      rw [ex_congr (f := fun S => g (insert e S)) (g := g) fun S _ => g2 hM S]
      ring
    · rw [ex_congr (f := fun S => f (insert e S)) (g := f) fun S _ => f2 hN S]
      ring

open Classical in
/- The local lemma for random subsets. The event `B i` depends on `S ∩ T i` only, and every `T i`
meets at most `D` sets of the family. If each event has probability at most `x (1 - x) ^ D`, then
no event occurs with probability at least `(1 - x) ^ #ι`, and conditioning on this increases the
expectation of a nonnegative function of `S ∩ N` at most by the factor `(1 - x) ^ (-D')`, if `N`
meets at most `D'` sets of the family. -/
private theorem local_lemma [Fintype ι] {E : Finset α} {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (T : ι → Finset α) (B : ι → Finset α → Prop)
    (hB : ∀ i S, B i S ↔ B i (S ∩ T i)) {D : ℕ}
    (hD : ∀ i, #{j | ¬ Disjoint (T i) (T j)} ≤ D)
    (hp : ∀ i, pr E ρ (B i) ≤ x * (1 - x) ^ D) :
    (1 - x) ^ Fintype.card ι ≤ pr E ρ (fun S => ∀ i, ¬ B i S) ∧
      ∀ (N : Finset α) (D' : ℕ), #{j | ¬ Disjoint N (T j)} ≤ D' →
        ∀ f : Finset α → ℝ, (∀ S, 0 ≤ f S) → (∀ S, f S = f (S ∩ N)) →
          (1 - x) ^ D' * ex E ρ (fun S => if ∀ i, ¬ B i S then f S else 0) ≤
            ex E ρ f * pr E ρ (fun S => ∀ i, ¬ B i S) := by
  have hy : 0 < 1 - x := by linarith
  let g : Finset ι → Finset α → ℝ := fun I S => if ∀ i ∈ I, ¬ B i S then 1 else 0
  have g0 : ∀ I S, 0 ≤ g I S := fun I S => by simp only [g]; split_ifs <;> norm_num
  let q : Finset ι → ℝ := fun I => ex E ρ (g I)
  have q0 : ∀ I, 0 ≤ q I := fun I => ex_nonneg h0 h1 fun S _ => g0 I S
  have gmono : ∀ {I J : Finset ι}, I ⊆ J → ∀ S, g J S ≤ g I S := by
    intro I J h S
    simp only [g]
    by_cases h2 : ∀ i ∈ J, ¬ B i S
    · rw [ite_eq_left h2, ite_eq_left fun i hi => h2 i (h hi)]
    · rw [ite_eq_right h2]; split_ifs <;> norm_num
  -- a local function and the events that do not touch it
  have hind : ∀ (N : Finset α) (f : Finset α → ℝ), (∀ S, f S = f (S ∩ N)) → ∀ I : Finset ι,
      (∀ i ∈ I, Disjoint N (T i)) → ex E ρ (fun S => f S * g I S) = ex E ρ f * q I := by
    intro N f hf I hI
    refine ex_mul_of_disjoint E ρ (M := I.biUnion T) ?_ f (g I) hf fun S => ?_
    · rw [disjoint_biUnion_right]; exact hI
    · simp only [g]
      refine if_congr (forall₂_congr fun i hi => not_congr ?_) rfl rfl
      rw [hB i S, hB i (S ∩ I.biUnion T), inter_assoc,
        inter_eq_right.mpr (subset_biUnion_of_mem T hi)]
  -- one more event
  have hstep : ∀ m : ℕ, ∀ I : Finset ι, #I = m → ∀ i ∉ I, (1 - x) * q I ≤ q (insert i I) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro I hI i hi
      set Γ : Finset ι := {j ∈ I | ¬ Disjoint (T i) (T j)} with hΓ
      -- removing the neighbours
      have hrem : ∀ A : Finset ι, A ⊆ Γ → (1 - x) ^ #A * q (I \ Γ) ≤ q ((I \ Γ) ∪ A) := by
        intro A
        induction A using Finset.induction_on with
        | empty => intro _; simp
        | insert a A ha ih' =>
          intro hA
          have haΓ : a ∈ Γ := hA (mem_insert_self _ _)
          have haI : a ∈ I := (mem_filter.mp haΓ).1
          have h2 : a ∉ (I \ Γ) ∪ A := by
            rw [mem_union, not_or]; exact ⟨fun h => (mem_sdiff.mp h).2 haΓ, ha⟩
          have h3 : #((I \ Γ) ∪ A) < m := by
            rw [← hI]
            refine card_lt_card ⟨union_subset sdiff_subset
              (((subset_insert a A).trans hA).trans (filter_subset _ _)), fun h => h2 (h haI)⟩
          have h4 := ih _ h3 _ rfl a h2
          rw [card_insert_of_notMem ha, union_insert]
          calc (1 - x) ^ (#A + 1) * q (I \ Γ) = (1 - x) * ((1 - x) ^ #A * q (I \ Γ)) := by ring
            _ ≤ (1 - x) * q ((I \ Γ) ∪ A) := by
                gcongr; exact ih' ((subset_insert a A).trans hA)
            _ ≤ _ := h4
      have h2 := hrem Γ Subset.rfl
      rw [sdiff_union_of_subset (filter_subset _ _)] at h2
      have h3 : #Γ ≤ D := (card_le_card (filter_subset_filter _ (subset_univ I))).trans (hD i)
      have h4 : (1 - x) ^ D * q (I \ Γ) ≤ q I := by
        refine le_trans ?_ h2
        gcongr ?_ * _
        · exact q0 _
        · exact pow_le_pow_of_le_one hy.le (by linarith) h3
      -- the probability that `B i` occurs
      have h5 : q I ≤ q (insert i I) +
        ex E ρ (fun S => (if B i S then 1 else 0) * g (I \ Γ) S) := by
        simp only [q]
        rw [← ex_add]
        refine ex_mono h0 h1 fun S _ => ?_
        by_cases h6 : B i S
        · rw [ite_eq_left h6, one_mul]
          linarith [g0 (insert i I) S, gmono (sdiff_subset : I \ Γ ⊆ I) S]
        · rw [ite_eq_right h6, zero_mul, add_zero]
          simp only [g]
          by_cases h7 : ∀ j ∈ I, ¬ B j S
          · rw [ite_eq_left h7, ite_eq_left fun j hj => by
              rcases mem_insert.mp hj with rfl | hj
              · exact h6
              · exact h7 j hj]
          · rw [ite_eq_right h7]; split_ifs <;> norm_num
      rw [hind (T i) (fun S => if B i S then 1 else 0)
        (fun S => if_congr (hB i S) rfl rfl) (I \ Γ) (fun j hj => by
          obtain ⟨h6, h7⟩ := mem_sdiff.mp hj
          by_contra h8
          exact h7 (mem_filter.mpr ⟨h6, h8⟩)), ← pr_eq_ex] at h5
      have h6 : pr E ρ (B i) * q (I \ Γ) ≤ x * q I := by
        calc pr E ρ (B i) * q (I \ Γ) ≤ x * (1 - x) ^ D * q (I \ Γ) := by
              gcongr
              · exact q0 _
              · exact hp i
          _ = x * ((1 - x) ^ D * q (I \ Γ)) := by ring
          _ ≤ _ := by gcongr
      linarith
  have hadd : ∀ I A : Finset ι, Disjoint I A → (1 - x) ^ #A * q I ≤ q (I ∪ A) := by
    intro I A
    induction A using Finset.induction_on with
    | empty => intro _; simp
    | insert a A ha ih =>
      intro hd
      rw [disjoint_insert_right] at hd
      have h2 := hstep _ (I ∪ A) rfl a (by rw [mem_union, not_or]; exact ⟨hd.1, ha⟩)
      rw [card_insert_of_notMem ha, union_insert]
      calc (1 - x) ^ (#A + 1) * q I = (1 - x) * ((1 - x) ^ #A * q I) := by ring
        _ ≤ (1 - x) * q (I ∪ A) := by gcongr; exact ih hd.2
        _ ≤ _ := h2
  have hall : pr E ρ (fun S => ∀ i, ¬ B i S) = q univ := by
    rw [pr_eq_ex]
    exact ex_congr fun S _ => by simp [g]
  rw [hall]
  constructor
  · have h2 := hadd ∅ univ (disjoint_empty_left _)
    have h3 : q ∅ = 1 := by
      simp only [q, g, notMem_empty, false_imp_iff, implies_true, ite_true]
      exact ex_const 1
    rw [h3, mul_one, empty_union] at h2
    rwa [card_univ] at h2
  · intro N D' hN f hf hfN
    set Γ : Finset ι := {j | ¬ Disjoint N (T j)} with hΓ
    have h2 := hadd Γᶜ Γ disjoint_compl_left
    rw [union_comm, union_compl] at h2
    have h3 : (1 - x) ^ D' * q Γᶜ ≤ q univ := by
      refine le_trans ?_ h2
      gcongr ?_ * _
      · exact q0 _
      · exact pow_le_pow_of_le_one hy.le (by linarith) hN
    have h4 : ex E ρ (fun S => if ∀ i, ¬ B i S then f S else 0) ≤ ex E ρ f * q Γᶜ := by
      rw [← hind N f hfN Γᶜ fun j hj => by
        by_contra h5
        exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ _, h5⟩)]
      refine ex_mono h0 h1 fun S _ => ?_
      by_cases h5 : ∀ i, ¬ B i S
      · rw [ite_eq_left h5]
        have : g Γᶜ S = 1 := ite_eq_left fun i _ => h5 i
        rw [this, mul_one]
      · rw [ite_eq_right h5]; exact mul_nonneg (hf S) (g0 _ S)
    have h5 : 0 ≤ ex E ρ f := ex_nonneg h0 h1 fun S _ => hf S
    calc (1 - x) ^ D' * ex E ρ (fun S => if ∀ i, ¬ B i S then f S else 0) ≤
        (1 - x) ^ D' * (ex E ρ f * q Γᶜ) := by gcongr
      _ = ex E ρ f * ((1 - x) ^ D' * q Γᶜ) := by ring
      _ ≤ _ := by gcongr

open Classical in
/-- Under the local probability and dependency bounds and the stated locality and nonnegativity
assumptions on the costs, a subset avoids all bad events with total cost times `(1 - x) ^ D'` at
most the sum of the expected costs. -/
theorem exists_local_choice [Fintype ι] {V : Type*} [Fintype V] {E : Finset α} {ρ x : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1) (T : ι → Finset α)
    (B : ι → Finset α → Prop) (hB : ∀ i S, B i S ↔ B i (S ∩ T i)) {D D' : ℕ}
    (hD : ∀ i, #{j | ¬ Disjoint (T i) (T j)} ≤ D)
    (hp : ∀ i, pr E ρ (B i) ≤ x * (1 - x) ^ D) (N : V → Finset α)
    (hN : ∀ v, #{j | ¬ Disjoint (N v) (T j)} ≤ D') (f : V → Finset α → ℝ)
    (hf0 : ∀ v S, 0 ≤ f v S) (hf : ∀ v S, f v S = f v (S ∩ N v)) :
    ∃ S ⊆ E, (∀ i, ¬ B i S) ∧ (1 - x) ^ D' * ∑ v, f v S ≤ ∑ v, ex E ρ (f v) := by
  obtain ⟨h2', h3⟩ := local_lemma h0 h1 hx0 hx1 T B hB hD hp
  have h2 : 0 < pr E ρ (fun S => ∀ i, ¬ B i S) :=
    lt_of_lt_of_le (pow_pos (by linarith) _) h2'
  set A : Finset α → Prop := fun S => ∀ i, ¬ B i S with hA
  by_contra hno
  push Not at hno
  have h4 : ∀ v, (1 - x) ^ D' * ex E ρ (fun S => if A S then f v S else 0) ≤
      ex E ρ (f v) * pr E ρ A := fun v => h3 (N v) D' (hN v) (f v) (hf0 v) (hf v)
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ v, ex E ρ (f v) := ⟨_, rfl⟩
  rw [← hc] at hno
  have h5 : c * pr E ρ A <
      ∑ v, (1 - x) ^ D' * ex E ρ (fun S => if A S then f v S else 0) := by
    have h6 : ∑ v, (1 - x) ^ D' * ex E ρ (fun S => if A S then f v S else 0) =
        ex E ρ fun S => if A S then (1 - x) ^ D' * ∑ v, f v S else 0 := by
      unfold ex
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      by_cases h7 : A S
      · simp only [ite_eq_left h7, mul_sum]
        exact sum_congr rfl fun v _ => by ring
      · simp only [ite_eq_right h7, mul_zero, sum_const_zero]
    rw [h6]
    have h1' : 0 ≤ 1 - ρ := by linarith
    -- some set has positive weight
    obtain ⟨S₀, hS₀, hw⟩ : ∃ S ∈ E.powerset, 0 <
      if A S then ρ ^ #S * (1 - ρ) ^ (#E - #S) else 0 := by
      by_contra hall
      push Not at hall
      refine absurd ?_ (not_le.mpr h2)
      unfold pr
      convert sum_nonpos hall
    have hA₀ : A S₀ := by
      by_contra h7
      rw [ite_eq_right h7] at hw
      exact lt_irrefl _ hw
    rw [ite_eq_left hA₀] at hw
    unfold pr ex
    rw [mul_sum]
    refine sum_lt_sum (fun S hS => ?_) ⟨S₀, hS₀, ?_⟩
    · beta_reduce
      by_cases h7 : A S
      · rw [ite_eq_left h7, ite_eq_left h7, mul_comm]
        exact mul_le_mul_of_nonneg_left (hno S (mem_powerset.mp hS) h7).le (by positivity)
      · rw [ite_eq_right h7, ite_eq_right h7, mul_zero, mul_zero]
    · beta_reduce
      rw [ite_eq_left hA₀, ite_eq_left hA₀, mul_comm]
      exact mul_lt_mul_of_pos_left (hno S₀ (mem_powerset.mp hS₀) hA₀) hw
  have h6 := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => h4 v
  rw [← sum_mul, ← hc] at h6
  linarith

/-- Under the local probability, size and overlap bounds, a subset avoids all bad events and
satisfies `A` if the failure probability of `A` is below the stated avoidance bound. -/
theorem exists_local_global [Fintype ι] {E : Finset α} {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (T : ι → Finset α) (B : ι → Finset α → Prop)
    (hB : ∀ i S, B i S ↔ B i (S ∩ T i)) {D m r : ℕ} (hT : ∀ i, #(T i) ≤ r)
    (hm : ∀ p, #{j | p ∈ T j} ≤ m) (hrm : r * m ≤ D)
    (hp : ∀ i, pr E ρ (B i) ≤ x * (1 - x) ^ D) (A : Finset α → Prop)
    (hA : pr E ρ (fun S => ¬ A S) < (1 - x) ^ Fintype.card ι) :
    ∃ S ⊆ E, (∀ i, ¬ B i S) ∧ A S := by
  classical
  have hD : ∀ i, #{j | ¬ Disjoint (T i) (T j)} ≤ D := by
    intro i
    have h : ({j | ¬ Disjoint (T i) (T j)} : Finset ι) ⊆ (T i).biUnion fun p => {j | p ∈ T j} := by
      intro j hj
      obtain ⟨p, hp, hp'⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, hp'⟩⟩
    refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum fun p _ => hm p).trans ?_))
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (hT i)).trans hrm
  have h2 := (local_lemma h0 h1 hx0 hx1 T B hB hD hp).1
  by_contra hno
  push Not at hno
  have h3 : pr E ρ (fun S => ∀ i, ¬ B i S) ≤ pr E ρ (fun S => ¬ A S) :=
    pr_mono h0 h1 fun S hS h => hno S hS h
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
