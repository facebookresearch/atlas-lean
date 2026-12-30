/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Booster
public import MathlibExt.GraphTheory.HamiltonCyclePacking.DirectedHam
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Merge

import MathlibExt.GraphTheory.HamiltonCyclePacking.AbsorbPerm
import MathlibExt.GraphTheory.HamiltonCyclePacking.Growth
import MathlibExt.GraphTheory.HamiltonCyclePacking.StepSetLocal
import Mathlib.Tactic

/-!
# Turning many permutations into Hamilton cycles with a sparse reserve and random closing pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- The reserve pairs that are still unused. -/
def Unused {n : ℕ} (Ea T : Finset (Sym2 (Fin n))) (v p : Fin n) : Prop :=
  s(v, p) ∈ Ea ∧ s(v, p) ∉ T

/-- The first `i` permutations are Hamilton cycles that use arcs of the old permutations, reserve
pairs and pairs of `Z`. The function `L` bounds the numbers of used reserve pairs. -/
structure FamState {n : ℕ} (Ea : Finset (Sym2 (Fin n))) (σ : ℕ → Equiv.Perm (Fin n))
    (Ds : ℕ → Finset (Fin n)) (lam g : ℝ) (i : ℕ) (Z : Finset (Sym2 (Fin n)))
    (τ : ℕ → Equiv.Perm (Fin n)) (L : Fin n → ℕ) : Prop where
  full : ∀ j < i, IsFullCycle (τ j)
  mem : ∀ j < i, ∀ x, (∃ y, s(y, σ j y) = s(x, τ j x)) ∨ s(x, τ j x) ∈ Ea ∨ s(x, τ j x) ∈ Z
  disj : ∀ j < i, ∀ j' < i, ∀ x y, s(x, τ j x) = s(y, τ j' y) → j = j' ∧ x = y
  load : ∀ v, #{p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ i} ≤ L v +
    ∑ j ∈ range i, ((if v ∈ Ds j then 1 else 0) + if (σ j)⁻¹ v ∈ Ds j then 1 else 0)
  pot : ∑ v, Real.exp (lam * L v) ≤ n * g ^ i

/-- Enlarging the available set of closing pairs preserves a family state. -/
theorem FamState.mono {n : ℕ} {Ea : Finset (Sym2 (Fin n))} {σ : ℕ → Equiv.Perm (Fin n)}
    {Ds : ℕ → Finset (Fin n)} {lam g : ℝ} {i : ℕ} {Z Z' : Finset (Sym2 (Fin n))}
    {τ : ℕ → Equiv.Perm (Fin n)} {L : Fin n → ℕ} (hZ : Z ⊆ Z')
    (h : FamState Ea σ Ds lam g i Z τ L) : FamState Ea σ Ds lam g i Z' τ L :=
  ⟨h.full, fun j hj x => (h.mem j hj x).imp id (Or.imp id fun h => hZ h), h.disj, h.load, h.pot⟩

/-- A set of pivots for the next permutation. -/
structure GoodPivots {n : ℕ} (Ea : Finset (Sym2 (Fin n))) (X : Finset (Fin n))
    (T : Finset (Sym2 (Fin n))) (σ : Equiv.Perm (Fin n)) (L : Fin n → ℕ) (lam g : ℝ) (m s : ℕ)
    (κ : ℝ) (S : Finset (Fin n)) : Prop where
  size : s ≤ #S
  act : ∀ p ∈ S, p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X
  low : ∀ v ∉ X, m + 2 ≤ #{p ∈ S | s(v, p) ∈ Ea ∧ s(v, p) ∉ T}
  high : ∀ v ∉ X, (#{p ∈ S | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : ℝ) ≤ κ
  pot : ∑ v, Real.exp (lam * L v) * Real.exp (2 * lam * #(S ∩ {v, σ v, σ⁻¹ v})) ≤
    g * ∑ v, Real.exp (lam * L v)

/-- With the stated disjointness and size conditions, a valid pivot choice and closing cycle extend
a family state by one permutation. -/
theorem FamState.step {n : ℕ} (hn : 3 ≤ n) {Ea Z : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {X S : Finset (Fin n)} {lam g κ : ℝ}
    {m s i r : ℕ} {τ : ℕ → Equiv.Perm (Fin n)} {L : Fin n → ℕ} (hir : i < r) (hg : 0 ≤ g)
    (hσ : ∀ i < r, ∀ x, σ i x ≠ x) (hσ2 : ∀ i < r, ∀ x, σ i (σ i x) ≠ x)
    (hσd : ∀ i < r, ∀ j < r, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j)
    (hEa : ∀ i < r, ∀ x, s(x, σ i x) ∉ Ea) (hEc : ∀ i < r, ∀ x, s(x, σ i x) ∉ Z)
    (h : FamState Ea σ Ds lam g i Z τ L)
    (hS : GoodPivots Ea X (usedPairs τ i) (σ i) L lam g m s κ S)
    (hC : ClosedBy (σ i) (Unused Ea (usedPairs τ i)) {v | v ∉ X} S (Ds i) (Z \ usedPairs τ i)) :
    ∃ τ' L', FamState Ea σ Ds lam g (i + 1) Z τ' L' := by
  classical
  set T := usedPairs τ i with hT
  obtain ⟨C, hC, hall, hcl⟩ := hC
  obtain ⟨τ₁, t1, t2, t3, t4, -⟩ := hC.exists_perm (hσ i hir) hall hcl
  have s1 : IsFullCycle τ₁ := ⟨t1, t2⟩
  have huse : ∀ x, (∃ y, s(y, σ i y) = s(x, τ₁ x)) ∨
      ((s(x, τ₁ x) ∈ Ea ∨ s(x, τ₁ x) ∈ Z) ∧ s(x, τ₁ x) ∉ T) := by
    intro x
    rcases t3 x with (h1 | h1 | ⟨-, -, h1 | h1⟩) | ⟨-, -, h1 | h1⟩
    · exact .inl ⟨x, by rw [h1]⟩
    · exact .inl ⟨τ₁ x, by rw [Sym2.eq_swap, ← h1]⟩
    · exact .inr ⟨.inl h1.1, h1.2⟩
    · unfold Unused at h1; rw [Sym2.eq_swap] at h1; exact .inr ⟨.inl h1.1, h1.2⟩
    · exact .inr ⟨.inr (mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩
    · rw [Sym2.eq_swap] at h1
      exact .inr ⟨.inr (mem_sdiff.mp h1).1, (mem_sdiff.mp h1).2⟩
  let τ' : ℕ → Equiv.Perm (Fin n) := fun j => if j = i then τ₁ else τ j
  have e1 : ∀ j < i, τ' j = τ j := fun j hj => ite_eq_right (by omega)
  have e2 : τ' i = τ₁ := ite_eq_left rfl
  have hT' : usedPairs τ' i = T := usedPairs_congr e1
  have hnew : ∀ x, s(x, τ₁ x) ∉ T := by
    intro x hx
    rcases huse x with ⟨y, hy⟩ | h1
    · obtain ⟨j', hj', z, hz⟩ := mem_usedPairs.mp hx
      rcases h.mem j' hj' z with ⟨y', h1⟩ | h1 | h1
      · have := hσd j' (by omega) i hir y' y (by rw [h1, hz, hy])
        omega
      · rw [hz, ← hy] at h1; exact hEa i hir y h1
      · rw [hz, ← hy] at h1; exact hEc i hir y h1
    · exact h1.2 hx
  refine ⟨τ', fun v => L v + 2 * #(S ∩ {v, σ i v, (σ i)⁻¹ v}), ?_, ?_, ?_, fun v => ?_, ?_⟩
  · intro j' hj'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h1 | rfl
    · rw [e1 j' h1]; exact h.full j' h1
    · rw [e2]; exact s1
  · intro j' hj' x
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h1 | rfl
    · rw [e1 j' h1]; exact h.mem j' h1 x
    · rw [e2]; exact (huse x).imp id fun h => h.1
  · intro j₁ hj₁ j₂ hj₂ x y hxy
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj₁ with h1 | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj₂ with h2 | rfl
    · rw [e1 _ h1, e1 _ h2] at hxy; exact h.disj _ h1 _ h2 x y hxy
    · rw [e1 _ h1, e2] at hxy
      exact absurd (mem_usedPairs.mpr ⟨j₁, h1, x, hxy⟩) (hnew y)
    · rw [e1 _ h2, e2] at hxy
      exact absurd (mem_usedPairs.mpr ⟨j₂, h2, y, hxy.symm⟩) (hnew x)
    · rw [e2] at hxy
      refine ⟨rfl, ?_⟩
      rcases Sym2.eq_iff.mp hxy with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h1
      · exact absurd (by rw [h2, ← h1]) (s1.sq_ne hn x)
  · have h1 : ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ usedPairs τ' (i + 1)} : Finset (Fin n)) ⊆
        ({p | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} : Finset (Fin n)) ∪
          ({p | s(v, p) ∈ Ea ∧ ∃ x, s(x, τ₁ x) = s(v, p)} : Finset (Fin n)) := by
      intro p hp
      obtain ⟨-, h2, h3⟩ := mem_filter.mp hp
      rw [mem_usedPairs_succ, hT', e2] at h3
      rw [mem_union, mem_filter, mem_filter]
      exact h3.imp (fun h => ⟨mem_univ _, h2, h⟩) fun h => ⟨mem_univ _, h2, h⟩
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := h.load v
    rw [← hT] at h3
    have h4 := card_new_pairs_le (S := S) (U := S) (Ds := Ds i) (τ := τ₁) Subset.rfl (hσ2 i hir)
      (hEa i hir) t4 v
    rw [sum_range_succ]
    omega
  · have h1 : ∀ v, Real.exp (lam * ((L v + 2 * #(S ∩ {v, σ i v, (σ i)⁻¹ v}) : ℕ) : ℝ)) =
        Real.exp (lam * L v) * Real.exp (2 * lam * #(S ∩ {v, σ i v, (σ i)⁻¹ v})) := fun v => by
      rw [← Real.exp_add]; push_cast; ring_nf
    simp only [h1]
    refine hS.pot.trans ?_
    rw [pow_succ]
    calc g * ∑ v, Real.exp (lam * L v) ≤ g * (n * g ^ i) := by gcongr; exact h.pot
      _ = _ := by ring

/-- `N` steps of the merging process can be done with the closing pairs in `Z`. -/
private def FamReach {n : ℕ} (Ea : Finset (Sym2 (Fin n))) (σ : ℕ → Equiv.Perm (Fin n))
    (Ds : ℕ → Finset (Fin n)) (X : Finset (Fin n)) (lam g : ℝ) (m s : ℕ) (κ : ℝ) (r N : ℕ)
    (Z : Finset (Sym2 (Fin n))) : Prop :=
  ∃ i ≤ r, ∃ τ L, FamState Ea σ Ds lam g i Z τ L ∧ (N ≤ ∑ j ∈ range i, #(Ds j) ∨
    (i < r ∧ ∃ S, GoodPivots Ea X (usedPairs τ i) (σ i) L lam g m s κ S ∧ ∃ P,
      CyclePath (σ i) (Unused Ea (usedPairs τ i)) (fun x y => s(x, y) ∈ Z \ usedPairs τ i)
        {v | v ∉ X} S (Ds i) P ∧ N + 1 ≤ ∑ j ∈ range i, #(Ds j) + #{x ∈ Ds i | x ∈ P}))

private theorem FamReach.mono {n : ℕ} {Ea : Finset (Sym2 (Fin n))} {σ : ℕ → Equiv.Perm (Fin n)}
    {Ds : ℕ → Finset (Fin n)} {X : Finset (Fin n)} {lam g : ℝ} {m s : ℕ} {κ : ℝ} {r N : ℕ}
    {Z Z' : Finset (Sym2 (Fin n))} (hZ : Z ⊆ Z') (h : FamReach Ea σ Ds X lam g m s κ r N Z) :
    FamReach Ea σ Ds X lam g m s κ r N Z' := by
  obtain ⟨i, hi, τ, L, h1, h2⟩ := h
  refine ⟨i, hi, τ, L, h1.mono hZ, h2.imp id ?_⟩
  rintro ⟨h3, S, h4, P, h5, h6⟩
  exact ⟨h3, S, h4, P, h5.mono_close fun x y h => sdiff_subset_sdiff hZ Subset.rfl h, h6⟩

/-- The hypotheses on the reserve, the permutations and the numbers for the merging process. -/
structure ReserveData {n : ℕ} (Ea E : Finset (Sym2 (Fin n))) (σ : ℕ → Equiv.Perm (Fin n))
    (Ds : ℕ → Finset (Fin n)) (X : Finset (Fin n)) (lam g κ β τ₀ : ℝ) (r m M μ h b : ℕ) : Prop where
  fix : ∀ i < r, ∀ x, σ i x ≠ x
  sq : ∀ i < r, ∀ x, σ i (σ i x) ≠ x
  dis : ∀ i < r, ∀ j < r, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j
  offEa : ∀ i < r, ∀ x, s(x, σ i x) ∉ Ea
  offE : ∀ i < r, ∀ x, s(x, σ i x) ∉ E
  cyc : ∀ i < r, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x
  act : ∀ i < r, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X
  up : UpperPairs (fun x y => s(x, y) ∈ Ea) β τ₀
  β0 : 0 ≤ β
  τ0 : 0 ≤ τ₀
  g0 : 0 ≤ g
  sep : Disjoint Ea E
  small : 5 * β * M + 6 * τ₀ < m
  mid : β * μ + 2 * τ₀ < m
  large : ∀ H C : Finset (Fin n), M < #H → μ < #C → κ * #H <
    (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ)
  pool : ∀ F : Finset (Sym2 (Fin n)), h * h ≤ 2 * #F →
    (∀ e ∈ F, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∉ X) → b + ∑ i ∈ range r, #(Ds i) ≤ #(F ∩ E)
  total : b + ∑ i ∈ range r, #(Ds i) ≤ #E
  pivots : ∀ i < r, ∀ τ L Z, Z ⊆ E → FamState Ea σ Ds lam g i Z τ L →
    ∃ S, GoodPivots Ea X (usedPairs τ i) (σ i) L lam g m (3 * h + 2 * μ + 2) κ S

/-- A designated vertex on a nontrivial permutation cycle with active endpoints gives a cycle path
under the stated permutation assumptions. -/
theorem exists_cyclePath {V : Type*} [Finite V] [DecidableEq V] {σ : Equiv.Perm V}
    {Q Qc : V → V → Prop} {A : Set V} {U Ds : Finset V} (hσ : ∀ x, σ x ≠ x) {x : V} (hx : x ∈ A)
    (hx' : σ x ∈ A) (hxD : x ∈ Ds) : ∃ P, CyclePath σ Q Qc A U Ds P := by
  obtain ⟨K, k1, hK, k2, k3, k4, k5, k6, k7⟩ := exists_opened_cycle hσ x
  refine ⟨K, k1, hK, k2.imp fun a b hab => .inl (.inr (.inl hab)), fun a ha => ?_,
    fun b hb => ?_, k5, fun z hz _ _ h3 => k7 z hz fun h => h3 (h ▸ hxD), ?_⟩
  · rw [k3] at ha; obtain rfl := Option.some.inj ha; exact hx
  · rw [k4] at hb; obtain rfl := Option.some.inj hb; exact hx'
  · rw [badCount_eq_zero (k2.imp fun a b hab => .inr (.inl hab)), zero_add,
      Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
    exact ⟨x, mem_filter.mpr ⟨hxD, (k6 x).mpr (Equiv.Perm.SameCycle.refl _ _)⟩⟩

open Classical in
/- Sets of more than `M` active vertices are joined by unused pairs to all but `μ` pivots. -/
private theorem GoodPivots.big {n : ℕ} {Ea T : Finset (Sym2 (Fin n))} {X S : Finset (Fin n)}
    {σ : Equiv.Perm (Fin n)} {L : Fin n → ℕ} {lam g κ : ℝ} {m s M μ : ℕ}
    (hS : GoodPivots Ea X T σ L lam g m s κ S)
    (hlarge : ∀ H C : Finset (Fin n), M < #H → μ < #C → κ * #H <
      (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ))
    (H : Finset (Fin n)) (hH : M < #H) (hHX : ∀ v ∈ H, v ∈ {v | v ∉ X}) :
    #S ≤ #{p ∈ S | ∃ a ∈ H, Unused Ea T a p} + μ := by
  set C : Finset (Fin n) := {p ∈ S | ¬ ∃ a ∈ H, Unused Ea T a p} with hC
  have h1 := card_filter_add_card_filter_not (s := S) fun p => ∃ a ∈ H, Unused Ea T a p
  rw [← hC] at h1
  suffices h2 : #C ≤ μ by omega
  by_contra hno
  push Not at hno
  have h2 := hlarge H C hH hno
  have h3 : (pairCount (fun x y => s(x, y) ∈ Ea) H C : ℝ) ≤ κ * #H := by
    rw [pairCount_eq_sum]
    push_cast
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun v hv => ?_
    refine le_trans ?_ (hS.high v (hHX v hv))
    have h4 : #{p ∈ C | s(v, p) ∈ Ea} ≤ #{p ∈ S | s(v, p) ∈ Ea ∧ s(v, p) ∈ T} := by
      refine card_le_card fun p hp => ?_
      obtain ⟨h5, h6⟩ := mem_filter.mp hp
      obtain ⟨h7, h8⟩ := mem_filter.mp h5
      refine mem_filter.mpr ⟨h7, h6, ?_⟩
      by_contra h9
      exact h8 ⟨v, hv, h6, h9⟩
    refine le_trans (le_of_eq ?_) (Nat.cast_le.mpr h4)
    congr!
  linarith

open Classical in
/- One step of the merging process. -/
private theorem ReserveData.step {n : ℕ} (hn : 3 ≤ n) {Ea E : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {X : Finset (Fin n)} {lam g κ β τ₀ : ℝ}
    {r m M μ h b : ℕ} (R : ReserveData Ea E σ Ds X lam g κ β τ₀ r m M μ h b) {N : ℕ}
    (hN : N < ∑ i ∈ range r, #(Ds i)) {Z : Finset (Sym2 (Fin n))} (hZ : Z ⊆ E) (hZN : #Z ≤ N)
    (hR : FamReach Ea σ Ds X lam g m (3 * h + 2 * μ + 2) κ r N Z) :
    ∃ F ⊆ E, b ≤ #F ∧ ∀ e ∈ F,
      FamReach Ea σ Ds X lam g m (3 * h + 2 * μ + 2) κ r (N + 1) (insert e Z) := by
  set s := 3 * h + 2 * μ + 2 with hs
  by_cases hnext : FamReach Ea σ Ds X lam g m s κ r (N + 1) Z
  · exact ⟨E, Subset.rfl, by have := R.total; omega, fun e _ => hnext.mono (subset_insert e Z)⟩
  obtain ⟨i, hi, τ, L, h1, h2⟩ := hR
  have hir : i < r := by
    rcases Nat.lt_or_eq_of_le hi with h3 | rfl
    · exact h3
    · exfalso
      exact hnext ⟨i, le_rfl, τ, L, h1, .inl (by omega)⟩
  set T := usedPairs τ i with hT
  set q := ∑ j ∈ range i, #(Ds j) with hq
  -- pivots and a path for the current permutation
  obtain ⟨S, hS, P, hP, hPN⟩ : ∃ S, GoodPivots Ea X T (σ i) L lam g m s κ S ∧ ∃ P,
      CyclePath (σ i) (Unused Ea T) (fun x y => s(x, y) ∈ Z \ T) {v | v ∉ X} S (Ds i) P ∧
        N + 1 ≤ q + #{x ∈ Ds i | x ∈ P} := by
    rcases h2 with h2 | ⟨-, h2⟩
    · obtain ⟨S, hS⟩ := R.pivots i hir τ L Z hZ h1
      obtain ⟨x, hx, -⟩ := R.cyc i hir ⟨0, by omega⟩
      obtain ⟨P, hP⟩ := exists_cyclePath (Q := Unused Ea T) (Qc := fun x y => s(x, y) ∈ Z \ T)
        (A := {v | v ∉ X}) (U := S) (R.fix i hir) (R.act i hir x hx).1 (R.act i hir x hx).2 hx
      exact ⟨S, hS, P, hP, by have := hP.count; omega⟩
    · exact h2
  -- a path that meets as many cycles as possible
  obtain ⟨P', hP', hmax⟩ : ∃ P', CyclePath (σ i) (Unused Ea T) (fun x y => s(x, y) ∈ Z \ T)
      {v | v ∉ X} S (Ds i) P' ∧ ∀ P'', CyclePath (σ i) (Unused Ea T)
        (fun x y => s(x, y) ∈ Z \ T) {v | v ∉ X} S (Ds i) P'' →
          #{x ∈ Ds i | x ∈ P''} ≤ #{x ∈ Ds i | x ∈ P'} := by
    let 𝒮 : Set ℕ := {l | ∃ P, CyclePath (σ i) (Unused Ea T) (fun x y => s(x, y) ∈ Z \ T)
      {v | v ∉ X} S (Ds i) P ∧ #{x ∈ Ds i | x ∈ P} = l}
    have hb : BddAbove 𝒮 := by
      refine ⟨#(Ds i), ?_⟩
      rintro l ⟨P, -, rfl⟩
      exact card_filter_le _ _
    obtain ⟨P', hP', hPl⟩ := Nat.sSup_mem (s := 𝒮) ⟨_, P, hP, rfl⟩ hb
    exact ⟨P', hP', fun P'' h => by rw [hPl]; exact le_csSup hb ⟨P'', h, rfl⟩⟩
  have hl := hmax P hP
  have hlN : q + #{x ∈ Ds i | x ∈ P'} = N + 1 := by
    by_contra hno
    exact hnext ⟨i, hi, τ, L, h1, .inr ⟨hir, S, hS, P', hP', by omega⟩⟩
  have hlD : #{x ∈ Ds i | x ∈ P'} ≤ #(Ds i) := card_filter_le _ _
  obtain ⟨F, f1, f2⟩ := exists_boosters (Q := Unused Ea T) (A := {v | v ∉ X}) (U := S)
    (Ds := Ds i) (M := M) (μ := μ) (m := m) (j := M) (h := h) (Z := Z \ T)
    (l := #{x ∈ Ds i | x ∈ P'})
    (R.up.mono fun _ _ h => h.1) R.β0 R.τ0 (R.fix i hir) (fun p hp => hS.act p hp) (R.cyc i hir)
    (fun x hx => R.act i hir x hx) (fun v hv => (hS.low v hv).trans
      (le_of_eq (congrArg card (filter_congr fun p _ => Iff.rfl)))) Nat.lt_two_pow_self
    R.small (fun H h3 h4 => by convert hS.big R.large H h3 h4) R.mid hS.size hP' (by congr!)
    (fun P'' h => by convert hmax P'' h)
  -- used pairs of the pool lie in `Z`
  have husedE : ∀ e ∈ E, e ∈ T → e ∈ Z := by
    intro e he heT
    obtain ⟨j, hj, x, rfl⟩ := mem_usedPairs.mp heT
    rcases h1.mem j hj x with ⟨y, hy⟩ | h3 | h3
    · exact absurd he (hy ▸ R.offE j (by omega) y)
    · exact absurd he (disjoint_left.mp R.sep h3)
    · exact h3
  refine ⟨(F ∩ E) \ Z, sdiff_subset.trans inter_subset_right, ?_, fun e he => ?_⟩
  · have h3 := R.pool F f1 fun e he => ⟨(f2 e he).1, (f2 e he).2.1⟩
    have h4 := le_card_sdiff Z (F ∩ E)
    omega
  · obtain ⟨h3, h4⟩ := mem_sdiff.mp he
    obtain ⟨h5, h6⟩ := mem_inter.mp h3
    have heT : e ∉ T := fun h => h4 (husedE e h6 h)
    have hins : insert e (Z \ T) = insert e Z \ T := (insert_sdiff_of_notMem Z heT).symm
    have hZe : insert e Z ⊆ E := insert_subset h6 hZ
    have h1' := h1.mono (subset_insert e Z)
    rcases (f2 e h5).2.2 with h7 | ⟨P'', h7, h8⟩
    · rw [hins] at h7
      obtain ⟨τ', L', h9⟩ := FamState.step hn hir R.g0 R.fix R.sq R.dis R.offEa
        (fun j hj x h => R.offE j hj x (hZe h)) h1' hS h7
      refine ⟨i + 1, hir, τ', L', h9, .inl ?_⟩
      rw [sum_range_succ]
      omega
    · rw [hins] at h7
      refine ⟨i, hi, τ, L, h1', .inr ⟨hir, S, hS, P'', h7, ?_⟩⟩
      have h9 : #{x ∈ Ds i | x ∈ P'} < #{x ∈ Ds i | x ∈ P''} := by convert h8
      omega

open Classical in
/-- Under the reserve and sampling hypotheses, the probability of failing to obtain disjoint full
cycles from the given arcs, reserve and sampled closing pairs satisfies the stated exponential
bound. -/
theorem ReserveData.pr_no_cycles_le {n : ℕ} (hn : 3 ≤ n) {Ea E : Finset (Sym2 (Fin n))}
    {σ : ℕ → Equiv.Perm (Fin n)} {Ds : ℕ → Finset (Fin n)} {X : Finset (Fin n)} {lam g κ β τ₀ : ℝ}
    {r m M μ h b : ℕ} (R : ReserveData Ea E σ Ds X lam g κ β τ₀ r m M μ h b) {ρ θ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) (hθ : 1 ≤ θ) :
    pr E ρ (fun S => ¬ ∃ τ : ℕ → Equiv.Perm (Fin n), (∀ i < r, IsFullCycle (τ i)) ∧
      (∀ i < r, ∀ x, (∃ y, s(y, σ i y) = s(x, τ i x)) ∨ s(x, τ i x) ∈ Ea ∨ s(x, τ i x) ∈ S) ∧
      ∀ i < r, ∀ j < r, ∀ x y, s(x, τ i x) = s(y, τ j y) → i = j ∧ x = y) ≤
      (∑ i ∈ range r, #(Ds i) : ℕ) * (θ ^ (∑ i ∈ range r, #(Ds i)) *
        Real.exp (ρ * #E / θ - ρ * b)) := by
  refine le_trans (pr_mono h0 h1 fun S _ hno => ?_) (pr_no_reach_le h0 h1 hθ
    (FamReach Ea σ Ds X lam g m (3 * h + 2 * μ + 2) κ r) ?_
    fun N hN Z hZ hZN hR => R.step hn hN hZ hZN hR)
  · rintro ⟨Z, hZS, -, i, hi, τ, L, h2, h3⟩
    have hir : i = r := by
      rcases h3 with h3 | ⟨hir, -, -, P, hP, h3⟩
      · by_contra hne
        have hlt : i < r := by omega
        obtain ⟨x, hx, -⟩ := R.cyc i hlt ⟨0, by omega⟩
        have h5 : ∑ j ∈ range (i + 1), #(Ds j) ≤ ∑ j ∈ range r, #(Ds j) :=
          sum_le_sum_of_subset (range_subset_range.mpr hlt)
        rw [sum_range_succ] at h5
        have h7 := card_pos.mpr ⟨x, hx⟩
        omega
      · exfalso
        have h4 : #{x ∈ Ds i | x ∈ P} ≤ #(Ds i) := card_filter_le _ _
        have h5 : ∑ j ∈ range (i + 1), #(Ds j) ≤ ∑ j ∈ range r, #(Ds j) :=
          sum_le_sum_of_subset (range_subset_range.mpr hir)
        rw [sum_range_succ] at h5
        omega
    subst hir
    exact hno ⟨τ, h2.full, fun j hj x => (h2.mem j hj x).imp id (Or.imp id fun h => hZS h), h2.disj⟩
  · refine ⟨0, Nat.zero_le _, fun _ => 1, fun _ => 0, ⟨by simp, by simp, by simp, fun v => ?_, ?_⟩,
      .inl (by simp)⟩
    · have h2 : usedPairs (fun _ => (1 : Equiv.Perm (Fin n))) 0 = ∅ := by simp [usedPairs]
      simp [h2]
    · simp

end MathlibExt.GraphTheory.HamiltonCyclePacking
