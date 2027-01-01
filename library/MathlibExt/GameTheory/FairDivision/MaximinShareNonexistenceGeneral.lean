/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.Indivisible
import MathlibExt.GameTheory.FairDivision.MaximinShareNonexistence
import MathlibExt.GameTheory.FairDivision.MaximinShareProportional
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Maximin share counterexamples for arbitrarily many agents

For three agents we use the nine-good instance. For four or more, the goods lie in three
rows indexed by a cycle. Each agent has a partition into triples of equal value. A family of
common integer weights forces any allocation meeting everyone's threshold to choose one of
two such partitions. The agents disagree on the choice, and either choice leaves some agent
below threshold.
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

namespace CyclicTriples

section Weights

variable {ι γ κ : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι] [Fintype γ]

-- Give a common weight priority over all existing values. Since there is only enough of
-- it for everyone to meet its target exactly, the old lower bounds survive as well.
omit [Nonempty ι] in
private lemma prioritize (v : ι → γ → ℕ) (t : ℕ) (w : γ → ℕ) (b : ℕ)
    (hbalance : ∃ P : γ → ι, ∀ j, ∑ g ∈ bundle P j, w g = b) :
    ∃ B : ℕ, ∀ A : γ → ι,
      (∀ i, B * b + t ≤ B * (∑ g ∈ bundle A i, w g) + ∑ g ∈ bundle A i, v i g) →
      (∀ i, ∑ g ∈ bundle A i, w g = b) ∧ (∀ i, t ≤ ∑ g ∈ bundle A i, v i g) := by
  let fintypeAgents := Fintype.ofFinite ι
  let B := (∑ i, ∑ g, v i g) + 1
  refine ⟨B, fun A hA => ?_⟩
  have hle (i : ι) : b ≤ ∑ g ∈ bundle A i, w g := by
    have hsmall : (∑ g ∈ bundle A i, v i g) < B := by
      apply Nat.lt_succ_of_le
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans
        (Finset.single_le_sum (f := fun j => ∑ g, v j g) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
    by_contra! h
    have hmul := Nat.mul_le_mul_left B (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hmul
    have := hA i
    omega
  obtain ⟨P, hP⟩ := hbalance
  have hsum : (∑ _ : ι, b) = ∑ i, ∑ g ∈ bundle A i, w g := by
    calc
      _ = ∑ i, ∑ g ∈ bundle P i, w g := Finset.sum_congr rfl fun i _ => (hP i).symm
      _ = ∑ g, w g := Finset.sum_fiberwise Finset.univ P w
      _ = _ := (Finset.sum_fiberwise Finset.univ A w).symm
  have heq (i : ι) : ∑ g ∈ bundle A i, w g = b :=
    ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)).symm
  refine ⟨heq, fun i => ?_⟩
  simpa only [heq i, Nat.add_le_add_iff_left] using hA i

-- Each cutter can hit all the common targets and the individual threshold on every part.
-- Encode any finite family of these requirements by one natural-valued profile.
private lemma encode (P : ι → γ → ι) (u : ι → γ → ℕ) (a : ℕ)
    (hu : ∀ i j, ∑ g ∈ bundle (P i) j, u i g = a)
    (w : κ → γ → ℕ) (b : κ → ℕ) (hw : ∀ k i j, ∑ g ∈ bundle (P i) j, w k g = b k)
    (s : Finset κ) :
    ∃ (v : ι → γ → ℕ) (t : ℕ), (∀ i j, ∑ g ∈ bundle (P i) j, v i g = t) ∧
      ∀ A : γ → ι, (∀ i, t ≤ ∑ g ∈ bundle A i, v i g) →
        (∀ k ∈ s, ∀ i, ∑ g ∈ bundle A i, w k g = b k) ∧ (∀ i, a ≤ ∑ g ∈ bundle A i, u i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨u, a, hu, fun _ h => ⟨by simp, h⟩⟩
  | @insert k s _ ih =>
    obtain ⟨v, t, hv, hforce⟩ := ih
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨B, hB⟩ := prioritize v t (w k) (b k) ⟨P i, hw k i⟩
    refine ⟨fun j g => B * w k g + v j g, B * b k + t, ?_, fun A hA => ?_⟩
    · intro j l
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw, hv]
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hA
      obtain ⟨hk, ht⟩ := hB A hA
      obtain ⟨hs, ha⟩ := hforce A ht
      refine ⟨fun l hl => ?_, ha⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact hk
      · exact hs l hl

end Weights

variable {n : ℕ}

private def cell (r : Fin 3) (i : Fin n) : Fin (3 * n) := finProdFinEquiv (r, i)

private def grid {α : Type*} (f : Fin 3 → Fin n → α) (g : Fin (3 * n)) : α :=
  Function.uncurry f (finProdFinEquiv.symm g)

private lemma grid_cell {α : Type*} (f : Fin 3 → Fin n → α) (r : Fin 3) (i : Fin n) :
    grid f (cell r i) = f r i := by
  simp [grid, cell]

private lemma sum_triple (A : Fin (3 * n) → Fin n) (j d l r : Fin n)
    (hd : ∀ i, A (cell 0 i) = j ↔ i = d) (hl : ∀ i, A (cell 1 i) = j ↔ i = l)
    (hr : ∀ i, A (cell 2 i) = j ↔ i = r) (v : Fin (3 * n) → ℕ) :
    ∑ g ∈ bundle A j, v g = v (cell 0 d) + v (cell 1 l) + v (cell 2 r) := by
  rw [bundle, Finset.sum_filter, ← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := n)),
    Fintype.sum_prod_type]
  change (∑ s : Fin 3, ∑ i : Fin n, if A (cell s i) = j then v (cell s i) else 0) = _
  simp only [Fin.sum_univ_three, hd, hl, hr, Fintype.sum_ite_eq']

variable [NeZero n]

-- The first two agents move the second row forward, and the rest move the third.
private def cut (a : Fin n) : Fin (3 * n) → Fin n := grid fun r i =>
  if r = (if a.val < 2 then 1 else 2) then i + 1 else i

private def bonus (a : Fin n) : Fin (3 * n) → ℕ := grid fun r i =>
  if r = 0 then (i - 1).val else if r = (if a.val < 2 then 1 else 2) then n - i.val else 0

private lemma sum_cut (a j : Fin n) (v : Fin (3 * n) → ℕ) :
    ∑ g ∈ bundle (cut a) j, v g = v (cell 0 j) +
      v (cell 1 (if a.val < 2 then j - 1 else j)) +
      v (cell 2 (if a.val < 2 then j else j - 1)) := by
  apply sum_triple
  all_goals intro i; by_cases h : a.val < 2 <;> simp [cut, grid_cell, h, eq_sub_iff_add_eq]

private lemma bonus_cut (a j : Fin n) : ∑ g ∈ bundle (cut a) j, bonus a g = n := by
  rw [sum_cut]
  by_cases h : a.val < 2 <;> simp [bonus, grid_cell, h]

private lemma bonus_short (i : Fin n) (hi : i ≠ 0) : (i - 1).val + (n - i.val) < n := by
  rw [Fin.val_sub_one_of_ne_zero hi]
  have := Fin.val_ne_zero_iff.mpr hi
  omega

-- A row count, or for a given vertex the number of missing endpoints of the edge in
-- the first row, plus the number of times this vertex occurs in the two other rows.
private def weight : Fin 3 ⊕ Fin n → Fin (3 * n) → ℕ
  | .inl k => grid fun r _ => if r = k then 1 else 0
  | .inr q => grid fun r i =>
    if r = 0 then (if i = q then 0 else 1) + (if i - 1 = q then 0 else 1)
    else if i = q then 1 else 0

private def target : Fin 3 ⊕ Fin n → ℕ
  | .inl _ => 1
  | .inr _ => 2

private lemma weight_cut (k : Fin 3 ⊕ Fin n) (a j : Fin n) :
    ∑ g ∈ bundle (cut a) j, weight k g = target k := by
  rw [sum_cut]
  cases k with
  | inl r => fin_cases r <;> simp [weight, grid_cell, target]
  | inr q =>
    by_cases h : a.val < 2 <;>
      simp only [weight, grid_cell, target, h, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte] <;>
      split_ifs <;> decide

private lemma rows_bijective (A : Fin (3 * n) → Fin n)
    (hw : ∀ k j, ∑ g ∈ bundle A j, weight k g = target k) (r : Fin 3) :
    Function.Bijective (fun i => A (cell r i)) := by
  suffices h : Function.Surjective (fun i => A (cell r i)) from
    ⟨Finite.injective_iff_surjective.mpr h, h⟩
  intro j
  by_contra! h
  have hz : ∑ g ∈ bundle A j, weight (.inl r) g = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    obtain ⟨⟨s, i⟩, rfl⟩ := finProdFinEquiv.surjective g
    change weight (.inl r) (cell s i) = 0
    have hs : s ≠ r := by
      rintro rfl
      exact h i (Finset.mem_filter.mp hg).2
    simp [weight, grid_cell, hs]
  rw [hw, target] at hz
  contradiction

-- The two vertex goods paired with the edge i must be its two endpoints, in some order.
private lemma endpoints (i l r : Fin n)
    (hw : ∀ q : Fin n, weight (.inr q) (cell 0 i) + weight (.inr q) (cell 1 l) +
      weight (.inr q) (cell 2 r) = 2) :
    (l = i - 1 ∧ r = i) ∨ (r = i - 1 ∧ l = i) := by
  have ht (q : Fin n) : (if i = q then 0 else 1) + (if i - 1 = q then 0 else 1) +
      (if l = q then 1 else 0) + (if r = q then 1 else 0) = 2 := by
    simpa [weight, grid_cell] using hw q
  have hi := ht i
  have hp := ht (i - 1)
  simp only at hi hp
  have he : l = i ∨ r = i := by
    by_contra! h
    simp only [ite_eq_right h.1, ite_eq_right h.2] at hi
    split_ifs at hi <;> omega
  rcases he with hl | hr
  · right
    refine ⟨?_, hl⟩
    subst l
    by_contra h
    simp only [ite_eq_right h] at hp
    split_ifs at hp <;> omega
  · left
    refine ⟨?_, hr⟩
    subst r
    by_contra h
    simp only [ite_eq_right h] at hp
    split_ifs at hp <;> omega

-- With row owners D, L and R, the recipient of edge i gets the predecessor from L and
-- the current vertex from R. Except at the wraparound, this requires preference p.
private def fits (D L R : Fin n → Fin n) (p : Fin n → Prop) (i : Fin n) : Prop :=
  L (i - 1) = D i ∧ R i = D i ∧ (p (D i) ∨ i = 0)

private lemma orientations (A : Fin (3 * n) → Fin n)
    (hw : ∀ k j, ∑ g ∈ bundle A j, weight k g = target k)
    (hu : ∀ j, n ≤ ∑ g ∈ bundle A j, bonus j g) (i : Fin n) :
    fits (A ∘ cell 0) (A ∘ cell 1) (A ∘ cell 2) (fun a => a.val < 2) i ∨
    fits (A ∘ cell 0) (A ∘ cell 2) (A ∘ cell 1) (fun a => 2 ≤ a.val) i := by
  let j := A (cell 0 i)
  have rows := rows_bijective A hw
  obtain ⟨l, hl⟩ := (rows 1).2 j
  obtain ⟨r, hr⟩ := (rows 2).2 j
  have hs (v : Fin (3 * n) → ℕ) : ∑ g ∈ bundle A j, v g =
      v (cell 0 i) + v (cell 1 l) + v (cell 2 r) := by
    apply sum_triple
    · exact fun _ => (rows 0).1.eq_iff
    · intro x
      rw [← hl]
      exact (rows 1).1.eq_iff
    · intro x
      rw [← hr]
      exact (rows 2).1.eq_iff
  have hb := hu j
  rw [hs] at hb
  have hends := endpoints i l r fun q => (hs (weight (.inr q))).symm.trans (hw (.inr q) j)
  rcases hends with ⟨el, er⟩ | ⟨er, el⟩
  · subst l r
    left
    refine ⟨hl, hr, ?_⟩
    change j.val < 2 ∨ i = 0
    by_contra! h
    apply (bonus_short i h.2).not_ge
    simpa [bonus, grid_cell, not_lt.mpr h.1] using hb
  · subst l r
    right
    refine ⟨hr, hl, ?_⟩
    change 2 ≤ j.val ∨ i = 0
    by_contra! h
    apply (bonus_short i h.2).not_ge
    simpa [bonus, grid_cell, h.1] using hb

-- Opposite orientations on consecutive edges would give the shared vertex in row R to
-- two different agents. Thus the orientation at zero propagates all the way along the cycle.
private lemma forced (D L R : Fin n → Fin n) (p q : Fin n → Prop) (hD : Function.Bijective D)
    (h : ∀ i, fits D L R p i ∨ fits D R L q i) (h₀ : fits D L R p 0) :
    ∀ j, ¬p j → D 0 = j := by
  have hall (i : Fin n) : fits D L R p i := by
    induction i using (measure (fun k : Fin n => k.val)).wf.induction with
    | h i ih =>
      by_cases hi : i = 0
      · rwa [hi]
      have hlt : (i - 1).val < i.val := by
        rw [Fin.val_sub_one_of_ne_zero hi]
        have := Fin.val_ne_zero_iff.mpr hi
        omega
      rcases h i with hf | hb
      · exact hf
      have he := hD.1 ((ih (i - 1) hlt).2.1.symm.trans hb.1)
      exact False.elim (hlt.ne (congrArg Fin.val he))
  intro j hj
  obtain ⟨i, rfl⟩ := hD.2 j
  exact congrArg D ((hall i).2.2.resolve_left hj).symm

private lemma impossible (hn : 4 ≤ n) (A : Fin (3 * n) → Fin n)
    (hw : ∀ k j, ∑ g ∈ bundle A j, weight k g = target k)
    (hu : ∀ j, n ≤ ∑ g ∈ bundle A j, bonus j g) : False := by
  have hD := rows_bijective A hw 0
  have h := orientations A hw hu
  rcases h 0 with h₀ | h₀
  · have he := forced _ _ _ _ _ hD h h₀
    have h₂ := he ⟨2, by omega⟩ (by simp)
    have h₃ := he ⟨3, by omega⟩ (by simp)
    exact absurd (congrArg Fin.val (h₂.symm.trans h₃)) (by simp)
  · have he := forced _ _ _ _ _ hD (fun i => (h i).symm) h₀
    have h₀' := he ⟨0, by omega⟩ (by simp)
    have h₁ := he ⟨1, by omega⟩ (by simp)
    exact absurd (congrArg Fin.val (h₀'.symm.trans h₁)) (by simp)

private lemma counterexample (hn : 4 ≤ n) :
    ∃ v : Fin n → Fin (3 * n) → ℝ, (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin (3 * n) → Fin n, ∃ i, value v A i < maximinShare v i := by
  obtain ⟨v, t, hv, hforce⟩ := encode cut bonus n bonus_cut weight target weight_cut Finset.univ
  let u : Fin n → Fin (3 * n) → ℝ := fun i g => v i g
  refine ⟨u, fun i g => Nat.cast_nonneg _, fun A => ?_⟩
  by_contra! hA
  have hle (i : Fin n) : t ≤ ∑ g ∈ bundle A i, v i g := by
    obtain ⟨j, hj⟩ := exists_le_maximinShare u i (cut i)
    have h := hj.trans (hA i)
    simp only [value, bundleValue, u, ← Nat.cast_sum, hv] at h
    exact_mod_cast h
  obtain ⟨hw, hu⟩ := hforce A hle
  exact impossible hn A (fun k => hw k (Finset.mem_univ k)) hu

end CyclicTriples

/-- **No maximin share allocation for any number of agents from three on.** For every $n \ge 3$
there are $m \le 3n + 4$ goods and nonnegative additive valuations of $n$ agents, valuing each set
$S$ of goods at $v_i(S) = \sum_{g \in S} v_i(g)$, for which every allocation of the goods gives
some agent $i$ less than her maximin share $\mu_i$: the maximum, over all allocations, of the
smallest value $v_i(S)$ of a bundle $S$ of the allocation.

Source: D. Kurokawa, A. D. Procaccia and J. Wang, *Fair enough: Guaranteeing approximate maximin
shares*, Journal of the ACM 65(2) (2018), Article 8, Section 1.1, Theorem 2.1, proved in Section 2
(the authors' copy of the published article, the version read). -/
theorem exists_no_maximinShare_allocation (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∃ m ≤ 3 * n + 4, ∃ v : Fin n → Fin m → ℝ, (∀ i g, 0 ≤ v i g) ∧
      ∀ A : Fin m → Fin n, ∃ i, value v A i < maximinShare v i := by
  rcases hn.eq_or_lt with h | h
  · subst n
    exact ⟨9, by decide, nineGoodsValuation, maximinShare_allocation_not_exists_nineGoods.1,
      maximinShare_allocation_not_exists_nineGoods.2.2.2⟩
  · exact ⟨3 * n, by omega, CyclicTriples.counterexample h⟩

end MathlibExt.GameTheory.FairDivision.Indivisible
