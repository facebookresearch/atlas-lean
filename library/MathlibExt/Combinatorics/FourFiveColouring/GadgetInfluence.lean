/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.MarkedTriangleDegrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith

/-!
# Coordinate influences of the two marked-triangle degree counts

For an ordinary graph edge, only changes at its endpoints have a quadratic-size influence.
For a vertex-colour root, the row and column of the root have this larger influence, but the
root itself has no influence on its fixed-root probe.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleDegrees

open Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

private theorem sum_change {ι : Type*} {S : Finset ι} {f g b : ι → ℝ}
    (h : ∀ i ∈ S, |f i - g i| ≤ b i) : |∑ i ∈ S, f i - ∑ i ∈ S, g i| ≤ ∑ i ∈ S, b i := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private theorem pattern_agree {E : Type*} [DecidableEq E] (S : Finset E) (z : E)
    (ω ω' : E → Bool) (h : ∀ l ∈ insert z S, ω l = ω' l) : pattern S z ω = pattern S z ω' := by
  classical
  have hc {T : Finset E} (hT : T ⊆ insert z S) : ω ∈ containsEvent T ↔ ω' ∈ containsEvent T :=
    forall_congr' fun l => forall_congr' fun hl => by rw [h l (hT hl)]
  simp only [pattern, Set.indicator_apply, Set.mem_sdiff, Pi.one_apply,
    hc (subset_insert z S), hc (Subset.rfl : insert z S ⊆ insert z S)]

private theorem entry_change {V C : Type*} [DecidableEq V] [DecidableEq C]
    (T : Finset V) (a : V) (ha : a ∈ T) (i j : C) (o : V × C) (ω : V × C → Bool) (b : Bool) :
    |pattern (keptCopies T a i j) (a,j) (Function.update ω o b) -
      pattern (keptCopies T a i j) (a,j) ω| ≤
      if o.1 ∈ T ∧ (o.2 = i ∨ o.2 = j) then 1 else 0 := by
  classical
  split
  · unfold pattern
    simp only [Set.indicator_apply, Pi.one_apply]
    split <;> split <;> norm_num
  · rename_i h
    rw [pattern_agree (ω' := ω), sub_self, abs_zero]
    intro l hl
    apply Function.update_of_ne
    rintro rfl
    apply h
    rcases mem_insert.mp hl with hz | hk
    · exact hz ▸ ⟨ha, Or.inr rfl⟩
    · rcases mem_union.mp hk with hp | hp
      · obtain ⟨hv, hi⟩ := mem_product.mp hp
        exact ⟨hv, Or.inl (mem_singleton.mp hi)⟩
      · obtain ⟨hv, hj⟩ := mem_product.mp hp
        exact ⟨(mem_erase.mp hv).2, Or.inr (mem_singleton.mp hj)⟩

private theorem rooted_palette {C : Type*} [Fintype C] [DecidableEq C] (h i : C) :
    (∑ j ∈ univ.erase i, if h = i ∨ h = j then (1 : ℝ) else 0) ≤
      if h = i then (Fintype.card C : ℝ) else 1 := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => by split <;> norm_num)).trans ?_
  by_cases hi : h = i <;> simp [hi]

private theorem total_palette {C : Type*} [Fintype C] [DecidableEq C] (h : C) :
    (∑ i, ∑ j ∈ univ.erase i, if h = i ∨ h = j then (1 : ℝ) else 0) ≤ 2 * Fintype.card C := by
  refine (sum_le_sum fun i _ => rooted_palette h i).trans ?_
  calc
    _ ≤ ∑ i : C, ((if h = i then (Fintype.card C : ℝ) else 0) + 1) := by
      refine sum_le_sum fun i _ => ?_
      split <;> simp_all
    _ = _ := by simp [sum_add_distrib]; ring

private theorem sum_change_const {ι : Type*} {S : Finset ι} {f g : ι → ℝ} {b : ℝ}
    (h : ∀ i ∈ S, |f i - g i| ≤ b) : |∑ i ∈ S, f i - ∑ i ∈ S, g i| ≤ S.card * b :=
  (sum_change h).trans_eq (by simp)

/- A coordinate outside a graph edge has influence at most `6k` on its degree; one at an
endpoint has influence at most `6kn`, for `n` vertices and `k` colours. -/
private theorem edgeDegree_change {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C]
    (B : Finset V) (hB : B.card = 2) (o : V × C) (ω : V × C → Bool) (b : Bool) :
    |edgeDegree B (Function.update ω o b) - edgeDegree B ω| ≤
      (if o.1 ∈ B then (Fintype.card V : ℝ) else 1) * (6 * Fintype.card C) := by
  classical
  let N : ℝ := Fintype.card V
  let L : ℝ := Fintype.card C
  let M := (univ : Finset V) \ B
  unfold edgeDegree
  calc
    _ ≤ ∑ w ∈ M, if o.1 ∈ insert w B then 6 * L else 0 := by
      refine sum_change fun w hw => ?_
      have hT : (insert w B).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp hw).2, hB]
      have hp (a : V) (ha : a ∈ insert w B) := sum_change (S := (univ : Finset C))
        (fun i _ => sum_change (S := univ.erase i) fun j _ => entry_change _ a ha i j o ω b)
      by_cases ho : o.1 ∈ insert w B
      · rw [ite_eq_left ho]
        have h := sum_change_const (S := insert w B) fun a ha =>
          (hp a ha).trans (by simpa only [ho, true_and] using total_palette o.2)
        exact h.trans_eq (by rw [hT]; dsimp [L]; ring)
      · rw [ite_eq_right ho]
        have h := sum_change_const (S := insert w B) fun a ha => hp a ha
        simpa [ho] using h
    _ ≤ _ := by
      by_cases ho : o.1 ∈ B
      · have hm : (M.card : ℝ) ≤ Fintype.card V := by exact_mod_cast M.card_le_univ
        simpa [ho, L] using mul_le_mul_of_nonneg_right hm (show 0 ≤ 6 * L by dsimp [L]; positivity)
      · simp only [mem_insert, ho, or_false, sum_ite_eq, ite_false, one_mul]
        split <;> first | rfl | positivity

private theorem pairs_through {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (v : V) :
    ((S.powersetCard 2).filter (fun U => v ∈ U)).card ≤ Fintype.card V := by
  classical
  calc
    _ ≤ ((univ : Finset V).powersetCard 1).card := by
      apply card_le_card_of_injOn (fun U => U.erase v)
      · intro U hU
        obtain ⟨hU, hv⟩ := mem_filter.mp hU
        exact mem_powersetCard.mpr ⟨subset_univ _, by rw [card_erase_of_mem hv,
          (mem_powersetCard.mp hU).2]⟩
      · intro U hU W hW heq
        have hvU := (mem_filter.mp hU).2
        have hvW := (mem_filter.mp hW).2
        simpa [insert_erase hvU, insert_erase hvW] using congrArg (insert v) heq
    _ = _ := by simp

private theorem add_change {A B C D x y : ℝ} (h₁ : |A - B| ≤ x) (h₂ : |C - D| ≤ y) :
    |(A + C) - (B + D)| ≤ x + y := by
  rw [show A + C - (B + D) = (A - B) + (C - D) by abel]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

private theorem copy_raw_change {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (x : V) (i : C) (o : V × C) (ω : V × C → Bool) (b : Bool) :
    |copyDegree x i (Function.update ω o b) - copyDegree x i ω| ≤
      (if o.1 = x then (Fintype.card V : ℝ) ^ 2 else Fintype.card V) *
        (5 * (if o.2 = i then (Fintype.card C : ℝ) else 1)) := by
  classical
  let S := (univ.erase x).powersetCard 2
  let L : ℝ := if o.2 = i then (Fintype.card C : ℝ) else 1
  have hL : 0 ≤ L := by dsimp [L]; split <;> positivity
  unfold copyDegree
  calc
    _ ≤ ∑ U ∈ S, if o.1 ∈ insert x U then 5 * L else 0 := by
      refine sum_change fun U hU => ?_
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
      have hx : x ∉ U := fun h => notMem_erase x univ (hsub h)
      have hT : (insert x U).card = 3 := by rw [card_insert_of_notMem hx, hcard]
      have bound (j : C) := add_change
        (sum_change_const (S := insert x U) fun a ha => entry_change _ a ha i j o ω b)
        (sum_change_const (S := U) fun a ha =>
          entry_change (insert x U) a (mem_insert_of_mem ha) j i o ω b)
      have h := sum_change (S := univ.erase i) fun j _ => bound j
      simp only [hT, hcard, Nat.cast_ofNat] at h
      by_cases hv : o.1 ∈ insert x U
      · simp only [hv, true_and] at h
        rw [ite_eq_left hv]
        calc
          _ ≤ _ := h
          _ = 5 * ∑ j ∈ univ.erase i, (if o.2 = i ∨ o.2 = j then (1 : ℝ) else 0) := by
            rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            by_cases h₁ : o.2 = i <;> by_cases h₂ : o.2 = j <;> norm_num [h₁, h₂]
          _ ≤ _ := mul_le_mul_of_nonneg_left (rooted_palette o.2 i) (by norm_num)
      · simpa [hv] using h
    _ ≤ _ := by
      by_cases hv : o.1 = x
      · have hc : (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
          have h := (Nat.choose_le_pow (univ.erase x).card 2).trans
            (Nat.pow_le_pow_left (univ.erase x).card_le_univ 2)
          exact_mod_cast (card_powersetCard 2 _).le.trans h
        simpa [hv, L] using mul_le_mul_of_nonneg_right hc (mul_nonneg (by norm_num : 0 ≤ (5:ℝ)) hL)
      · simp only [mem_insert, hv, false_or, ite_false, ← sum_filter, sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) hL)
        exact_mod_cast pairs_through (univ.erase x) o.1

/-- **Single-cell degree change budget.** For a set $S$ of exceptional retention cells, assign the
change budget $6n^2$ to cells of $S$ and $6n$ to all others.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def changeBudget {E : Type*} [DecidableEq E] (n : ℕ) (S : Finset E)
    (o : E) : NNReal := if o ∈ S then 6 * (n : NNReal) ^ 2 else 6 * n

/-- **Changing one cell in a graph-edge probe.** On $n$ vertices with at most $n$ colours,
changing one retention bit changes the probe for a two-element edge $B$ by at most $6n^2$ if the
cell vertex lies in $B$, and by at most $6n$ otherwise.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem edge_budget {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (hB : B.card = 2) (hk : Fintype.card C ≤ Fintype.card V)
    (o : V × C) (ω : V × C → Bool) (b : Bool) :
    |edgeDegree B (Function.update ω o b) - edgeDegree B ω| ≤
      (changeBudget (Fintype.card V) (B ×ˢ univ) o : ℝ) := by
  refine (edgeDegree_change B hB o ω b).trans ?_
  have h : (Fintype.card C : ℝ) ≤ Fintype.card V := by exact_mod_cast hk
  by_cases ho : o.1 ∈ B <;> simp [changeBudget, ho] <;> nlinarith [Nat.cast_nonneg (α := ℝ)
    (Fintype.card V), mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- **Changing one cell in a forced-copy probe.** For at most $n$ colours on $n$ vertices,
changing one bit changes the probe at $(x,i)$ by at most $6n^2$ if the changed cell shares vertex
$x$ or colour $i$, and by at most $6n$ otherwise.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem copy_budget {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (x : V) (i : C) (hk : Fintype.card C ≤ Fintype.card V) (o : V × C) (ω : V × C → Bool)
    (b : Bool) : |copyProbe x i (Function.update ω o b) - copyProbe x i ω| ≤
      (changeBudget (Fintype.card V) (({x} ×ˢ univ) ∪ (univ ×ˢ {i})) o : ℝ) := by
  by_cases ho : o = (x,i)
  · subst o
    simp [copyProbe, Function.update_idem]
  unfold copyProbe
  rw [Function.update_comm ho]
  refine (copy_raw_change x i o (Function.update ω (x,i) true) b).trans ?_
  have h : (Fintype.card C : ℝ) ≤ Fintype.card V := by exact_mod_cast hk
  have hmul := mul_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
  simp only [changeBudget, mem_union, mem_product, mem_singleton, mem_univ, true_and, and_true]
  by_cases hx : o.1 = x <;> by_cases hi : o.2 = i
  · exact (ho (Prod.ext hx hi)).elim
  all_goals
    simp [hx, hi]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

/-- **Squared budget for degree concentration.** Suppose $n>0$, the cell space has at most $n^2$
elements, and at most $2n$ cells are exceptional. The sum of squared one-cell change budgets is at
most $108n^5$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem sum_sq_budget {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ} (hn : 0 < n)
    (hE : Fintype.card E ≤ n ^ 2) (S : Finset E) (hS : S.card ≤ 2 * n) :
    ∑ o : E, (changeBudget n S o : ℝ) ^ 2 ≤ 108 * (n : ℝ) ^ 5 := by
  classical
  have hs : (S.card : ℝ) ≤ 2 * n := by exact_mod_cast hS
  have hu : (Fintype.card E : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hE
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    _ ≤ ∑ o : E, ((if o ∈ S then 36 * (n : ℝ) ^ 4 else 0) + 36 * (n : ℝ) ^ 2) := by
      refine sum_le_sum fun o _ => ?_
      by_cases ho : o ∈ S <;> simp [changeBudget, ho] <;> nlinarith [sq_nonneg (n : ℝ)]
    _ = (S.card : ℝ) * (36 * (n : ℝ) ^ 4) + Fintype.card E * (36 * (n : ℝ) ^ 2) := by
      simp [sum_add_distrib]
    _ ≤ (2 * (n : ℝ)) * (36 * (n : ℝ) ^ 4) + (n : ℝ) ^ 2 * (36 * (n : ℝ) ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_right hs (by positivity))
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ ≤ _ := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4)]

end MarkedTriangleDegrees

attribute [inherit_doc MarkedTriangleDegrees.changeBudget] MarkedTriangleDegrees.changeBudget.eq_1

end FourFiveColouring
