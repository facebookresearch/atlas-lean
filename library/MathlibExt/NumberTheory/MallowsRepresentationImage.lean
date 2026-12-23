/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.NumberTheory.MallowsRepresentation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# The image of the Mallows representation

The Mallows representations of irrational numbers in `(0, 1)` are exactly the words over
`{L, M, R}` that have neither a constant `L` tail nor a constant `R` tail.

## References

* [T. Hida, *The Mallows Representation of the Irrational Numbers*
  (Proposition 4)][hida2025mallows]
-/

namespace MetaMathlibExt

namespace MallowsRepresentationImage

noncomputable section

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

private abbrev left (I : Gap) := natPairToReal I.1
private abbrev right (I : Gap) := natPairToReal I.2

-- The endpoints are Farey neighbors, irrespective of the parity used for insertion.
private def Neighbors (I : Gap) : Prop :=
  0 < I.1.2 ∧ 0 < I.2.2 ∧ I.2.1 * I.1.2 = I.1.1 * I.2.2 + 1

private lemma neighbors_child {I : Gap} (h : Neighbors I) (b : MallowsLetter) :
    Neighbors (mallowsChild I b) := by
  obtain ⟨hl, hr, hd⟩ := h
  cases b <;> simp only [mallowsChild, mallowsInsert] <;> split <;>
    exact ⟨by dsimp; omega, by dsimp; omega, by dsimp; nlinarith only [hd]⟩

private lemma lt_of_neighbors {I : Gap} (h : Neighbors I) : left I < right I := by
  obtain ⟨hl, hr, hd⟩ := h
  apply (div_lt_div_iff₀ (by exact_mod_cast hl) (by exact_mod_cast hr)).2
  exact_mod_cast (show I.1.1 * I.2.2 < I.2.1 * I.1.2 by omega)

private def gap (x : ℕ → MallowsLetter) (n : ℕ) : Gap :=
  mallowsNode (List.ofFn fun i : Fin n => x i.val)

private lemma gap_succ (x : ℕ → MallowsLetter) (n : ℕ) :
    gap x (n + 1) = mallowsChild (gap x n) (x n) := by
  simp only [gap, mallowsNode, List.ofFn_succ_last, List.foldl_append]
  rfl

private lemma neighbors_gap (x : ℕ → MallowsLetter) (n : ℕ) : Neighbors (gap x n) := by
  induction n with
  | zero => exact ⟨Nat.zero_lt_one, Nat.zero_lt_one, rfl⟩
  | succ n ih => rw [gap_succ]; exact neighbors_child ih _

private lemma den_growth (x : ℕ → MallowsLetter) (n : ℕ) :
    n + 2 ≤ (gap x n).1.2 + (gap x n).2.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ⟨hl, hr, _⟩ := neighbors_gap x n
    rw [gap_succ]
    cases x n <;> simp only [mallowsChild, mallowsInsert] <;> split <;> dsimp <;> omega

-- An interior rational has denominator at least the sum of the two endpoint denominators:
-- the cross products measuring its distance from the two endpoints are positive integers.
private lemma den_le_of_mem {I : Gap} (h : Neighbors I) (q : ℚ)
    (h₁ : left I < q) (h₂ : (q : ℝ) < right I) : I.1.2 + I.2.2 ≤ q.den := by
  obtain ⟨hl, hr, hd⟩ := h
  have hq : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  rw [left, natPairToReal, Rat.cast_def, div_lt_div_iff₀ (by exact_mod_cast hl) hq] at h₁
  rw [right, natPairToReal, Rat.cast_def, div_lt_div_iff₀ hq (by exact_mod_cast hr)] at h₂
  have ha : (I.1.1 : ℤ) * q.den < q.num * I.1.2 := by exact_mod_cast h₁
  have hb : q.num * I.2.2 < (I.2.1 : ℤ) * q.den := by exact_mod_cast h₂
  have det : (I.2.1 : ℤ) * I.1.2 = I.1.1 * (I.2.2 : ℤ) + 1 := by exact_mod_cast hd
  have hsum : (I.1.2 : ℤ) + I.2.2 ≤ q.den := by
    nlinarith only [mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt ha) (Int.natCast_nonneg I.2.2),
      mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt hb) (Int.natCast_nonneg I.1.2),
      congrArg (fun z : ℤ => z * q.den) det]
  exact_mod_cast hsum

private lemma not_mem_deep_gap (x : ℕ → MallowsLetter) (q : ℚ) {n : ℕ} (hn : q.den ≤ n) :
    (q : ℝ) ∉ Set.Ioo (left (gap x n)) (right (gap x n)) := by
  intro h
  have := den_le_of_mem (neighbors_gap x n) q h.1 h.2
  have := den_growth x n
  omega

private lemma cuts {I : Gap} (h : Neighbors I) :
    left I < left (mallowsInsert I.1 I.2) ∧
      left (mallowsInsert I.1 I.2) < right (mallowsInsert I.1 I.2) ∧
      right (mallowsInsert I.1 I.2) < right I :=
  ⟨lt_of_neighbors (neighbors_child h .L), lt_of_neighbors (neighbors_child h .M),
    lt_of_neighbors (neighbors_child h .R)⟩

-- Exactly L keeps the lower endpoint fixed, and exactly R keeps the upper endpoint fixed.
private lemma step (x : ℕ → MallowsLetter) (n : ℕ) :
    left (gap x n) ≤ left (gap x (n + 1)) ∧ right (gap x (n + 1)) ≤ right (gap x n) ∧
      (left (gap x (n + 1)) = left (gap x n) ↔ x n = .L) ∧
      (right (gap x (n + 1)) = right (gap x n) ↔ x n = .R) := by
  obtain ⟨ha, hm, hb⟩ := cuts (neighbors_gap x n)
  rw [gap_succ]
  cases x n <;> simp only [mallowsChild, left, right, reduceCtorEq] at * <;> grind

private lemma chosen_child_mem {α : ℝ} {I : Gap} (h : α ∈ Set.Icc (left I) (right I)) :
    α ∈ Set.Icc (left (mallowsChild I (mallowsChoose α I)))
      (right (mallowsChild I (mallowsChoose α I))) := by
  unfold mallowsChoose
  split
  · exact ⟨h.1, le_of_lt ‹_›⟩
  · split
    · exact ⟨le_of_not_gt ‹_›, le_of_lt ‹_›⟩
    · exact ⟨le_of_not_gt ‹_›, h.2⟩

private lemma rep_mem {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hi : Irrational α) (n : ℕ) :
    α ∈ Set.Ioo (left (gap (mallowsRep α) n)) (right (gap (mallowsRep α) n)) := by
  have eq_interval (k : ℕ) : gap (mallowsRep α) k = mallowsInterval α k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [gap_succ, ih]; rfl
  have mem (k : ℕ) : α ∈ Set.Icc (left (mallowsInterval α k)) (right (mallowsInterval α k)) := by
    induction k with
    | zero => simpa [mallowsInterval, left, right, natPairToReal] using And.intro hα.1.le hα.2.le
    | succ k ih => exact chosen_child_mem ih
  have ne (p : ℕ × ℕ) : α ≠ natPairToReal p := by
    simpa [natPairToReal] using hi.ne_rational p.1 p.2
  rw [eq_interval]
  exact ⟨(mem n).1.lt_of_ne (ne _).symm, (mem n).2.lt_of_ne (ne _)⟩

private lemma eq_on_tail {f : ℕ → ℝ} {N : ℕ} (h : ∀ n ≥ N, f (n + 1) = f n) (k : ℕ) :
    f (N + k) = f N := by
  induction k with
  | zero => rfl
  | succ k ih => exact (h (N + k) (by omega)).trans ih

private lemma no_constant_tails {x : ℕ → MallowsLetter} {α : ℝ}
    (h : ∀ n, α ∈ Set.Ioo (left (gap x n)) (right (gap x n))) :
    (¬ ∃ N, ∀ n ≥ N, x n = .L) ∧ ¬ ∃ N, ∀ n ≥ N, x n = .R := by
  constructor <;> rintro ⟨N, hN⟩
  · obtain ⟨q, hl, hr⟩ := exists_rat_btwn (h N).1
    have fixed := eq_on_tail (f := fun n => left (gap x n))
      (fun n hn => (step x n).2.2.1.mpr (hN n hn)) q.den
    exact not_mem_deep_gap x q (n := N + q.den) (by omega)
      ⟨fixed.trans_lt hl, hr.trans (h _).2⟩
  · obtain ⟨q, hl, hr⟩ := exists_rat_btwn (h N).2
    have fixed := eq_on_tail (f := fun n => right (gap x n))
      (fun n hn => (step x n).2.2.2.mpr (hN n hn)) q.den
    exact not_mem_deep_gap x q (n := N + q.den) (by omega)
      ⟨(h _).1.trans hl, hr.trans_eq fixed.symm⟩

-- Completeness gives a point between all the lower and upper endpoints. Attaining any
-- endpoint would keep that endpoint fixed at every subsequent step.
private lemma exists_in_gaps (x : ℕ → MallowsLetter) (hl : ¬ ∃ N, ∀ n ≥ N, x n = .L)
    (hr : ¬ ∃ N, ∀ n ≥ N, x n = .R) :
    ∃ α, ∀ n, α ∈ Set.Ioo (left (gap x n)) (right (gap x n)) := by
  let l n := left (gap x n)
  let u n := right (gap x n)
  have hL : Monotone l := monotone_nat_of_le_succ fun n => (step x n).1
  have hU : Antitone u := antitone_nat_of_succ_le fun n => (step x n).2.1
  obtain ⟨α, hlo, hup⟩ := exists_between_of_forall_le (Set.range_nonempty l)
    (Set.range_nonempty u) (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact (hL (le_max_left i j)).trans ((lt_of_neighbors (neighbors_gap x (max i j))).le.trans
        (hU (le_max_right i j))))
  have lo (n : ℕ) : l n ≤ α := hlo (Set.mem_range_self n)
  have hi (n : ℕ) : α ≤ u n := hup (Set.mem_range_self n)
  refine ⟨α, fun n => ⟨(lo n).lt_of_ne fun he => hl ⟨n, fun k hk => ?_⟩,
    (hi n).lt_of_ne fun he => hr ⟨n, fun k hk => ?_⟩⟩⟩
  · obtain ⟨hstep, _, hfixed, _⟩ := step x k
    apply hfixed.mp
    exact le_antisymm ((lo _).trans (he.ge.trans (hL hk))) hstep
  · obtain ⟨_, hstep, _, hfixed⟩ := step x k
    apply hfixed.mp
    exact le_antisymm hstep ((hU hk).trans (he.ge.trans (hi _)))

private lemma rep_of_mem {x : ℕ → MallowsLetter} {α : ℝ}
    (h : ∀ n, α ∈ Set.Ioo (left (gap x n)) (right (gap x n))) : mallowsRep α = x := by
  have choice (n : ℕ) : mallowsChoose α (gap x n) = x n := by
    have hc := h (n + 1)
    rw [gap_succ] at hc
    generalize x n = b at hc ⊢
    cases b with
    | L => exact ite_eq_left hc.2
    | M => exact (ite_eq_right hc.1.not_gt).trans (ite_eq_left hc.2)
    | R =>
      have hp := (cuts (neighbors_gap x n)).2.1.trans hc.1
      exact (ite_eq_right hp.not_gt).trans (ite_eq_right hc.1.not_gt)
  have follows (n : ℕ) : mallowsInterval α n = gap x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [mallowsInterval, ih, choice, gap_succ]
  exact funext fun n => by rw [mallowsRep, follows, choice]

end

end MallowsRepresentationImage

open MallowsRepresentationImage in
/-- **Characterization of Mallows representations.** A sequence over $\{L, M, R\}$ is the Mallows
representation $M(\alpha)$ of some irrational $\alpha \in (0, 1)$ if and only if it is neither
eventually constantly $L$ nor eventually constantly $R$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 4 (`integers-2025-A78-prop-4`). -/
public theorem image_mallowsRep :
    (fun α => mallowsRep α) '' {α : ℝ | α ∈ Set.Ioo 0 1 ∧ Irrational α} =
      {x | (¬ ∃ i₀, ∀ i, i₀ ≤ i → x i = .L) ∧ ¬ ∃ i₀, ∀ i, i₀ ≤ i → x i = .R} := by
  ext x
  constructor
  · rintro ⟨α, ⟨hα, hi⟩, rfl⟩
    exact no_constant_tails (rep_mem hα hi)
  · rintro ⟨hl, hr⟩
    obtain ⟨α, h⟩ := exists_in_gaps x hl hr
    refine ⟨α, ⟨?_, ?_⟩, rep_of_mem h⟩
    · simpa [gap, mallowsNode, left, right, natPairToReal] using h 0
    · rintro ⟨q, rfl⟩
      exact not_mem_deep_gap x q le_rfl (h q.den)

end MetaMathlibExt
