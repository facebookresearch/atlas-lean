/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.HegselmannKrause
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith

/-!
# Order and separation in one-dimensional Hegselmann–Krause dynamics

`OpinionOrder.bridge` identifies the scalar means with the one-dimensional model.
`OpinionOrder.order` compares two such means even when their neighborhoods have different
sizes. `OpinionOrder.trajectory` gives nested convex hulls, order preservation and the
independent evolution of two groups whose hulls are more than a confidence radius apart.
-/

@[expose] public noncomputable section

namespace OpinionOrder

open Finset WantedExt.Dynamics.HegselmannKrause MathlibExt.Probability.Networks

variable {n : ℕ} {ε : ℝ}

/-- All agents within distance `ε` of the scalar opinion of `i`, including both endpoints
of the window and `i` itself when `ε ≥ 0`. The set is empty for negative `ε`. -/
def near (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => |x j - x i| ≤ ε

/-- Simultaneously replace each opinion by the arithmetic mean in its old closed window.
`Finset.expect` gives zero for an empty window. -/
def step (ε : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ := (near ε x i).expect x

/-- The convex hull in the real line of the opinions of agents in `S`. -/
def hull (x : Fin n → ℝ) (S : Finset (Fin n)) : Set ℝ := convexHull ℝ (x '' (S : Set (Fin n)))

/-- In dimension one the confidence neighbors are exactly the scalar window, and the
DeGroot update with `confidenceWeights` is its arithmetic mean. This uses
`degrootOpinion_succ` and `degrootOpinion_zero` and includes the empty-window convention. -/
theorem bridge (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 1)) (i : Fin n) :
    confidenceNeighbors ε x i = near ε (fun j => x j 0) i ∧
      degrootOpinion (confidenceWeights ε x) (fun j => x j 0) 1 i = step ε (fun j => x j 0) i := by
  have e : confidenceNeighbors ε x i = near ε (fun j => x j 0) i := by
    ext j
    simp [confidenceNeighbors, near, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  refine ⟨e, ?_⟩
  rw [degrootOpinion_succ 0, degrootOpinion_zero, step, ← e, expect_eq_sum_div_card,
    div_eq_inv_mul, Finset.mul_sum]
  change (∑ j, confidenceWeights ε x i j * x j 0) = _
  simp [confidenceWeights, ite_mul]

private lemma avg {C : Set ℝ} (hc : Convex ℝ C) (hε : 0 < ε) (x : Fin n → ℝ) (i : Fin n)
    (h : ∀ j ∈ near ε x i, x j ∈ C) : step ε x i ∈ C := by
  have hi : i ∈ near ε x i := by simp [near, hε.le]
  have hp : 0 < ((near ε x i).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  have hm := hc.centerMass_mem (t := near ε x i) (w := fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) (by simpa using hp) h
  simpa [centerMass, step, expect_eq_sum_div_card, div_eq_inv_mul] using hm

/-- A synchronous step with a positive confidence radius preserves weak order on the real
line: if `x i ≤ x j`, the mean in the closed window of `i` is at most that of `j`. -/
theorem order (hε : 0 < ε) (x : Fin n → ℝ) (i j : Fin n) (h : x i ≤ x j) :
    step ε x i ≤ step ε x j := by
  let A := near ε x i
  let B := near ε x j
  have ha : A.Nonempty := ⟨i, by simp [A, near, hε.le]⟩
  have hb : B.Nonempty := ⟨j, by simp [B, near, hε.le]⟩
  -- A reversed pair must be in both windows.
  have shared (a b) (ha' : a ∈ A) (hb' : b ∈ B) (lt : x b < x a) : a ∈ B ∧ b ∈ A := by
    have ea := abs_le.mp (mem_filter.mp ha').2
    have eb := abs_le.mp (mem_filter.mp hb').2
    constructor <;> apply mem_filter.mpr <;> refine ⟨mem_univ _, abs_le.mpr ?_⟩ <;>
      constructor <;> linarith
  have left (a) (ha' : a ∈ A \ B) : x a ≤ step ε x j := by
    obtain ⟨haA, haB⟩ := mem_sdiff.mp ha'
    exact le_expect hb fun b hb' => le_of_not_gt fun lt => haB (shared a b haA hb' lt).1
  have right (b) (hb' : b ∈ B \ A) : step ε x i ≤ x b := by
    obtain ⟨hbB, hbA⟩ := mem_sdiff.mp hb'
    exact expect_le ha fun a ha' => le_of_not_gt fun lt => hbA (shared a b ha' hbB lt).2
  by_contra! bad
  -- Subtract the right mean and cancel the overlap without dividing by its cardinality.
  let w (a) := x a - step ε x j
  have cmp : ∑ a ∈ A, w a ≤ ∑ b ∈ B, w b := by
    rw [← sum_inter_add_sum_sdiff A B, ← sum_inter_add_sum_sdiff B A, inter_comm B A]
    exact add_le_add le_rfl (le_trans (sum_nonpos fun a h => sub_nonpos.mpr (left a h))
      (sum_nonneg fun b h => sub_nonneg.mpr (bad.le.trans (right b h))))
  have ma : (A.card : ℝ) * step ε x i = ∑ a ∈ A, x a := card_mul_expect A x
  have mb : (B.card : ℝ) * step ε x j = ∑ b ∈ B, x b := card_mul_expect B x
  simp only [w, sum_sub_distrib, sum_const, nsmul_eq_mul, ← ma, ← mb, sub_self] at cmp
  exact (mul_lt_mul_of_pos_left bad (by exact_mod_cast ha.card_pos : 0 < (A.card : ℝ))).not_ge
    (sub_nonpos.mp cmp)

/-- Keeping both parts in their respective hulls at time `t` excludes every cross-edge. -/
private lemma separated (hε : 0 < ε) {x : ℕ → Fin n → ℝ} (upd : ∀ t, x (t + 1) = step ε (x t))
    (t : ℕ) (S : Finset (Fin n))
    (gap : ∀ a ∈ hull (x t) S, ∀ b ∈ hull (x t) Sᶜ, ε < |a - b|) (s : ℕ) (hs : t ≤ s) :
    ∀ A : Finset (Fin n), A = S ∨ A = Sᶜ → ∀ i ∈ A, near ε (x s) i ⊆ A := by
  let inside (u : ℕ) := ∀ A : Finset (Fin n), A = S ∨ A = Sᶜ → ∀ i ∈ A, x u i ∈ hull (x t) A
  have closed (u) (hu : inside u) :
      ∀ A : Finset (Fin n), A = S ∨ A = Sᶜ → ∀ i ∈ A, near ε (x u) i ⊆ A := by
    intro A hA i hi j hj
    have hji := (mem_filter.mp hj).2
    rcases hA with rfl | rfl
    · by_contra hjs
      have hsep := gap _ (hu _ (.inl rfl) i hi) _ (hu _ (.inr rfl) j (mem_compl.mpr hjs))
      rw [abs_sub_comm] at hsep
      exact hsep.not_ge hji
    · exact mem_compl.mpr fun hjs =>
        (gap _ (hu _ (.inl rfl) j hjs) _ (hu _ (.inr rfl) i hi)).not_ge hji
  apply closed
  induction s, hs using Nat.le_induction with
  | base => exact fun _ _ i hi => subset_convexHull _ _ ⟨i, hi, rfl⟩
  | succ u _ ih =>
    intro A hA i hi
    rw [upd]
    exact avg (convex_convexHull _ _) hε _ i fun j hj => ih A hA j (closed u ih A hA i hi hj)

/-- **Order and convex hulls for synchronous Hegselmann–Krause dynamics.** For `n ≥ 1`
agents with arbitrary initial opinions on the real line and radius `ε > 0`, let `x` be the
single coordinate of `hegselmann_krause_opinion`. Each step simultaneously averages all old
opinions within distance at most `ε` of each agent's own, including the agent itself.

At every step the convex hull of the opinions is contained in the previous hull. Any weak
ordering of two agents at any time persists at all later times. If the distance between the
hulls of a group `S` and its complement at time `t` strictly exceeds `ε`, then from `t` on
neither group has a neighbor in the other. Each agent's next opinion is the mean computed
using its own group alone. Distance is the infimum of the absolute differences across the
two hulls. An empty part cannot satisfy the strict gap since the real infimum of the empty
set is zero by convention.

Source: J. Lorenz, *A stabilization theorem for dynamics of continuous opinions*, Physica A
355 (2005), no. 1, 217–223, https://doi.org/10.1016/j.physa.2005.02.086,
Section 2 (not read; unverified).

Source: V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, *On Krause's multi-agent
consensus model with state-dependent connectivity*, IEEE Transactions on Automatic Control
54 (2009), no. 11, 2586–2597, https://doi.org/10.1109/TAC.2009.2024564, Propositions 1 and 2
(one-dimensional permanent separation of distant components) (not read; unverified). -/
theorem trajectory [NeZero n] (hε : 0 < ε) (x₀ : Fin n → EuclideanSpace ℝ (Fin 1)) :
    let x := fun t i => (hegselmann_krause_opinion ε hε x₀).1 t i 0
    (∀ t, hull (x (t + 1)) univ ⊆ hull (x t) univ) ∧
    (∀ t s, t ≤ s → ∀ i j, x t i ≤ x t j → x s i ≤ x s j) ∧
    ∀ t (S : Finset (Fin n)),
      ε < sInf (Set.image2 (fun a b => |a - b|) (hull (x t) S) (hull (x t) Sᶜ)) →
      ∀ s ≥ t, ∀ A : Finset (Fin n), A = S ∨ A = Sᶜ → ∀ i ∈ A,
        near ε (x s) i ⊆ A ∧
          x (s + 1) i = (A.filter fun j => |x s j - x s i| ≤ ε).expect (x s) := by
  intro x
  let X := hegselmann_krause_opinion ε hε x₀
  have upd (t) : x (t + 1) = step ε (x t) :=
    funext fun i => (X.2.2 t i 0).trans (bridge ε (X.1 t) i).2
  refine ⟨?_, ?_, ?_⟩
  · intro t
    apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨i, _, rfl⟩
    rw [upd]
    exact avg (convex_convexHull _ _) hε _ i fun j _ => subset_convexHull _ _ ⟨j, mem_univ _, rfl⟩
  · intro t s hts i j hij
    induction s, hts using Nat.le_induction with
    | base => exact hij
    | succ u _ ih => rw [upd]; exact order hε _ i j ih
  · intro t S gap s hs A hA i hi
    have apart : ∀ a ∈ hull (x t) S, ∀ b ∈ hull (x t) Sᶜ, ε < |a - b| := by
      intro a ha b hb
      apply gap.trans_le
      refine csInf_le ⟨0, ?_⟩ (Set.mem_image2_of_mem ha hb)
      rintro _ ⟨u, _, v, _, rfl⟩
      exact abs_nonneg _
    have sub := separated hε upd t S apart s hs A hA i hi
    refine ⟨sub, ?_⟩
    have e := Finset.inter_eq_right.mpr sub
    unfold near at e
    rw [inter_filter, inter_univ] at e
    rw [upd, step, near, e]

end OpinionOrder
