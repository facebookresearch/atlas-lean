/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ModularEdgeMark
public import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Uniform bounds for ball size and modular variation -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph

variable {V A : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Ball size at bounded degree.** A closed radius-$r$ ball in a graph of degree at most
$d$ has cardinality at most $(d+1)^r$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ball_card_le [DecidableEq V] {d : ℕ} (hd : ∀ z, G.degree z ≤ d) (x : V) (r : ℕ) :
    (closedWalkBall G x r).card ≤ (d+1)^r := by
  induction r with
  | zero => simp [closedWalkBall]
  | succ r ih =>
    let B := closedWalkBall G x r
    have hS : (B.biUnion (fun z => G.neighborFinset z)).card ≤ B.card * d := by
      calc _ ≤ ∑ z ∈ B, (G.neighborFinset z).card := Finset.card_biUnion_le
           _ ≤ ∑ _z ∈ B, d := Finset.sum_le_sum fun z _ =>
              (G.card_neighborFinset_eq_degree z).trans_le (hd z)
           _ = _ := by simp
    rw [closedWalkBall, pow_succ]
    exact (Finset.card_union_le ..).trans ((add_le_add le_rfl hS).trans
      ((show B.card + B.card*d = B.card*(d+1) by ring).le.trans (Nat.mul_le_mul_right _ ih)))

/-- **Pairs in the ball.** The number of unordered pairs of vertices in a radius-$r$ ball
is bounded above by $(d+1)^{2r}$. This counts diagonal pairs too.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ball_pairs_le [DecidableEq V] {d : ℕ} (hd : ∀ z, G.degree z ≤ d) (x : V) (r : ℕ) :
    (closedWalkBall G x r).sym2.card ≤ (d+1)^(r+r) := by
  rw [Finset.sym2_eq_image, pow_add]
  apply Finset.card_image_le.trans
  rw [Finset.card_product]; exact Nat.mul_le_mul (ball_card_le G hd x r) (ball_card_le G hd x r)

/-- **Modular variation on a walk.** With degree bound $d$, the modular ratio of the endpoints
is at most $(d+1)^r$ for a walk of length at most $r$.

Source: Local proof for the relation between return probabilities and volume growth; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1, after Theorem 1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem modularRatio_walk_le (m : V → V → A) (hc : G.Connected) {d : ℕ} (hd : ∀ z, G.degree z ≤ d)
    {x y : V} (w : G.Walk x y) {r : ℕ} (hr : w.length ≤ r) :
    modularRatio (markedAut G m) x y ≤ ((d : ℝ)+1)^r := by
  let D := modularRatio (markedAut G m) (V := V)
  have hf := finite_markedAut_suborbit G m hc
  have he {u v : V} (hu : G.Adj u v) : D u v ≤ (d : ℝ)+1 := by
    obtain ⟨⟨i,j⟩,hij,e⟩ := Finset.mem_image.mp (modularRatio_mem_alphabet G m hd hu)
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h₂ : (i : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hi).2
    exact (show (i : ℝ)/j = D u v from e) ▸ ((div_le_self (Nat.cast_nonneg _) h₁).trans
      (h₂.trans (le_add_of_nonneg_right zero_le_one)))
  have bound {u v : V} (q : G.Walk u v) : D u v ≤ ((d : ℝ)+1)^q.length := by
    induction q with
    | nil =>
      rw [Walk.length_nil, pow_zero]
      exact (div_self (Nat.cast_ne_zero.mpr (Set.ncard_ne_zero_of_mem
        (MulAction.mem_orbit_self _) (hf _ _)))).le
    | @cons u z v hz q ih =>
      rw [Walk.length_cons,pow_succ, mul_comm]
      exact (modularRatio_mul (markedAut G m) hf u z v).symm.le.trans
        (mul_le_mul (he hz) ih (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity))
  exact (bound w).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) hr)

end MathlibExt.Probability.PercolationLocality
