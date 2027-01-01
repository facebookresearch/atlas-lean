/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TwoPoint
public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Exponential ball growth bounds the infimal two-point function -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation MeasureTheory
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) (p : ℝ≥0) (hp : p ≤ 1)

private theorem twoPoint_self (x : V) : twoPoint G p hp x x = 1 := by
  have hu : {ω | x ∈ gcluster G ω x} = Set.univ :=
    Set.eq_univ_of_forall fun ω => self_mem_gcluster G ω x
  rw [twoPoint, hu, ← StatMech.bernoulliProductMeasure_eq_gbernoulliLaw p hp]
  simp [Measure.real]

/-- **Chaining two-point bounds.** If all bond connection probabilities at distance at most
$k$ on a connected countable graph are at least $a\ge0$, then those at distance at most $nk$
are at least $a^n$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem pow_le_twoPoint_of_dist_le [Countable V] (hc : G.Connected) (k : ℕ) {a : ℝ}
    (ha : 0 ≤ a) (hl : ∀ x y, G.dist x y ≤ k → a ≤ twoPoint G p hp x y)
    (n : ℕ) (x y : V) (hxy : G.dist x y ≤ n * k) : a ^ n ≤ twoPoint G p hp x y := by
  induction n generalizing x y with
  | zero =>
    have he : x = y := hc.dist_eq_zero_iff.mp (by simpa using hxy)
    simp [he, twoPoint_self]
  | succ n ih =>
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
    let z := w.getVert k
    have hx : G.dist x z ≤ k := (G.dist_le (w.take k)).trans (w.take_length k ▸ inf_le_left)
    have hy : G.dist z y ≤ n * k := by
      apply (G.dist_le (w.drop k)).trans
      rw [SimpleGraph.Walk.drop_length, hw]
      apply Nat.sub_le_of_le_add
      simpa only [Nat.succ_mul] using hxy
    rw [pow_succ']
    exact (mul_le_mul (hl x z hx) (ih z y hy) (pow_nonneg ha _) measureReal_nonneg).trans
      (twoPoint_mul_le G p hp x z y)

/-- **Two-point decay from finite susceptibility.** On a connected countable locally finite
graph assume the radius-$n$ ball at $o$ has at least $g^n$ vertices for every $n$, with $g>0$.
If the sum of bond connection probabilities from $o$ is finite, then the infimum of all
connection probabilities between vertices at distance at most $k$ is at most $1/g^k$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem inf_twoPoint_le_of_summable [Countable V] [G.LocallyFinite] (hc : G.Connected)
    (o : V) {g : ℝ} (hg : 0 < g)
    (hvol : ∀ n : ℕ, g ^ n ≤ (({y | G.dist o y ≤ n} : Set V).ncard : ℝ))
    (hs : Summable (twoPoint G p hp o)) (k : ℕ) :
    (⨅ xy : {z : V × V // G.dist z.1 z.2 ≤ k}, twoPoint G p hp xy.val.1 xy.val.2) ≤ 1 / g ^ k := by
  classical
  let I := {z : V × V // G.dist z.1 z.2 ≤ k}
  have nonemptyPairs : Nonempty I := ⟨⟨(o, o), by simp⟩⟩
  let τ (xy : I) := twoPoint G p hp xy.val.1 xy.val.2
  let a := ⨅ xy, τ xy
  have ha : 0 ≤ a := le_ciInf (fun _ => measureReal_nonneg)
  have hl (x y : V) (hxy : G.dist x y ≤ k) : a ≤ twoPoint G p hp x y :=
    ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => measureReal_nonneg)⟩ (⟨(x, y), hxy⟩ : I)
  change a ≤ 1 / g ^ k
  rw [le_div_iff₀ (pow_pos hg _)]
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑' y, twoPoint G p hp o y) h
  let B := closedWalkBall G o (n * k)
  have hb : g ^ (n * k) ≤ (B.card : ℝ) := by
    simpa only [← coe_closedWalkBall G hc, Set.ncard_coe_finset] using hvol (n * k)
  apply hn.not_ge
  calc (a * g ^ k) ^ n = a ^ n * g ^ (n * k) := by rw [mul_pow, ← pow_mul, Nat.mul_comm k n]
       _ ≤ a ^ n * B.card := mul_le_mul_of_nonneg_left hb (pow_nonneg ha _)
       _ = ∑ _y ∈ B, a ^ n := by simp [nsmul_eq_mul, mul_comm]
       _ ≤ ∑ y ∈ B, twoPoint G p hp o y := by
         apply Finset.sum_le_sum
         intro y hy
         have hdist : G.dist o y ≤ n * k := by
           change y ∈ (closedWalkBall G o (n * k) : Set V) at hy
           rwa [coe_closedWalkBall G hc] at hy
         exact pow_le_twoPoint_of_dist_le G p hp hc k ha hl n o y hdist
       _ ≤ _ := hs.sum_le_tsum B (fun _ _ => measureReal_nonneg)

end MathlibExt.Probability.PercolationLocality
