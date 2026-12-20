/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

private lemma same_queries {n : ℕ} (T : DecisionTree (Fin n)) (x y : Fin n → Bool)
    (h : ∀ i ∈ T.queried x, y i = x i) : T.queried y = T.queried x := by
  induction T with
  | leaf b => rfl
  | node i t f ht hf =>
    have e := h i (by simp [queried]); cases b : x i
    · have sub := hf (fun j hj => h j (by simp [queried,b,hj]))
      simp [queried,e,b,sub]
    · have sub := ht (fun j hj => h j (by simp [queried,b,hj]))
      simp [queried,e,b,sub]

/-- **Bounded independence preserves adaptive query transcripts.**
Fix a deterministic binary tree on $n$ Boolean variables. Assume that no run queries more
than $d$ distinct variables, counting repeats only once. A finite uniform seed produces an
input string. Suppose that for every restriction of at most $d$ variables its probability
under this generator differs from its probability under independent fair bits by at most
$\varepsilon$ times the latter probability, for a real parameter $\varepsilon$. Then the same
relative bound holds for every event in the transcript. A transcript is recorded by its queried
set and the subset receiving true answers; the tree determines the query order from those
answers. For an empty seed type the generator averages are taken as zero. Setting
$\varepsilon=0$ gives exactly the fair transcript law.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Proposition 3.16, p. 74, gives spectral bounds for decision trees; Corollary
6.14, p. 147, characterizes exact bounded-coordinate uniformity. The finite transcript-event
bound for adaptive queries, including repeated inspections, is proved here. -/
theorem bounded_independent_transcripts {n d : ℕ} {R : Type*} [Fintype R]
    (gen : R → Fin n → Bool) (T : DecisionTree (Fin n)) (budget : ∀ x, (T.queried x).card ≤ d)
    (ε : ℝ)
    (marg : ∀ (J : Finset (Fin n)) (v : Fin n → Bool), J.card ≤ d →
      let I := fun x : Fin n → Bool => if ∀ j ∈ J, x j = v j then (1:ℝ) else 0
      |(𝔼 r, I (gen r)) - (𝔼 x, I x)| ≤ ε*(𝔼 x, I x)) :
    let code := fun x : Fin n → Bool => (T.queried x,(T.queried x).filter fun j => x j = true)
    ∀ E : Finset (Finset (Fin n) × Finset (Fin n)),
      let I := fun x => if code x ∈ E then (1:ℝ) else 0
      |(𝔼 r, I (gen r)) - (𝔼 x, I x)| ≤ ε*(𝔼 x, I x) := by
  classical
  intro code E I
  let mass (c : Finset (Fin n) × Finset (Fin n)) (x : Fin n → Bool) : ℝ := if code x=c then 1 else 0
  have fiber x y : code y = code x ↔ ∀ i ∈ T.queried x, y i=x i := by
    constructor
    · intro eq i hi
      have q := congrArg Prod.fst eq; change T.queried y = T.queried x at q
      have b := congrArg Prod.snd eq; change (_ : Finset (Fin n)) = _ at b
      have t := congrArg (fun U : Finset (Fin n) => i ∈ U) b
      change (i ∈ (T.queried y).filter _) = (i ∈ (T.queried x).filter _) at t
      rw [q] at t; simpa [hi] using t
    · intro eq; dsimp only [code]; rw [same_queries T x y eq]; congr 1
      exact filter_congr fun j hj => by rw [eq j hj]
  have each c : |(𝔼 r, mass c (gen r)) - (𝔼 x, mass c x)| ≤ ε*(𝔼 x, mass c x) := by
    by_cases reached : ∃ x, code x=c
    · obtain ⟨v,rfl⟩ := reached
      simpa only [mass,fiber] using marg (T.queried v) v (budget v)
    · have none x := not_exists.mp reached x; simp [mass,none]
  have decomp x : I x = ∑ c ∈ E, mass c x := by simp [I,mass,eq_comm]
  simp_rw [decomp,expect_sum_comm]; rw [← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => each c)

end StatMech.OSSS.DecisionTree
