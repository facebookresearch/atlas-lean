/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.HypercubeExtremal
public import MathlibExt.Probability.MarkovChain.GraphWalk
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import MathlibExt.Probability.IndianBuffet
public import MathlibExt.Probability.KolmogorovCycleNecessity
public import MathlibExt.Probability.LocalDeMoivreLaplace
import Mathlib.Data.Nat.Choose.Sum

/-! # Ehrenfest urn: projection of the cube walk and binomial equilibrium -/

namespace ProbabilityTheory.EhrenfestUrn

open Finset StochasticMatrix BooleanCube
open MathlibExt.Probability.IndianBuffet (onesCount)

-- There are no loops, including at the two endpoints. Using natural-number equalities
-- avoids wraparound in either of the two adjacent-state tests.
private def moves (n k l : ℕ) : ℕ :=
  (if l = k + 1 then n - k else 0) + (if k = l + 1 then k else 0)

private lemma sum_moves (n : ℕ) (k : Fin (n + 1)) : ∑ l : Fin (n + 1), moves n k l = n := by
  have atom (j v : ℕ) (h : j ≤ n ∨ v = 0) :
      (∑ l : Fin (n + 1), if l.val = j then v else 0) = v := by
    rcases h with h | rfl
    · let a : Fin (n + 1) := ⟨j, by omega⟩
      simpa only [Fin.ext_iff, a] using Fintype.sum_ite_eq' a (fun _ ↦ v)
    · simp
  have down (l : Fin (n + 1)) : (if k.val = l.val + 1 then k.val else 0) =
      (if l.val = k.val - 1 then k.val else 0) := by split_ifs <;> omega
  simp only [moves, down, sum_add_distrib]
  rw [atom _ _ (by omega), atom _ _ (by omega)]; omega

/-- **Ehrenfest urn transition matrix.** With $n>0$ balls, a uniformly chosen ball switches
urns on each step. If the first urn holds $k$ balls, the count increases by one with
probability $(n-k)/n$ and decreases by one with probability $k/n$; there are no other moves.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, (2.8), p. 24](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=40). -/
public noncomputable def transition {n : ℕ} (hn : 0 < n) : StochasticMatrix n where
  prob i j := (moves n i j : ℝ) / n
  nonneg _ _ := by positivity
  row_sum i := by rw [← sum_div, ← Nat.cast_sum, sum_moves, div_self (by positivity)]

/-- **Point masses of the Ehrenfest transition.** From $k$ balls in the first of two urns
containing $n>0$ balls in total, the mass at $l$ is $(n-k)/n$ for $l=k+1$, $k/n$ for
$k=l+1$, and zero otherwise.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, (2.8), p. 24](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=40). -/
public theorem transition_apply {n : ℕ} (hn : 0 < n) (k l : Fin (n + 1)) :
    (transition hn).prob k l =
      if l.val = k.val + 1 then ((n - k.val : ℕ) : ℝ) / n
      else if k.val = l.val + 1 then (k.val : ℝ) / n else 0 := by
  change (moves n k l : ℝ) / n = _
  unfold moves
  by_cases h : l.val = k.val + 1
  · have h' : k.val ≠ l.val + 1 := by omega
    rw [ite_eq_left h, ite_eq_right h', ite_eq_left h, add_zero]
  · by_cases h' : k.val = l.val + 1
    · rw [ite_eq_right h, ite_eq_left h', ite_eq_right h, ite_eq_left h', zero_add]
    · rw [ite_eq_right h, ite_eq_right h', ite_eq_right h, ite_eq_right h']; simp

/-- **Fair binomial law on urn counts.** For $0\le k\le n$, the binomial distribution with
parameters $n$ and $1/2$ assigns mass $2^{-n}\binom nk$ to $k$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, p. 24](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=40),
identifying the equilibrium law following (2.8). -/
@[expose] public noncomputable def binomialLaw (n : ℕ) : Distribution n where
  val k := binomProbHalf n k
  nonneg k := by unfold binomProbHalf; positivity
  sum_one := by
    simp only [binomProbHalf, ← sum_div, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range,
      Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]

private lemma balance_moves (n k l : ℕ) : n.choose k * moves n k l = n.choose l * moves n l k := by
  by_cases h₁ : l = k + 1
  · subst l; simpa [moves, show k ≠ k + 1 + 1 by omega] using (Nat.choose_succ_right_eq n k).symm
  by_cases h₂ : k = l + 1
  · subst k; simpa [moves, show l ≠ l + 1 + 1 by omega] using Nat.choose_succ_right_eq n l
  simp [moves, h₁, h₂]

/-- **Binomial equilibrium for the Ehrenfest urn.** The urn chain with $n>0$ balls satisfies
detailed balance with the binomial masses $\pi(k)=2^{-n}\binom nk$, and $\pi$ is stationary.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, (2.8), p. 24](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=40) and
[Exercise 2.5, p. 34](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=50).
The exercise asks for stationarity; detailed balance is explicit here. -/
public theorem binomial_stationary {n : ℕ} (hn : 0 < n) :
    (transition hn).DetailedBalance (binomialLaw n) ∧
      (transition hn).IsStationary (binomialLaw n) := by
  suffices h : (transition hn).DetailedBalance (binomialLaw n) from
    ⟨h, (transition hn).detailedBalance_isStationary _ h⟩
  intro k l
  change (n.choose k : ℝ) / 2 ^ n * ((moves n k l : ℝ) / n) = _
  change _ = (n.choose l : ℝ) / 2 ^ n * ((moves n l k : ℝ) / n)
  rw [div_mul_div_comm, div_mul_div_comm, ← Nat.cast_mul, balance_moves, Nat.cast_mul]

private lemma ones_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    onesCount (flipCoord x i) = if x i then onesCount x - 1 else onesCount x + 1 := by
  let f (b : Bool) : ℕ := if b then 1 else 0
  have sumf (y : Fin n → Bool) : (∑ j, f (y j)) = onesCount y := sum_boole _ _
  have h (j : Fin n) : f (flipCoord x i j) = Function.update (fun l ↦ f (x l)) i (f (!x i)) j :=
    Function.apply_update (fun _ ↦ f) x i _ j
  have orig : ∑ j, f (x j) = f (x i) + ∑ j ∈ univ \ {i}, f (x j) := by
    simpa using sum_update_of_mem (mem_univ i) (fun l ↦ f (x l)) (f (x i))
  rw [← sumf, ← sumf, orig]
  simp only [h, sum_update_of_mem (mem_univ i)]
  cases x i <;> simp [f, Nat.add_comm]

private lemma flip_weight_transition {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (k l : Fin (n + 1)) (hk : onesCount x = k.val) :
    (#{i : Fin n | onesCount (flipCoord x i) = l.val} : ℝ) / n = (transition hn).prob k l := by
  have htrue : #{i | x i = true} = k.val := hk
  have hfalse : #{i : Fin n | x i ≠ true} = n - k.val := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i ↦ x i = true)
    rw [card_univ, Fintype.card_fin, htrue] at h
    exact Nat.eq_sub_of_add_eq' h
  have hnz (i : Fin n) (hi : x i = true) : 0 < k.val := by
    rw [← hk, onesCount, card_pos]; exact ⟨i, by simp [hi]⟩
  have h (i : Fin n) : (if onesCount (flipCoord x i) = l.val then 1 else 0 : ℕ) =
      (if l.val = k.val + 1 then (if x i ≠ true then 1 else 0) else 0) +
      (if k.val = l.val + 1 then (if x i = true then 1 else 0) else 0) := by
    rw [ones_flip, hk]
    by_cases hi : x i = true
    · have hk₀ := hnz i hi
      have hiff : k.val - 1 = l.val ↔ k.val = l.val + 1 := by omega
      simp [hi, hiff]
    · simp [hi, eq_comm (a := k.val + 1) (b := l.val)]
  change _ = (moves n k l : ℝ) / n
  congr 2
  rw [card_filter, sum_congr rfl (fun i _ ↦ h i), sum_add_distrib]
  simp only [sum_ite_irrel, sum_boole, sum_const_zero, htrue, hfalse, moves, Nat.cast_id]

open SimpleGraph in
open scoped Classical in
/-- **Hypercube projection onto the Ehrenfest urn.** Start a simple random walk at a vertex
$x$ of the $n$-dimensional hypercube, with $n>0$. If $x$ has Hamming weight $k$, the total
one-step probability of reaching the vertices of weight $l$ is the Ehrenfest transition
probability $P(k,l)$.

Source: Levin and Peres, with Wilmer, *Markov Chains and Mixing Times*, 2nd ed.,
[§2.3, (2.8)–(2.9), pp. 24–25](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=40). -/
public theorem hypercube_weight_transition {n : ℕ} (hn : 0 < n) (x : Fin n → Bool)
    (k l : Fin (n + 1)) (hk : onesCount x = k.val) :
    (∑ y with onesCount y = l.val, (hypercubeGraph n).simpleWalkMatrix x y) =
      (transition hn).prob k l := by
  classical
  let G := hypercubeGraph n
  let E := hypercubeNeighborEquiv x
  let f (y : Fin n → Bool) : ℝ := if onesCount y = l.val then 1 else 0
  have hd : G.degree x = n := by
    rw [← G.card_neighborSet_eq_degree, Fintype.card_congr E, Fintype.card_fin]
  calc
    _ = (∑ y ∈ G.neighborFinset x, f y) / n := by
      rw [sum_div, G.neighborFinset_eq_filter, sum_filter, sum_filter]
      apply sum_congr rfl; intro y _
      by_cases h : G.Adj x y <;> by_cases hw : onesCount y = l.val <;>
        simp [simpleWalkMatrix, G, f, hw, hd, one_div] at *
    _ = (∑ i : Fin n, f (flipCoord x i)) / n := by
      congr 1
      rw [sum_subtype _ (fun y ↦ (G.mem_neighborFinset x y)) f]
      exact (E.symm.sum_comp (fun v ↦ f v.val)).symm
    _ = _ := by simpa only [f, sum_boole] using flip_weight_transition hn x k l hk

end ProbabilityTheory.EhrenfestUrn
