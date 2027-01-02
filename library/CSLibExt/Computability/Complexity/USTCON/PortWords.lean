/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.EulerianHittingTime
import Mathlib.Tactic

/-!
# Counting the port words that visit a target

A port is one of a fixed finite set of equiprobable choices. Several ports can have the same
destination. Counting port words therefore differs from counting vertex trajectories.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON

open Finset MathlibExt.Probability.EulerianHitting

/-- **Visit test for a port word.** Starting at $v$, follow the supplied sequence of ports,
using the transition $f$ at each step. Return true if the target is visited, including at
time zero. -/
def walkHits {V C : Type*} [DecidableEq V] (f : V → C → V) (z v : V) :
    (t : ℕ) → (Fin t → C) → Bool
  | 0, _ => decide (v = z)
  | t + 1, r => decide (v = z) || walkHits f z (f v (r 0)) t (fun k => r k.succ)

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]

/-- **Port multiplicity.** The multiplicity from $v$ to $w$ is the number of ports at $v$
whose destination is $w$. -/
def portMult (f : V → C → V) (v w : V) : ℕ := #{c | f v c = w}

/-- **Row sum of port multiplicities.** Counting destinations with multiplicity counts each
port at the starting vertex exactly once. -/
theorem portMult_row (f : V → C → V) (v : V) : ∑ w, portMult f v w = Fintype.card C := by
  classical
  simpa [portMult] using (Finset.sum_card_fiberwise_eq_card_filter univ univ (f v))

private theorem word_sum [Nonempty C] (f : V → C → V) (z v : V) (t : ℕ) :
    (∑ r : Fin t → C, if walkHits f z v t r then (1 : ℝ) else 0) =
      (Fintype.card C : ℝ) ^ t * hitMass (portMult f) z v t := by
  classical
  have hd (u : V) : 0 < ∑ w, portMult f u w := (portMult_row f u) ▸ Fintype.card_pos
  induction t generalizing v with
  | zero => rw [(visit_rec _ z hd v 0).1]; by_cases h : v = z <;> simp [walkHits, h]
  | succ t ih =>
    rw [(visit_rec _ z hd v t).2, portMult_row]
    by_cases h : v = z
    · simp [walkHits, h]
    simp only [h, ite_false]
    rw [← (Fin.consEquiv (fun _ : Fin (t + 1) => C)).sum_comp, Fintype.sum_prod_type]
    change (∑ a : C, ∑ u : Fin t → C, if walkHits f z v (t + 1) (Fin.cons a u) then _ else _) = _
    simp only [walkHits, h, decide_false, Bool.false_or, Fin.cons_zero, Fin.cons_succ, ih,
      ← mul_sum]
    rw [← Finset.sum_fiberwise' univ (f v) (fun j => hitMass (portMult f) z j t)]
    simp only [sum_const, nsmul_eq_mul, pow_succ, mul_assoc, mul_sum]
    apply sum_congr rfl
    intro j _
    have hC : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    dsimp only [portMult]
    field_simp

private theorem hit_mono (m : V → V → ℕ) (hd : ∀ v, 0 < ∑ w, m v w) (z v : V) :
    Monotone (hitMass m z v) := by
  apply monotone_nat_of_le_succ
  intro t
  induction t generalizing v with
  | zero =>
    rw [(visit_rec m z hd v 0).1, (visit_rec m z hd v 0).2]
    by_cases h : v = z
    · simp [h]
    · simp only [h, ite_false]
      apply sum_nonneg
      intro w _
      rw [(visit_rec m z hd w 0).1]
      split <;> positivity
  | succ t ih =>
    rw [(visit_rec m z hd v (t + 1)).2, (visit_rec m z hd v t).2]
    split
    · rfl
    · exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (ih w) (by positivity)

private theorem hitMass_two_thirds (m : V → V → ℕ) (z v : V)
    (hd : ∀ i, 0 < ∑ j, m i j) (bal : ∀ i, ∑ j, m j i = ∑ j, m i j)
    (conn : (weakSupport m).Connected) (t : ℕ)
    (ht : 3 * ((Fintype.card V - 1) * ∑ i, ∑ j, m i j) ≤ t) : 2 / 3 ≤ hitMass m z v t := by
  classical
  have miss (k : ℕ) : 1 - hitMass m z v k =
      ∑ w : Fin k → V, if v ≠ z ∧ ∀ i, w i ≠ z then pathMass m v k w else 0 := by
    rw [← (path_law m hd k v).2, hitMass, ← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    split_ifs <;> simp_all
  have hsum := truncated_bound m z hd bal conn v (t + 1)
  simp_rw [← miss] at hsum
  have hle := sum_le_sum (s := range (t + 1)) fun k hk =>
    sub_le_sub_left (hit_mono m hd z v (Nat.le_of_lt_succ (mem_range.mp hk))) (1 : ℝ)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hle
  have ht' : 3 * (((Fintype.card V - 1) * ∑ i, ∑ j, m i j : ℕ) : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast ht
  by_contra! h
  have hsmall : (1 : ℝ) / 3 < 1 - hitMass m z v t := by linarith
  have hlt := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < (t : ℝ) + 1)
  linarith [hle.trans hsum]

/-- **Two-thirds bound for port words.** On a connected finite support with $a$ vertices,
$d>0$ ports per vertex and symmetric port multiplicities, at least two thirds of all
length-$t$ port words visit a specified target from a specified start if $t\ge 3(a-1)ad$. -/
theorem two_thirds_port_words [Nonempty C] (f : V → C → V) (z v : V)
    (sym : ∀ i j, portMult f i j = portMult f j i) (conn : (weakSupport (portMult f)).Connected)
    (t : ℕ) (ht : 3 * ((Fintype.card V - 1) * (Fintype.card V * Fintype.card C)) ≤ t) :
    2 * Fintype.card C ^ t ≤ 3 * #{r : Fin t → C | walkHits f z v t r} := by
  classical
  have hd (u : V) : 0 < ∑ w, portMult f u w := (portMult_row f u) ▸ Fintype.card_pos
  have bal (u : V) : ∑ i, portMult f i u = ∑ i, portMult f u i := sum_congr rfl fun i _ => sym i u
  have hprob := hitMass_two_thirds (portMult f) z v hd bal conn t
    (by simpa [portMult_row] using ht)
  have hprod := mul_le_mul_of_nonneg_left hprob (by positivity : 0 ≤ (Fintype.card C : ℝ) ^ t)
  rw [← word_sum f] at hprod
  have count : (∑ r : Fin t → C, if walkHits f z v t r then (1 : ℝ) else 0) =
      (#{r : Fin t → C | walkHits f z v t r} : ℝ) := by simp
  rw [count] at hprod
  exact_mod_cast (show (2 : ℝ) * (Fintype.card C : ℝ) ^ t ≤
    3 * (#{r : Fin t → C | walkHits f z v t r} : ℝ) by linarith)

end Cslib.Complexity.USTCON
