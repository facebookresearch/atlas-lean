/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private abbrev Ranking := Equiv.Perm (Fin 3)
private abbrev prefers (a b : Fin 3) (r : Ranking) := decide (r a < r b)

-- Equal bits occur in one ranking, and opposite bits in two, for each adjacent pair
-- of comparisons in the directed triangle. These are counts among all six rankings.
private def count (p q : Ranking → Bool) (a b : Bool) : ℕ :=
  Fintype.card {r : Ranking // p r = a ∧ q r = b}

private def rightCounts (p q : Ranking → Bool) : Prop :=
  ∀ a b, count p q a b = if a = b then 1 else 2

private theorem counts_ab_bc : rightCounts (prefers 0 1) (prefers 1 2) := by
  intro a b; cases a <;> cases b <;> decide

private theorem counts_bc_ca : rightCounts (prefers 1 2) (prefers 2 0) := by
  intro a b; cases a <;> cases b <;> decide

private theorem counts_ca_ab : rightCounts (prefers 2 0) (prefers 0 1) := by
  intro a b; cases a <;> cases b <;> decide

private def readPair {n : ℕ} (p q : Ranking → Bool) (r : Fin n → Ranking) :
    BoolCube n × BoolCube n :=
  (p ∘ r, q ∘ r)

-- Fixing two full ballot vectors constrains the ranking independently at each voter.
private theorem count_profile {n : ℕ} (p q : Ranking → Bool) (x y : BoolCube n) :
    Fintype.card {r // readPair p q r = (x, y)} = ∏ i, count p q (x i) (y i) := by
  let e : {r // readPair p q r = (x, y)} ≃
      ((i : Fin n) → {r : Ranking // p r = x i ∧ q r = y i}) :=
    { toFun := fun r i => ⟨r.val i, congrFun (congrArg Prod.fst r.property) i,
          congrFun (congrArg Prod.snd r.property) i⟩
      invFun := fun s => ⟨fun i => (s i).val, Prod.ext (funext fun i => (s i).property.1)
          (funext fun i => (s i).property.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans Fintype.card_pi

private theorem correlation {n : ℕ} (g : BoolCube n → ℝ) (p q : Ranking → Bool)
    (hc : rightCounts p q) :
    (𝔼 r : Fin n → Ranking, g (p ∘ r) * g (q ∘ r)) = boolNoiseStab (-1 / 3) g := by
  let F (xy : BoolCube n × BoolCube n) := g xy.1 * g xy.2
  have split : (∑ r, F (readPair p q r)) = ∑ x, ∑ y,
      (∏ i, (count p q (x i) (y i) : ℝ)) * (g x * g y) := by
    rw [← Fintype.sum_fiberwise (readPair p q) (fun r => F (readPair p q r)), Fintype.sum_prod_type]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    calc
      _ = ∑ _r : {r // readPair p q r = (x, y)}, F (x, y) :=
        sum_congr rfl fun r _ => congrArg F r.property
      _ = _ := by simp [count_profile, F]
  have kernel (a b : Bool) : (count p q a b : ℝ) / 3 =
      (1 + (-1 / 3) * cubeVal a * cubeVal b) / 2 := by
    rw [hc]; cases a <;> cases b <;> norm_num [cubeVal]
  have size : Fintype.card (Fin n → Ranking) = 6 ^ n := by
    simp [Fintype.card_pi, Fintype.card_perm, Nat.factorial]
  rw [Fintype.expect_eq_sum_div_card, size, Nat.cast_pow, Nat.cast_ofNat, boolNoiseStab,
    expect_eq_sum_div_two_pow]
  change (∑ r, F (readPair p q r)) / 6 ^ n = _
  rw [split]
  simp only [boolNoiseOp, ← kernel, prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    mul_sum, sum_div]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  rw [show (6 : ℝ) ^ n = 3 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  ring

private theorem indicator (a b c : Bool) :
    (if (a = true ∧ c = false) ∨ (b = true ∧ a = false) ∨ (c = true ∧ b = false)
      then (1 : ℝ) else 0) = 3 / 4 - (1 / 4) *
        (cubeVal a * cubeVal b + cubeVal b * cubeVal c + cubeVal c * cubeVal a) := by
  cases a <;> cases b <;> cases c <;> norm_num [cubeVal]

/-- **Kalai's formula for the probability of a Condorcet winner.** Each of $n$ voters draws
one of the six strict rankings of three candidates independently and uniformly. Apply the same
Boolean rule $f$ to the comparison vectors for $(a,b)$, $(b,c)$ and $(c,a)$, encoding preference
for the first candidate by $+1$. The probability that one candidate wins both contests is
$\tfrac34-\tfrac34\operatorname{Stab}_{-1/3}(f)$. No neutrality or monotonicity is required.

Sources: R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
Theorem 2.56 and its proof, Section 2.5 (corrected electronic edition,
https://arxiv.org/abs/2105.10386); G. Kalai, "A Fourier-theoretic perspective on the Condorcet
paradox and Arrow's theorem", *Advances in Applied Mathematics* 29 (2002), 412–426,
https://doi.org/10.1016/S0196-8858(02)00023-4. -/
theorem probability_condorcet_winner_eq_noiseStab (n : ℕ) (f : BoolCube n → Bool) :
    (𝔼 profile : Fin n → Equiv.Perm (Fin 3),
      let ab := f (fun i => decide (profile i 0 < profile i 1))
      let bc := f (fun i => decide (profile i 1 < profile i 2))
      let ca := f (fun i => decide (profile i 2 < profile i 0))
      if (ab = true ∧ ca = false) ∨ (bc = true ∧ ab = false) ∨
          (ca = true ∧ bc = false) then (1 : ℝ) else 0) =
      3 / 4 - (3 / 4) * boolNoiseStab (-1 / 3) (cubeVal ∘ f) := by
  simp only [indicator, expect_sub_distrib, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  let g := cubeVal ∘ f
  have ab := correlation g _ _ counts_ab_bc
  have bc := correlation g _ _ counts_bc_ca
  have ca := correlation g _ _ counts_ca_ab
  change 3 / 4 - 1 / 4 * (((𝔼 r, g (prefers 0 1 ∘ r) * g (prefers 1 2 ∘ r)) +
    (𝔼 r, g (prefers 1 2 ∘ r) * g (prefers 2 0 ∘ r))) +
    (𝔼 r, g (prefers 2 0 ∘ r) * g (prefers 0 1 ∘ r))) = _
  rw [ab, bc, ca]
  dsimp only [g]; ring
end BooleanCube
