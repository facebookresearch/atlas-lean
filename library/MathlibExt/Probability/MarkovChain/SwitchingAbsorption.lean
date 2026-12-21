/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MarkovChain.AbsorptionComparison
import Mathlib.Tactic.Linarith

/-!
# Long first blocks of two alternating finite chains

A terminal payoff between zero and one, fixed at those values at the two absorbing states,
can affect the answer only on paths not absorbed during the first block.
-/

@[expose] public section

open Filter Finset Topology

namespace Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {P Q : Matrix X X ℝ} {e z : X}

private theorem lower_payoff (hP : P ∈ rowStochastic ℝ X) (g : X → ℝ)
    (hg : ∀ y, 0 ≤ g y) (hz : g z = 1) (x : X) : P x z ≤ (P *ᵥ g) x := by
  calc P x z = P x z * g z := by rw [hz, mul_one]
    _ ≤ ∑ y, P x y * g y := single_le_sum (f := fun y => P x y * g y) (fun y _ =>
      mul_nonneg (nonneg_of_mem_rowStochastic hP) (hg y)) (mem_univ z)

/-- For a finite stochastic matrix `P` with two distinct absorbing states `e,z`, suppose that
from every other state some power has a positive entry to `e` or `z`. For any sequence of
payoffs `gₙ` in `[0,1]` with `gₙ(e) = 0` and `gₙ(z) = 1`, the expectations `(Pⁿ gₙ)(x)`
converge to the probability of absorption at `z` from `x`. No convergence of `gₙ` is required.

Sources: derived here by squeezing between the probabilities of hitting `z` and not hitting `e`
by time `n`; see J. R. Norris, *Markov Chains* (1997), §1.3. -/
theorem tendsto_pow_mulVec_of_absorbing_pair (hP : P ∈ rowStochastic ℝ X)
    (hez : e ≠ z) (he : P e e = 1) (hz : P z z = 1)
    (hB : ∀ x, x ≠ e → x ≠ z → ∃ n, 0 < (P ^ n) x e ∨ 0 < (P ^ n) x z)
    (g : ℕ → X → ℝ) (hg : ∀ n y, g n y ∈ Set.Icc (0 : ℝ) 1)
    (hge : ∀ n, g n e = 0) (hgz : ∀ n, g n z = 1) (x : X) :
    Tendsto (fun n => ((P ^ n) *ᵥ g n) x) atTop (𝓝 (limUnder atTop fun n => (P ^ n) x z)) := by
  have hsum := sum_limUnder_pow_apply_eq_one hP (B := {e, z}) (by simpa using And.intro he hz)
    (by
      intro y hy
      simp only [mem_insert, mem_singleton, not_or] at hy
      obtain ⟨k, hk | hk⟩ := hB y hy.1 hy.2
      · exact ⟨k, e, by simp, hk⟩
      · exact ⟨k, z, by simp, hk⟩) x
  simp [hez] at hsum
  have hup := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_pow_apply_of_absorbing hP he x)
  rw [show 1 - (limUnder atTop fun n => (P ^ n) x e) =
    (limUnder atTop fun n => (P ^ n) x z) by linarith] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pow_apply_of_absorbing hP hz x) hup
    (fun n => lower_payoff (pow_mem hP n) _ (fun y => (hg n y).1) (hgz n) x) fun n => ?_
  have h := lower_payoff (pow_mem hP n) (fun y => 1 - g n y)
    (fun y => sub_nonneg.mpr (hg n y).2) (by simp [hge n] : 1 - g n e = 1) x
  simp only [mulVec, dotProduct, mul_sub, mul_one, sum_sub_distrib,
    sum_row_of_mem_rowStochastic (pow_mem hP n)] at h ⊢
  linarith

private theorem abs_prod (hP : P ∈ rowStochastic ℝ X) (hp : P z z = 1) (hq : Q z z = 1) :
    (P * Q) z z = 1 := by simp [Matrix.mul_apply, apply_of_absorbing hP hp, ite_mul, hq]

/-- For two finite stochastic matrices `P,Q` with distinct common absorbing states `e,z`, if
under `P` each other state has a positive-probability path to `e` or `z`, then the probability
of absorption at `z` from `x` under repeated periods `Pⁿ Qⁿ` converges as `n → ∞` to that under
`P` alone. The initial block is `P`; `Q` need not absorb almost surely.

Sources: J. Bhaumik and N. Masuda, *J. Math. Biol.* 87 (2023), 64, §4.1 (slow switching with
fixed initial network); the finite-chain version and proof are derived here. -/
theorem tendsto_absorption_of_long_first_block (hP : P ∈ rowStochastic ℝ X)
    (hQ : Q ∈ rowStochastic ℝ X) (hez : e ≠ z) (he : P e e = 1) (hz : P z z = 1)
    (qe : Q e e = 1) (qz : Q z z = 1)
    (hB : ∀ x, x ≠ e → x ≠ z → ∃ n, 0 < (P ^ n) x e ∨ 0 < (P ^ n) x z) (x : X) :
    Tendsto (fun n => limUnder atTop fun k : ℕ => ((P ^ n * Q ^ n) ^ k) x z) atTop
      (𝓝 (limUnder atTop fun k : ℕ => (P ^ k) x z)) := by
  let R (n : ℕ) := P ^ n * Q ^ n
  let f (n : ℕ) (y : X) := limUnder atTop fun k : ℕ => (R n ^ k) y z
  have hs (n) : R n ∈ rowStochastic ℝ X := mul_mem (pow_mem hP n) (pow_mem hQ n)
  have ha {y : X} (hp : P y y = 1) (hq : Q y y = 1) (n : ℕ) : R n y y = 1 :=
    abs_prod (pow_mem hP n) (by simp [pow_apply_of_absorbing hP hp])
      (by simp [pow_apply_of_absorbing hQ hq])
  have hf (n) : (R n) *ᵥ f n = f n := funext fun y =>
    (limUnder_pow_apply_eq_sum_of_absorbing (hs n) (ha hz qz n) y).symm
  have hb (n y) : f n y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨limUnder_pow_apply_nonneg (hs n) (ha hz qz n) y,
      limUnder_pow_apply_le_one (hs n) (ha hz qz n) y⟩
  have h := tendsto_pow_mulVec_of_absorbing_pair hP hez he hz hB (fun n => Q ^ n *ᵥ f n)
    (by
      intro n y
      constructor
      · exact sum_nonneg fun i _ => mul_nonneg (nonneg_of_mem_rowStochastic (pow_mem hQ n))
          (hb n i).1
      · calc ∑ i, (Q ^ n) y i * f n i ≤ ∑ i, (Q ^ n) y i * 1 := sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hb n i).2 (nonneg_of_mem_rowStochastic (pow_mem hQ n))
            _ = 1 := by simp [sum_row_of_mem_rowStochastic (pow_mem hQ n)])
    (fun n => by simp [mulVec, dotProduct, pow_apply_of_absorbing hQ qe, ite_mul, f,
      limUnder_pow_apply_eq_zero_of_absorbing (hs n) (ha he qe n) hez])
    (fun n => by simp [mulVec, dotProduct, pow_apply_of_absorbing hQ qz, ite_mul, f,
      limUnder_pow_apply_self_of_absorbing (hs n) (ha hz qz n)]) x
  simpa only [mulVec_mulVec, ← show ∀ n, R n = P ^ n * Q ^ n from fun _ => rfl, hf] using h

end Matrix
