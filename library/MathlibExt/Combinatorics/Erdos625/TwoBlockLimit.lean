/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.TwoBlock
public import MathlibExt.Combinatorics.Erdos625.ThresholdScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Filter Real Topology

private noncomputable abbrev aN (n : ℕ) := ⌊alphaReal n⌋₊

private theorem denominator : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (21 / 10 : ℝ) ≤ (2 : ℝ) ^ (aN n + aN n / 8) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hL := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [alpha_lower_nineteen_twentieths, hL.eventually_ge_atTop 64,
    eventually_ge_atTop 1] with n ha hx hn
  change 64 ≤ log n at hx
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [rpow_def_of_pos hn0, ← exp_log (show 0 < (2 : ℝ) ^ _ from pow_pos (by norm_num) _), log_pow,
    exp_le_exp, Nat.cast_add]
  have hf : aN n ≤ 8 * (aN n / 8) + 7 := by omega
  have hf' : (aN n : ℝ) ≤ 8 * (↑(aN n / 8) : ℝ) + 7 := by exact_mod_cast hf
  have he : 19 / 20 * (2 / log 2) * log n * log 2 = 19 / 10 * log n := by field_simp; ring
  have hweight := mul_le_mul_of_nonneg_right ha h2.le
  rw [he] at hweight
  nlinarith only [mul_le_mul_of_nonneg_right hf' h2.le, hweight, hx, Real.log_two_lt_d9]

/-- **Uniform tail for improperly split two-block sets.** Write $a=\lfloor\alpha_0(n)\rfloor$.
For all large $n$ take any family $P$ of at most $n$ pairwise disjoint blocks on $n$ vertices,
with sizes in $[2,a]$, and any $b\ge a-\lfloor a/16\rfloor$. Condition the uniform graph on all
blocks being homogeneous. The probability of a clique or independent set of size at least $b$
contained in two distinct blocks and using at least two vertices of each is at most $n^{-1/20}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The estimates here treat homogeneous planting in the independent-edge model. -/
public theorem bad_two_block_uniform : ∀ᶠ n : ℕ in atTop, let a := ⌊alphaReal n⌋₊
    ∀ (P : Finset (Finset (Fin n))) (b : ℕ), (P : Set (Finset (Fin n))).PairwiseDisjoint id →
      P.card ≤ n → (∀ S ∈ P, 2 ≤ S.card ∧ S.card ≤ a) → a - a / 16 ≤ b →
      let I := {G : SimpleGraph (Fin n) // ∀ A ∈ P, G.IsIndepSet A ∨ G.IsClique A}
      (Nat.card {G : I // badTwoBlock P b G.val ∨ badTwoBlock P b G.valᶜ} : ℝ) / Nat.card I ≤
        (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
  let D := 2 * (2 / log 2 : ℝ)
  have hd : 0 < D := by dsimp [D]; positivity
  obtain ⟨_, _, hscale⟩ := alpha_scale_control
  have hpow := (isLittleO_log_rpow_rpow_atTop (8 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 20)).const_mul_left (4 * D ^ 8)
  have hsmall := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hpow.eventuallyLE
  filter_upwards [denominator, hscale, alphaFloor_tendsto.eventually_ge_atTop 112,
    hsmall, eventually_ge_atTop 1] with n hden hα ha hsmall hn
  intro a P b hdP hcard hs hb I
  let q := badTwoBlock P b
  have hdown (G H : SimpleGraph (Fin n)) (hle : G ≤ H) (hH : q H) : q G := by
    obtain ⟨A, hA, B, hB, he, S, hS, U, hU, hc1, hc2, hb', hI⟩ := hH
    exact ⟨A, hA, B, hB, he, S, hS, U, hU, hc1, hc2, hb', fun _ hx _ hy hne hadj =>
      hI hx hy hne (hle hadj)⟩
  have h1 := conditional_bad_homogeneous_le P hdP (fun S hS => (hs S hS).1) q hdown
  have h2 := conditional_two_block_error hdP (fun S hS => (hs S hS).2) ha hb
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans ?_
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcap : (aN n : ℝ) ≤ D * log n := hα.2.2.2.2
  have ha8 : (aN n : ℝ)^8 ≤ D^8 * (log n)^8 := by rw [← mul_pow]; gcongr
  change ‖(4 * D^8) * (log n) ^ (8 : ℝ)‖ ≤ ‖(n : ℝ) ^ (1 / 20 : ℝ)‖ at hsmall
  rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast, norm_eq_abs,
    abs_of_nonneg (by positivity), norm_eq_abs, abs_of_nonneg (rpow_nonneg hpos.le _)] at hsmall
  have hnum : 2 * (2 * (P.card : ℝ) ^ 2 * (aN n : ℝ) ^ 8) ≤
      (n : ℝ) ^ 2 * (n : ℝ) ^ (1 / 20 : ℝ) := by
    calc
      _ = 4 * ((P.card : ℝ) ^ 2 * (aN n : ℝ) ^ 8) := by ring
      _ ≤ 4 * ((n : ℝ)^2 * (D^8 * (log n)^8)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left hcard 2) ha8 (by positivity)
          (sq_nonneg _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hsmall (sq_nonneg (n : ℝ))]
  rw [← mul_div_assoc]
  refine (div_le_div₀ (by positivity) hnum (rpow_pos_of_pos hpos _) hden).trans_eq ?_
  rw [← Real.rpow_natCast, ← rpow_add hpos, ← rpow_sub hpos]; norm_num

/-- **Two-block witnesses are rare in a planted cocoloring.** Let $P_n$ be a block family on
$n$ labeled vertices and $b_n$ a natural test cutoff. Write $a=\lfloor\alpha_0(n)\rfloor$.
For all sufficiently large $n$, require $P_n$ to be pairwise disjoint with at most $n$ blocks,
each of size in $[2,a]$, and require $b_n\ge a-\lfloor a/16\rfloor$. No such conditions
are imposed on the finite exceptional prefix. Condition the uniform graph on all its blocks
being homogeneous. The probability of a two-block witness in the graph or its complement
tends to zero: two distinct blocks contain subsets of size at least two each, with independent
union in the respective graph and sum of sizes at least $b_n$. For disjoint blocks the sum
is the number of distinct vertices in that union.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§5, proof of Proposition 4.3)][heckelPanagiotou2024],
for the ordinary planted-partition argument.
The estimates here treat homogeneous planting in the independent-edge model. -/
public theorem bad_two_block_tendsto (P : (n : ℕ) → Finset (Finset (Fin n))) (b : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, (P n : Set (Finset (Fin n))).PairwiseDisjoint id ∧
      (P n).card ≤ n ∧ (∀ S ∈ P n, 2 ≤ S.card ∧ S.card ≤ ⌊alphaReal n⌋₊) ∧
      ⌊alphaReal n⌋₊ - ⌊alphaReal n⌋₊ / 16 ≤ b n) :
    Tendsto (fun n : ℕ => let I := {G : SimpleGraph (Fin n) //
      ∀ A ∈ P n, G.IsIndepSet A ∨ G.IsClique A}
      (Nat.card {G : I // badTwoBlock (P n) (b n) G.val ∨ badTwoBlock (P n) (b n) G.valᶜ} : ℝ) /
        Nat.card I) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by dsimp only; positivity) ?_
  filter_upwards [bad_two_block_uniform, h] with n hu hp
  exact hu (P n) (b n) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

end SimpleGraph.BoundedColoring
