/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.Refinement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Filter Real Set Topology

/-- **Class-size cutoff for the two chromatic lower bounds.** For $n$ vertices put
$a=\lfloor\alpha_0(n)\rfloor$ and $\mu_t=\binom nt 2^{-\binom t2}$. Use cutoff $a$ when
$\mu_{a-1}\ge n^{21/20}$, and cutoff $a-1$ otherwise. Subtraction of one from zero is read as
zero in the size indices.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The formula above defines the version used here. -/
@[expose] public noncomputable def phaseCap (n : ℕ) : ℕ :=
  let a := ⌊alphaReal n⌋₊
  if (n : ℝ) ^ (21 / 20 : ℝ) ≤ setMean n (a - 1) then a else a - 1

private noncomputable abbrev budget (n : ℕ) := ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊

private theorem cap_inputs : ∀ᶠ n : ℕ in atTop, 0 < phaseCap n ∧
    setMean n (phaseCap n + 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  filter_upwards [phase_independent_means, alphaFloor_tendsto.eventually_ge_atTop 2] with n hm ha
  unfold phaseCap
  dsimp only
  split_ifs with h
  · exact ⟨by omega, hm.1⟩
  · refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ ⌊alphaReal n⌋₊)]
    exact hm.2 (lt_of_not_ge h)

private noncomputable abbrev fail (n : ℕ) : ℝ :=
  (Nat.card {G : SimpleGraph (Fin n) // G.chromaticNumber.toNat + 2 * budget n ≤
    threshold n (phaseCap n)} : ℝ) / Nat.card (SimpleGraph (Fin n))

private theorem fail_zero : Tendsto fail atTop (𝓝 0) := by
  have hupper : ∀ᶠ n : ℕ in atTop, fail n ≤ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [cap_inputs, eventually_ge_atTop 1] with n hc hn
    have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := hn1.trans_lt' zero_lt_one
    have hq : 0 < (n : ℝ) ^ (3 / 4 : ℝ) := rpow_pos_of_pos hn0 _
    have hb : 0 < budget n := Nat.ceil_pos.mpr hq
    have hs : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    calc
      fail n ≤ (1 + setMean n (phaseCap n + 1)) / budget n :=
        chromatic_lower_tail_threshold n hc.1 hb
      _ ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) / n ^ (3 / 4 : ℝ) :=
        div_le_div₀ (by positivity) (by linarith [hc.2]) hq (Nat.le_ceil _)
      _ = _ := by
        rw [mul_div_assoc, ← rpow_sub hn0]; norm_num
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds _
    (Eventually.of_forall fun n => by unfold fail; positivity) hupper
  simpa using (hlim.const_mul 2)

/-- **All-orders chromatic lower bound in the two phases.** For every $n$, let $t$ be the
phase-dependent cutoff, $a=\lfloor\alpha_0(n)\rfloor$ if $\mu_{a-1}\ge n^{21/20}$ and $a-1$
otherwise, where $\mu_s=\binom ns 2^{-\binom s2}$. Let $K$ be the least number of colors for
which the expected number of unordered $t$-bounded proper colorings of the uniform graph is at
least one. Along all integers $n\to\infty$, the probability that
$K<\chi(G)+2\lceil n^{3/4}\rceil$ tends to one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§3.1, Lemmas 3.1–3.2)][heckelPanagiotou2024],
for the independent-set scale.
The two-phase cutoff and the resulting full-sequence estimates are derived here. -/
public theorem chromatic_lower_two_phases : Tendsto (fun n : ℕ =>
    (Nat.card {G : SimpleGraph (Fin n) // threshold n (phaseCap n) <
      G.chromaticNumber.toNat + 2 * ⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊} : ℝ) /
        Nat.card (SimpleGraph (Fin n))) atTop (𝓝 1) := by
  classical
  have hadd (n : ℕ) :
      (Nat.card {G : SimpleGraph (Fin n) // threshold n (phaseCap n) <
        G.chromaticNumber.toNat + 2 * budget n} : ℝ) / Nat.card (SimpleGraph (Fin n)) =
        1 - fail n := by
    let p := fun G : SimpleGraph (Fin n) => G.chromaticNumber.toNat + 2 * budget n ≤
      threshold n (phaseCap n)
    have he := Nat.card_congr (Equiv.subtypeEquivRight (fun G : SimpleGraph (Fin n) =>
      show (threshold n (phaseCap n) < G.chromaticNumber.toNat + 2 * budget n) ↔ ¬p G from
        not_le.symm))
    rw [he, fail]
    change (Nat.card {G // ¬p G} : ℝ) / _ = 1 - Nat.card {G // p G} / _
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Nat.cast_sub (Fintype.card_subtype_le _)]
    field_simp
  simpa only [hadd, sub_zero] using
    (show Tendsto (fun n => 1 - fail n) atTop (𝓝 (1 - 0)) from tendsto_const_nhds.sub fail_zero)

/-- **The chromatic lower-bound error is negligible on the gap scale.** As integer $n$ tends to
infinity, $2\lceil n^{3/4}\rceil(\log n)^3/n$ tends to zero.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The inequality or limit above is derived here as an auxiliary estimate. -/
public theorem lower_error_negligible : Tendsto (fun n : ℕ =>
    2 * (⌈(n : ℝ) ^ (3 / 4 : ℝ)⌉₊ : ℝ) * (log n) ^ 3 / n) atTop (𝓝 0) := by
  have hpoly := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)).eventuallyLE
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun n : ℕ => 4 * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) by
      simpa using hl.const_mul 4)
    (Eventually.of_forall fun n => by positivity [log_natCast_nonneg n])
  filter_upwards [hpoly, eventually_ge_atTop 1] with n hp hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := hn1.trans_lt' zero_lt_one
  have hy := Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hb : (budget n : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (3 / 4 : ℝ))]
  simp only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (log_natCast_nonneg n) 3),
    abs_of_nonneg (Real.rpow_nonneg hn0.le _)] at hp
  calc
    _ ≤ 2 * (2 * (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (1 / 8 : ℝ) / n := by gcongr
    _ = 4 * (((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) / n) := by ring
    _ = _ := by
      rw [← Real.rpow_add hn0, ← Real.rpow_sub_one hn0.ne']; norm_num

end SimpleGraph.BoundedColoring
