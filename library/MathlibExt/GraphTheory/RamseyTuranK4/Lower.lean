/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.RamseyTuranK4.Critical
import MathlibExt.GraphTheory.RamseyTuranK4.Parameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative lower bound at the critical edge density

The finite construction and the logarithmic parameter estimates apply simultaneously to
both parities of the number of vertices.
-/

open Filter Real

namespace MathlibExt.GraphTheory.RamseyTuranK4

open Classical in
/-- **Critical-density lower bound.** For all sufficiently large $n$, there is a four-clique-free
graph on $n$ vertices with at least $n^2/8$ edges and independence number at most
$1536 n (\log\log n)^{3/2}/\sqrt{\log n}$.

Source: [J. Fox, P.-S. Loh and Y. Zhao, *The critical window for the classical Ramsey–Turán
problem* (Theorem 1.9)][foxLohZhao2015criticalWindow]. The constant here is explicit. -/
public theorem quantitative_lower : ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
    (G.indepNum : ℝ) ≤ 1536 * (log (log n)) ^ (3 / 2 : ℝ) / (log n) ^ (1 / 2 : ℝ) * n ∧
    (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card := by
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_parameters] with n hn hparams
  obtain ⟨h, μ, δ, hh, hlo, hhi, hδ, hδ₁, hcap, hind, hM, hcoeff⟩ := hparams
  let m := n / 2
  let b := n % 2
  have hb : b ≤ 1 := by dsimp [b]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have hsize : 2 * m + b = n := by dsimp [m, b]; omega
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n 2
  let rate := (log (log n)) ^ (3 / 2 : ℝ) / (log n) ^ (1 / 2 : ℝ)
  change δ ≤ 128 * rate at hcoeff
  have hrate : 0 ≤ rate := by linarith
  obtain ⟨G, hg, hi, he⟩ := finite_lower hm hb hh hlo hhi hδ hδ₁ hcap hind hM
  have hres : ∃ H : SimpleGraph (Fin (2 * m + b)), H.CliqueFree 4 ∧
      (H.indepNum : ℝ) ≤ 1536 * rate * n ∧ ((2 * m + b : ℕ) : ℝ) ^ 2 / 8 ≤ H.edgeFinset.card := by
    refine ⟨G, hg, hi.trans ?_, he⟩
    calc 12 * δ * (m : ℝ) ≤ 12 * (128 * rate) * n := by gcongr
         _ = _ := by ring
  rw [hsize] at hres
  simpa only [rate, mul_div_assoc] using hres

end MathlibExt.GraphTheory.RamseyTuranK4
