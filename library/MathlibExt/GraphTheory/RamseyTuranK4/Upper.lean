/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.GraphTheory.RamseyTuranK4.Support
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Ramsey–Turán upper bound for the four-clique

A bounded uniform partition loses few edges outside its dense regular pairs. The independence
number controls both the appearance of regular triangles and the density inside each pair.
-/

open Filter Finset SimpleGraph SzemerediRegularity

namespace MathlibExt.GraphTheory.RamseyTuranK4

private theorem card_le_twice_parts_mul {n : ℕ} {P : Finpartition (univ : Finset (Fin n))}
    (he : P.IsEquipartition) {u : Finset (Fin n)} (hu : u ∈ P.parts) :
    n ≤ #P.parts * (2 * #u) := by
  have hu0 := (P.nonempty_of_mem_parts hu).card_pos
  calc
    n = ∑ v ∈ P.parts, #v := by simp [P.sum_card_parts]
    _ ≤ ∑ _v ∈ P.parts, 2 * #u := by
      refine sum_le_sum fun v hv ↦ ?_
      have hl := he.average_le_card_part hu
      have ht := he.card_part_le_average_add_one hv
      omega
    _ = _ := by simp

open Classical in
/-- **Ramsey–Turán upper bound for the four-clique.** For every $\varepsilon>0$ there is a
$\delta>0$ such that, for all sufficiently large $n$, every graph on $n$ vertices having no
four-clique and independence number at most $\delta n$ has at most $(1/8+\varepsilon)n^2$ edges.

Source: [J. Fox, P.-S. Loh and Y. Zhao, *The critical window for the classical Ramsey–Turán
problem* (Theorem 1.1 and §2)][foxLohZhao2015criticalWindow]. -/
public theorem upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ (n : ℕ) in atTop, ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
      (G.indepNum : ℝ) ≤ δ * n → (G.edgeFinset.card : ℝ) ≤ (1 / 8 + ε) * n ^ 2 := by
  let η := min (ε / 2) 1
  let r := η / 8
  let k := ⌈4 / η⌉₊
  let M := bound r k
  let c := (1 - 2 * r) * r ^ 3
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hη₁ : η ≤ 1 := min_le_right ..
  have hηε : η ≤ ε / 2 := min_le_left ..
  have hr : 0 < r := div_pos hη (by norm_num)
  have hc : 0 < c := mul_pos (by dsimp [r]; linarith) (pow_pos hr _)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (bound_pos r k)
  let δ := min (c / (4 * M)) (ε / (2 * (M : ℝ) ^ 2))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 k)] with n hn
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 k).trans hn)
  have npos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have finNonempty : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn0
  intro G hg ha
  obtain ⟨P, he, hl, hm, hu⟩ := szemeredi_regularity G hr
    (show k ≤ Fintype.card (Fin n) by simpa using (le_max_right 1 k).trans hn)
  have hm' : (#P.parts : ℝ) ≤ M := by exact_mod_cast hm
  have hs (u) (hu' : u ∈ P.parts) : (G.indepNum : ℝ) < c * #u := by
    have h : (n : ℝ) ≤ (M : ℝ) * (2 * #u) := by
      exact_mod_cast (card_le_twice_parts_mul he hu').trans (Nat.mul_le_mul_right _ hm)
    have hd := (le_div_iff₀ (by positivity : 0 < 4 * (M : ℝ))).mp (min_le_left _ _ : δ ≤ _)
    have hcn : 0 < c * n := mul_pos hc npos
    have hs' := mul_le_mul_of_nonneg_left h hc.le
    have hd' := mul_le_mul_of_nonneg_right hd npos.le
    by_contra! hneg
    have hh := mul_le_mul_of_nonneg_right (hneg.trans ha) (by positivity : 0 ≤ 4 * (M : ℝ))
    nlinarith only [hh, hs', hd', hcn]
  have hb := reduced_edges_le P G r hg hs
  have hk : 4 / η ≤ (#P.parts : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hl)
  have hlose := regularityReduced_edges_card_aux hη he hu hk
  have heq : 2 * r = η / 4 := by dsimp [r]; ring
  rw [heq, Fintype.card_fin] at hb
  have hb' : (8 : ℝ) * #(G.regularityReduced P r (η / 4)).edgeFinset ≤
      (n : ℝ) ^ 2 + 6 * (#P.parts : ℝ) ^ 2 * G.indepNum * n := by exact_mod_cast hb
  have herr : (#P.parts : ℝ) ^ 2 * G.indepNum * n ≤ (ε / 2) * n ^ 2 := by
    have hd := (le_div_iff₀ (by positivity : 0 < 2 * (M : ℝ) ^ 2)).mp (min_le_right _ _ : δ ≤ _)
    calc
      _ ≤ (M : ℝ) ^ 2 * (δ * n) * n := by gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg (n : ℝ))]
  simp only [Fintype.card_fin, Nat.cast_pow] at hlose
  change 2 * ((#G.edgeFinset : ℝ) - #(G.regularityReduced P r (η / 4)).edgeFinset) < _ at hlose
  nlinarith only [hb', hlose, herr, mul_le_mul_of_nonneg_right hηε (sq_nonneg (n : ℝ)),
    mul_nonneg hε.le (sq_nonneg (n : ℝ))]

end MathlibExt.GraphTheory.RamseyTuranK4
