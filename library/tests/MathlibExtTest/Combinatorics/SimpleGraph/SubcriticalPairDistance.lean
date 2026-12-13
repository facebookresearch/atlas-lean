/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SubcriticalPairDistance
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Distance and reachability of a fixed pair on four vertices -/

noncomputable section
open Finset MeasureTheory Filter Topology unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound MathlibExt.Combinatorics.SubcriticalPairDistance
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.SubcriticalPairDistance

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw fun _ : Pair 4 ↦ half
private abbrev S := Finset (Pair 4)
private def bits (s : S) (e : Pair 4) := decide (e ∈ s)
private def g (s : S) := pairGraph (bits s)
private instance (s : S) : DecidableRel (g s).Adj := fun i j ↦
  if h : i = j then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if e : (⟨{i, j}, card_pair h⟩ : Pair 4) ∈ s then isTrue ⟨h, decide_eq_true e⟩
    else isFalse (fun ⟨_, on⟩ ↦ e (of_decide_eq_true on))
private def code (s : S) : ℕ :=
  if ¬ (g s).Reachable 0 1 then 0 else if (g s).Adj 0 1 then 1
    else if ∃ z, (g s).Adj 0 z ∧ (g s).Adj z 1 then 2 else 3
private lemma code_eq (s : S) : code s = (g s).dist 0 1 := by
  let G := g s
  have common : (G.commonNeighbors 0 1).Nonempty ↔ ∃ z, G.Adj 0 z ∧ G.Adj z 1 := by
    simp only [Set.Nonempty, SimpleGraph.mem_commonNeighbors]; exact exists_congr fun z ↦
      and_congr_right (fun _ ↦ G.adj_comm 1 z)
  by_cases r : G.Reachable 0 1
  · have pos : G.dist 0 1 ≠ 0 := mt r.dist_eq_zero_iff.mp (by decide)
    obtain ⟨q, simple, eq⟩ := r.exists_path_of_dist
    have bound := simple.length_lt; simp only [Fintype.card_fin, eq] at bound
    have two : G.dist 0 1 = 2 ↔ ¬ G.Adj 0 1 ∧ ∃ z, G.Adj 0 z ∧ G.Adj z 1 := by
      rw [← show G.edist 0 1 = 2 ↔ G.dist 0 1 = 2 by rw [← r.coe_dist_eq_edist]; norm_cast,
        G.edist_eq_two_iff, common]; simp
    change (if ¬ G.Reachable 0 1 then 0 else if G.Adj 0 1 then 1 else
      if ∃ z, G.Adj 0 z ∧ G.Adj z 1 then 2 else 3) = G.dist 0 1
    by_cases a : G.Adj 0 1
    · simp [r, a, G.dist_eq_one_iff_adj.mpr a]
    · have one := mt G.dist_eq_one_iff_adj.mp a; by_cases b : ∃ z, G.Adj 0 z ∧ G.Adj z 1
      · simp [r, a, b, two.mpr ⟨a, b⟩]
      · have h : G.dist 0 1 ≠ 2 := fun e ↦ b (two.mp e).2; simp [r, a, b]; omega
  · exact (show code s = 0 by simp [code, show ¬ (g s).Reachable 0 1 from r]).trans
      (G.dist_eq_zero_of_not_reachable r).symm
private def layer (d : ℕ) := (univ : Finset (Pair 4)).powerset.filter fun s ↦ code s = d
private lemma counts : (layer 0).card = 16 ∧ (layer 1).card = 32 ∧ (layer 2).card = 14 ∧
    (layer 3).card = 2 ∧ (layer 4).card = 0 := by decide +kernel
private lemma atom (k : ℕ) :
    μ.real {w | (pairGraph w).dist 0 1 = k} = ((layer k).card : ℝ) / 64 := by
  classical
  have eq : {w : Pair 4 → Bool | (pairGraph w).dist 0 1 = k} =
      (↑((layer k).image bits) : Set _) := by
    ext w; constructor
    · intro h; let s := univ.filter fun e ↦ w e = true
      have e : bits s = w := by funext i; cases c : w i <;> simp [bits, s, c]
      refine mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, e⟩
      rw [code_eq]; change (pairGraph (bits s)).dist 0 1 = k; rw [e]; exact h
    · intro h; obtain ⟨s, hs, rfl⟩ := mem_image.mp h
      exact (code_eq s).symm.trans (mem_filter.mp hs).2
  have inj : Function.Injective bits := by
    intro a b h; ext i; have e := congrFun h i; simpa [bits] using e
  have one (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have e (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
    simp only [e, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [eq, ← sum_measureReal_singleton]; simp [one, card_image_of_injective _ inj, div_eq_mul_inv]
private lemma finite_shell (j : ℕ) :
    shell (0 : Fin 4) 1 half (j + 1) = (layer (j + 1)).card / (64 : ℝ) := by
  rw [← atom]; unfold shell; congr 1; ext w; constructor
  · exact And.right
  · intro h; exact ⟨SimpleGraph.Reachable.of_dist_ne_zero (by rw [h]; omega), h⟩

-- Unreachable has probability 1/4; the conditional law is not the unconditional
-- law with mass silently assigned to zero. Two- and three-step paths can coexist.
example : connection (0 : Fin 4) 1 half = 3 / 4 ∧
    (∫ w, ((pairGraph w).dist 0 1 : ℝ) ∂μ) / connection (0 : Fin 4) 1 half = 11 / 8 ∧
    (∫ w, (({z | (pairGraph w).Reachable 0 z} : Set (Fin 4)).ncard : ℝ) ∂μ) = 13 / 4 := by
  have ⟨m, d⟩ := distance_sums (0 : Fin 4) 1 (by decide) half
  simp_rw [finite_shell] at m d
  norm_num [sum_range_succ, counts.2.1, counts.2.2.1, counts.2.2.2.1, counts.2.2.2.2] at m d
  rw [rooted_mean 0 1 (by decide) half, m]; refine ⟨rfl, ?_, ?_⟩
  · rw [d]; norm_num
  · norm_num


-- For the test sequence p_N = 1/(2(N+1)), asymptotic to 1/(2N), a connected pair has asymptotic
-- probability 1/4 of distance two and conditional mean two. The unconditional connection
-- probability tends to zero, but N times that probability tends to one.
example : ∃ p : ℕ → I, ∃ x y : (n : ℕ) → Fin (n + 2),
    (∀ n, x n ≠ y n) ∧ Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) * connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ shell (x n) (y n) (p (n + 2)) 2 / connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 (1 / 4)) ∧
    Tendsto (fun n ↦ (∫ w, ((pairGraph w).dist (x n) (y n) : ℝ)
      ∂randomSubsetLaw (fun _ : Pair (n + 2) ↦ p (n + 2))) / connection (x n) (y n) (p (n + 2)))
      atTop (𝓝 2) := by
  let p (n : ℕ) : I := ⟨(1 / (n + 1 : ℝ)) / 2, by positivity, by
    have z : 1 / (n + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith⟩
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop (𝓝 (1 / 2)) := by
    simpa [p, div_eq_mul_inv, mul_assoc] using (tendsto_natCast_div_add_atTop (1 : ℝ)).div_const 2
  let x (n : ℕ) : Fin (n + 2) := 0
  let y (n : ℕ) : Fin (n + 2) := 1
  have ne (n) : x n ≠ y n := by simp [x, y]
  have b := conditional_distance p (1 / 2) h (by norm_num) (by norm_num) x y ne 1
  have a := connection_limit p (1 / 2) h (by norm_num) x y ne
  norm_num at a b
  exact ⟨p, x, y, ne, a, b⟩

end MathlibExtTest.SubcriticalPairDistance
