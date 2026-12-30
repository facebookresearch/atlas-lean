/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.SmallDNF.Levels
public import CSLibExt.Computability.Complexity.SmallDNF.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Few-term DNFs for bounded-depth circuits

Use short certificates up to each successive depth, ending with a constant output on
each surviving cube. The number of terms counts the surviving cubes and a truth table
on the exceptional restrictions at each stage.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Circuits Cslib.Logic.LegacyPL.ResK

/-- **Few-term DNF for a bounded-depth circuit.** A circuit on $n\ge1$ inputs with NOT gates
and AND/OR gates of arbitrary positive fan-in, of size $s$ counting the input nodes and depth
at most $d\ge1$, admits an equivalent DNF on the same variables with at most $P(n)s2^{n(1-\mu)}$
terms. Here $P$ is a polynomial for fixed depth, and $\mu$ is at least the reciprocal of
$[K(\log_2(s/n)+d\log_2 d)]^{d-1}$ for an absolute positive constant $K$.

Source: R. Chen, V. Kabanets, A. Kolokolova, R. Shaltiel and D. Zuckerman, *Mining Circuit
Lower Bound Proofs for Meta-Algorithms*, Computational Complexity 24 (2015),
[authors' copy](https://www.cs.mun.ca/~kol/papers/shrink-journal.pdf), §3.2, Lemma 3.1, p. 16;
R. Impagliazzo, W. Matthews and R. Paturi, *A Satisfiability Algorithm for AC0*, SODA 2012,
read as [arXiv:1107.3127v1](https://arxiv.org/abs/1107.3127v1) (2011), Theorem 1.2; both for the
term bound. Neither source states the nontrivial range $s\le2^{\varepsilon n^{1/d}}$ for the term
count. -/
public theorem exists_small_dnf_for_ac0 :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, 1 ≤ d → ∃ P : Polynomial ℕ,
      ∀ (n : ℕ), 1 ≤ n → ∀ C : Circuit acSignature n 1, C.depth ≤ d →
        (∀ j : Fin C.size, match (C.program.lines j).op with
          | .not => True
          | .and k | .or k => 0 < k
          | _ => False) →
        let s : ℝ := (n + C.size : ℕ)
        ∃ (μ : ℝ) (F : DNF),
          1 / (K * (Real.logb 2 (s / n) + d * Real.logb 2 d)) ^ (d - 1) ≤ μ ∧
          (∀ term ∈ F, ∀ l ∈ term, l.1 < n) ∧
          (∀ a : ℕ → Bool, F.Satisfies a ↔ C.eval acInterpretation (fun i => a i) 0 = true) ∧
          (F.card : ℝ) ≤ P.eval n * s * (2 : ℝ) ^ ((n : ℝ) * (1 - μ)) := by
  refine ⟨257 * ((2 : ℝ) ^ 33) ^ 2, by positivity, fun d hd =>
    ⟨Polynomial.C (2 * (d + 1)), ?_⟩⟩
  intro n hn C hc ha s
  have hs : (n : ℝ) ≤ s := by unfold s; exact_mod_cast Nat.le_add_right n C.size
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hd₁ : d = 1
  · subst d
    obtain ⟨F, hF, hl, he⟩ := SmallDNF.cover_one ha hc
    refine ⟨1, F, by simp, hl, by simpa only [Finset.mem_univ, true_and] using he, ?_⟩
    have hF' : (F.card : ℝ) ≤ n + 1 := by exact_mod_cast hF
    rw [Polynomial.eval_C]
    norm_num
    linarith
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨k, r, hk, hr, hsize, hb⟩ := SmallDNF.parameters hn (Nat.le_add_right n C.size) hd₂
  obtain ⟨F, hF, hl, he⟩ := SmallDNF.cover_levels (C := C) (t := d - 1) ha (by omega) hk hr hsize
  let μ : ℝ := 1 / (257 * ((2 : ℝ) ^ 33) ^ 2 * (Real.logb 2 (s / n) + d * Real.logb 2 d)) ^ (d - 1)
  refine ⟨μ, F, le_rfl, hl, by simpa only [Finset.mem_univ, true_and] using he, ?_⟩
  have hF' : (F.card : ℝ) ≤ (2 : ℝ) ^ (n - r : ℕ) * (d + 1) := by
    rw [show d - 1 + 2 = d + 1 by omega] at hF
    exact_mod_cast hF
  let E := (2 : ℝ) ^ ((n : ℝ) * (1 - μ))
  have hE : 0 ≤ E := by unfold E; positivity
  have hpow : (2 : ℝ) ^ (n - r : ℕ) ≤ 2 * E := hb
  rw [Polynomial.eval_C, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  calc
    _ ≤ 2 * E * (d + 1) := hF'.trans (mul_le_mul_of_nonneg_right hpow (by positivity))
    _ = 2 * (d + 1 : ℝ) * 1 * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hn'.trans hs)
      (by positivity)) hE

end Cslib.Complexity.Classes
