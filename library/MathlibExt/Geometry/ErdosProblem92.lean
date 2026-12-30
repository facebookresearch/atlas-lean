/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/ErdosProblems/92.lean` (google-deepmind/formal-conjectures, commit
bcc513da238ecb22dcbd9063aebecc08b5d6b8a6):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Lattice.Nat
import MathlibExt.Geometry.ErdosProblem92.Boxes
import MathlibExt.Geometry.ErdosProblem92.Growth
import MathlibExt.Geometry.ErdosProblem92.Peeling
import MathlibExt.Geometry.ErdosProblem92.Primes
import MathlibExt.Geometry.ErdosProblem92.Tower

/-!
# The strong form of Erdős Problem 92

The first radical layer supplies a totally real field with Boolean reduction at two.
The second uses its units to increase the degree without a corresponding increase in
root discriminant. Orienting the prime ideals gives many short translations, and the
box and pruning arguments turn them into a minimum count at one positive distance.
-/

open Filter

namespace MathlibExt.Geometry.ErdosProblem92Wanted

@[expose] public section

open Classical in
/-- Most points of `points` on one circle about `x`. -/
noncomputable def maxEquidistantPointsAt
    (x : EuclideanSpace ℝ (Fin 2)) (points : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  letI otherPoints := points.erase x
  letI distances := otherPoints.image (dist x)
  sSup (distances.image fun d ↦ (otherPoints.filter fun p ↦ dist x p = d).card)

/-- Every point sees at least `k` equidistant others. -/
def hasMinEquidistantProperty (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  A.Nonempty ∧ ∀ x ∈ A, k ≤ maxEquidistantPointsAt x A

/-- Attainable equidistance values for `n`-point sets. -/
@[nolint defsWithUnderscore]
noncomputable def possible_f_values (n : ℕ) : Set ℕ :=
  {k | ∃ (points : Finset (EuclideanSpace ℝ (Fin 2))) (_ : points.card = n),
    hasMinEquidistantProperty k points}

/-- Maximal equidistance number for `n` planar points. -/
noncomputable def f (n : ℕ) : ℕ := sSup <| possible_f_values n

/--
The strong form of Erdős Problem 92 asks whether even $f(n)<n^{O(1/\log\log n)}$, where $f(n)$ is
the largest number such that some set $A$ of $n$ points in the plane has at least $f(n)$ points of
$A$ equidistant from each $x\in A$. It is posed in Erdős Problems, Problem 92
(erdosproblems.com/92), Problem 90 citing a paper by W. Sawin (arXiv:2605.20579, unrefereed).
-/
def conjectureStrong : Prop :=
  ∃ c > 0, ∀ᶠ n in atTop, (f n : ℝ) ≤ n ^ (c / (n : ℝ).log.log)

end

open NumberField NumberField.RadicalTower Module Equidistance
open scoped ComplexConjugate

private theorem possible_le (n : ℕ) : n ∈ upperBounds (possible_f_values n) := by
  classical
  rintro k ⟨A, rfl, ⟨x, hx⟩, he⟩
  apply (he x hx).trans
  apply csSup_le'
  intro m hm
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm
  exact (Finset.card_filter_le _ _).trans Finset.card_erase_le

open Classical in
/-- **Lower bound for the equidistance number.** If, for some fixed $d$, each point of a nonempty
finite set $A$ in the plane has at least $k$ other points of $A$ at distance $d$ from it, then
$k\leq f(|A|)$, where $f(n)$ is the largest number such that some set of $n$ points in the plane has
at least $f(n)$ of its points equidistant from each of its points. -/
public theorem attained (A : Finset (EuclideanSpace ℝ (Fin 2))) (ha : A.Nonempty)
    (k : ℕ) (d : ℝ) (hk : ∀ x ∈ A, k ≤ ((A.erase x).filter fun y ↦ dist x y = d).card) :
    k ≤ f A.card := by
  apply le_csSup ⟨A.card, possible_le A.card⟩
  refine ⟨A, rfl, ha, ?_⟩
  intro x hx
  by_cases h0 : k = 0
  · exact h0 ▸ Nat.zero_le _
  obtain ⟨y, hy⟩ := Finset.card_pos.mp ((Nat.pos_of_ne_zero h0).trans_le (hk x hx))
  obtain ⟨hy', he⟩ := Finset.mem_filter.mp hy
  apply (hk x hx).trans
  unfold maxEquidistantPointsAt
  exact le_csSup (Finset.finite_toSet _).bddAbove
    (Finset.mem_image.mpr ⟨d, Finset.mem_image.mpr ⟨y, hy', he⟩, rfl⟩)

private theorem field_configuration {B M : ℕ} (hm : 0 < M) (hb : 0 < B)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (c : K ≃+* K) (i : 𝓞 K)
    (hc : ∀ x, σ (c x) = conj (σ x)) (hi : i ^ 2 = -1)
    (hd : (discr K).natAbs ≤ B ^ finrank ℚ K) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ (∃ a : ℕ, p ∣ a ^ 2 + 1) ∧ Fixed K p 4)
    (hM : M = ∏ p ∈ Q, p) :
    ∃ p k n : ℕ, Q.card * finrank ℚ K ≤ 8 * p ∧ k ≤ n ∧ k ≤ f n ∧
      2 ^ p ≤ 2 * k * (528 * B ^ 3) ^ finrank ℚ K ∧
      (n : ℝ) ≤ (16 * B * Real.sqrt M + 1) ^ finrank ℚ K := by
  let τ := RingOfIntegers.mapRingEquiv c
  have hτ : Function.Involutive τ := by
    intro x
    apply RingOfIntegers.ext
    change c (c x) = (x : K)
    apply σ.injective
    rw [hc, hc, starRingEnd_self_apply]
  have hneg : τ i = -i := by
    have hsq := congrArg (σ.comp (algebraMap (𝓞 K) K)) hi
    rw [map_pow, map_neg, map_one] at hsq
    have him : conj (σ i) = -σ i := by
      rcases eq_or_eq_neg_of_sq_eq_sq (σ i) Complex.I (hsq.trans Complex.I_sq.symm) with h | h
      · rw [h, Complex.conj_I]
      · rw [h, map_neg, Complex.conj_I]
    apply RingOfIntegers.ext
    change c (i : K) = algebraMap (𝓞 K) K (-i)
    rw [map_neg]
    apply σ.injective
    exact (hc i).trans (him.trans (map_neg σ (i : K)).symm)
  obtain ⟨S, hp, hs, he⟩ := residue_pairs τ hτ i hi hneg Q hq
  rw [← hM] at he
  obtain ⟨A, C, W, d, hd', ha, hA, hadd, hw, hC, hC', hW⟩ :=
    translation_boxes hm hb hd σ c hc S hs he
  let j := σ.comp (algebraMap (𝓞 K) K)
  obtain ⟨t, k, ht, ht', hk, hdeg⟩ := translation_minimum j
    (σ.injective.comp RingOfIntegers.coe_injective) A C W ha hA hadd hd' hw
  have hf := attained t ht k d hdeg
  refine ⟨S.card, k, t.card, hp, hf.trans (csSup_le' (possible_le t.card)), hf, ?_,
    (Nat.cast_le.mpr ht').trans hC'⟩
  have hbound : W.card ≤ 2 * k * 4 ^ finrank ℚ K := by
    apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr ha)
    exact hk.trans ((Nat.mul_le_mul_left _ hC).trans_eq (by ring))
  apply hW.trans
  apply le_trans (Nat.mul_le_mul_right _ hbound)
  rw [mul_assoc, ← mul_pow, show 4 * (132 * B ^ 3) = 528 * B ^ 3 by ring]

/--
**Negation of the strong form of Erdős Problem 92, as a statement.** This is the negation of
`conjectureStrong`: for every $c > 0$ there are infinitely many $n$ with $f(n) > n^{c/\log\log n}$,
where $f(n)$ is the largest number such that some set $A$ of $n$ points in the plane has at least
$f(n)$ points of $A$ equidistant from each $x\in A$.

As of 7 December 2026, the question that this negation answers is posed in Erdős Problems, Problem
92 (erdosproblems.com/92),
Problem 90 citing a paper by W. Sawin (arXiv:2605.20579v1, unrefereed). This Lean statement
is not settled by the sources quoted here.

The proof here is independent of those sources.

Source: Erdős Problems #92, https://www.erdosproblems.com/92; W. Sawin, An explicit lower bound for
the unit distance problem, arXiv:2605.20579v1 (2026, unrefereed),
https://arxiv.org/abs/2605.20579v1; Alon, Bloom, Gowers, Litt, Sawin, Shankar, Tsimerman, Wang,
Wood, Remarks on the disproof of the unit distance conjecture, arXiv:2605.20695v1 (2026,
unrefereed), https://arxiv.org/abs/2605.20695v1.
-/
public theorem conjectureStrong_refuted : ¬ conjectureStrong := by
  rintro ⟨c, hc, he⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp he
  obtain ⟨r, hr, hscale⟩ := choose_scale hc n₀
  obtain ⟨S, hS, hb, hi, hD, hl⟩ := small_radicands r (by omega)
  let D := ∏ p ∈ S, p * (p % 8)
  have hB : 0 < 4 * D := Nat.mul_pos (by decide) hD
  obtain ⟨Q, hQ, hq, hM, hl'⟩ := small_primes r (4 * D) (by omega) hB hl
  obtain ⟨F, _, _, _, hF, hd, h₂, hf⟩ := real_base (fun p ↦ p * (p % 8)) S hb hi
  obtain ⟨K, _, _, σ, τ, i, hτ, hi', hk, hdisc, hfix⟩ := unit_layer h₂ hd hf
  have hdk : (discr K).natAbs ≤ (4 * D) ^ finrank ℚ K := Nat.le_of_dvd (by positivity) hdisc
  obtain ⟨p, k, n, hp, hkn, hfn, hm, hu⟩ := field_configuration hM hB σ τ i hτ hi' hdk Q (by
    intro q h
    obtain ⟨hq', ho, hnd, ha⟩ := hq q h
    exact ⟨hq', ho, ha, hfix q hq' hnd⟩) rfl
  rw [hQ] at hp
  rw [hF, hS] at hk
  obtain ⟨hle, hlt⟩ := hscale _ _ _ _ _ _ hk hp hB hM hl hl' hkn hm hu
  exact (not_lt_of_ge ((Nat.cast_le.mpr hfn).trans (hn₀ n hle))) hlt

end MathlibExt.Geometry.ErdosProblem92Wanted
