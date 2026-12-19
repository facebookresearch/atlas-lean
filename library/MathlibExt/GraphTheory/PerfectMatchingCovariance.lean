/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The theorem statement, the marginal-sum calculation and the positive-support calculation are
adapted from OpenAI, openai/math, revision 3344da59991ed94f9ba711217b29c1d760badfa6,
lean/OAI/Combinatorics/PerfectMatching/ (Covariance.lean, MatchingCovariance.lean and
Entropy.lean).
Authors: OpenAI. The cited files name no copyright holder. Licensed under the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
-/

module

public import MathlibExt.Combinatorics.Matching.PerfectMatching
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Normalized covariance of perfect matchings

Each positive-marginal coordinate contributes one minus its marginal to the trace. The total
marginal mass is the number of labels in a perfect matching, found by counting both endpoints.
-/

public section

namespace EndpointMapMultigraph

open Finset Matrix

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype E] in
private theorem matching_card {a b : E → V} {M : Finset E} (h : IsLabelledPerfectMatching a b M)
    {m : ℕ} (hn : Fintype.card V = 2 * m) : M.card = m := by
  classical
  have fibre (g : E → V) : (∑ v, (M.filter fun e ↦ g e = v).card) = M.card :=
    (card_eq_sum_card_fiberwise (f := g) (fun _ _ ↦ mem_univ _)).symm
  have count : (∑ v, degreeWithin a b M v) = Fintype.card V := by
    simp [isLabelledPerfectMatching_iff.mp h]
  simp only [degreeWithin, sum_add_distrib, fibre] at count
  omega

-- The indicator is idempotent, so the squared fluctuation is affine in the indicator.
private theorem normalized_variance {Ω : Type*} [Fintype Ω] (p I : Ω → ℝ) {q : ℝ}
    (hp : ∑ i, p i = 1) (hq : ∑ i, p i * I i = q) (hqpos : 0 < q)
    (hI : ∀ i, I i = 0 ∨ I i = 1) :
    ∑ i, p i * (((I i - q) / Real.sqrt q) * ((I i - q) / Real.sqrt q)) = 1 - q := by
  apply mul_right_cancel₀ hqpos.ne'
  rw [Finset.sum_mul]
  calc
    _ = ∑ i, (p i * I i * (1 - 2 * q) + p i * (q * q)) := by
      apply sum_congr rfl
      intro i _
      have hs := Real.sq_sqrt hqpos.le
      have hne := (Real.sqrt_pos.mpr hqpos).ne'
      rcases hI i with hi | hi <;> rw [hi] <;> field_simp <;> rw [hs] <;> ring
    _ = _ := by rw [sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hq, hp]; ring

open Classical in
/-- **Trace of the normalized perfect-matching covariance.** For any probability law on the
labelled perfect matchings of a finite loopless multigraph on $2m$ vertices, let $x_e$ be the
probability of selecting label $e$. On the $s$ labels with $x_e>0$, the random vector with
coordinates $(\mathbf{1}_{e\in M}-x_e)/\sqrt{x_e}$ has positive semidefinite covariance and
trace $s-m$.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*,
[Appendix B.3, Eq. (77), p. 41](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=41) (not read; unverified),
computes the trace for an entropy-maximizing law. The statement for an arbitrary law is proved
here. Looplessness is retained to match the paper's graph convention; counting both endpoint
incidences already excludes loops from a perfect matching. -/
theorem labelledPerfectMatching_covariance_trace (a b : E → V) (_loopless : ∀ e, a e ≠ b e)
    {m : ℕ} (hn : Fintype.card V = 2 * m)
    (p : {M : Finset E // IsLabelledPerfectMatching a b M} → ℝ)
    (hp : ∀ M, 0 ≤ p M) (hprob : ∑ M, p M = 1) :
    let x (e : E) := ∑ M, p M * labelledEdgeIndicator M.val e
    let z (M : {M : Finset E // IsLabelledPerfectMatching a b M}) (e : {e // 0 < x e}) :=
      (labelledEdgeIndicator M.val e.val - x e.val) / Real.sqrt (x e.val)
    let C := ∑ M, p M • Matrix.vecMulVec (z M) (z M)
    C.PosSemidef ∧ C.trace = (Fintype.card {e // 0 < x e} : ℝ) - m := by
  intro x z C
  constructor
  · apply posSemidef_sum
    intro M _
    apply PosSemidef.smul _ (hp M)
    simpa using posSemidef_vecMulVec_self_star (z M)
  have marginal_nonneg (e : E) : 0 ≤ x e := sum_nonneg fun M _ ↦
    mul_nonneg (hp M) (by by_cases h : e ∈ M.val <;> simp [h])
  have total : ∑ e, x e = (m : ℝ) := by
    dsimp only [x]
    rw [sum_comm]
    have mass (M : {M : Finset E // IsLabelledPerfectMatching a b M}) :
        (∑ e, labelledEdgeIndicator M.val e) = m := by
      have entry (e : E) : labelledEdgeIndicator M.val e = if e ∈ M.val then 1 else 0 := by
        by_cases h : e ∈ M.val <;> simp [h]
      simp [entry, matching_card M.property hn]
    simp_rw [← mul_sum, mass]
    rw [← sum_mul, hprob, one_mul]
  have outside : (∑ e : {e // ¬0 < x e}, x e.val) = 0 :=
    sum_eq_zero fun e _ ↦ le_antisymm (le_of_not_gt e.property) (marginal_nonneg _)
  have supported := Fintype.sum_subtype_add_sum_subtype (fun e ↦ 0 < x e) x
  rw [outside, add_zero, total] at supported
  have diag (e : {e // 0 < x e}) : C e e = 1 - x e.val := by
    dsimp only [C]
    rw [Matrix.sum_apply]
    apply normalized_variance p (fun M ↦ labelledEdgeIndicator M.val e.val) hprob rfl e.property
    intro M
    by_cases h : e.val ∈ M.val <;> simp [h]
  change (∑ e, C e e) = _
  simp_rw [diag]
  rw [sum_sub_distrib, supported]
  simp

end EndpointMapMultigraph
