/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuran
public import Mathlib.Analysis.Asymptotics.Theta
-- The embedded planar lower bound also covers two ambient dimensions.
import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
import Mathlib.MeasureTheory.Measure.Real

/-! # Continuous Turán numbers of nonempty open patterns

Slice the pattern in its first two coordinates through a rational point. Translating the
embedded planar slice in the other coordinates preserves all coordinate gaps, so even the
rational part of the pattern contains a pattern with the existing planar-slice lower bound.
See [Geneson, Corollary 5.8, p. 26](https://math.colgate.edu/~integers/y1/y1.pdf#page=26).
-/

namespace MetaMathlibExt

open Set MeasureTheory

private lemma contains_rational_slice (k : ℕ) {P : Set (Fin (k + 2) → ℝ)}
    (hP : IsOpen P) (hne : P.Nonempty) :
    ∃ Q : Set (ℝ × ℝ), IsOpen Q ∧ Q.Nonempty ∧
      ContainsPatternD {p ∈ P | ∀ i, ∃ q : ℚ, p i = q} (rationalPattern k Q) := by
  have dense := DenseRange.piMap (fun _ : Fin (k + 2) ↦ (Rat.denseRange_cast (𝕜 := ℝ)))
  obtain ⟨q, hq⟩ := dense.exists_mem_open hP hne
  let slice (z : ℝ × ℝ) (i : Fin (k + 2)) := if i = 0 then z.1 else if i = 1 then z.2 else ↑(q i)
  have cont : Continuous slice := by
    apply continuous_pi; intro i
    by_cases h₀ : i = 0
    · simpa only [slice, ite_eq_left h₀] using
        (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    by_cases h₁ : i = 1
    · simpa only [slice, ite_eq_right h₀, ite_eq_left h₁] using
        (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    simpa only [slice, ite_eq_right h₀, ite_eq_right h₁] using
      (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (q i : ℝ))
  let Q := slice ⁻¹' P
  have hpoint : slice ((q 0 : ℝ), (q 1 : ℝ)) = fun i ↦ (q i : ℝ) := by
    funext i; by_cases h₀ : i = 0 <;> by_cases h₁ : i = 1 <;> simp [slice, h₀, h₁]
  refine ⟨Q, hP.preimage cont, ⟨((q 0 : ℝ), (q 1 : ℝ)), by
    change slice _ ∈ P; rw [hpoint]; exact hq⟩, ?_⟩
  let offset (i : Fin (k + 2)) : ℚ := if 2 ≤ i.val then q i else 0
  refine ⟨fun i x ↦ x + (offset i : ℝ), fun _ _ _ _ _ _ ↦ by linarith, ?_⟩
  intro p hp
  refine ⟨?_, fun i ↦ ?_⟩
  · have hmem : slice (p 0, p 1) ∈ P := hp.1
    convert hmem using 1; funext i
    by_cases h₀ : i = 0
    · subst i; simp [slice, offset]
    by_cases h₁ : i = 1
    · subst i; simp [slice, offset]
    have hi : 2 ≤ i.val := by
      have hzero : i.val ≠ 0 := fun h ↦ h₀ (Fin.ext h)
      have hone : i.val ≠ 1 := fun h ↦ h₁ (Fin.ext (by simpa using h))
      omega
    simp [slice, offset, h₀, h₁, hi, hp.2.1 i hi]
  · obtain ⟨r, hr⟩ := hp.2.2 i
    exact ⟨r + offset i, by simp [hr]⟩

private lemma theta_of_slice (k : ℕ) {Q : Set (ℝ × ℝ)} (hQ : IsOpen Q) (hne : Q.Nonempty)
    {P : Set (Fin (k + 2) → ℝ)} (h : ContainsPatternD P (rationalPattern k Q)) :
    (fun n : ℝ ↦ opxD (k + 2) n P) =Θ[Filter.atTop] (fun n : ℝ ↦ n ^ (k + 2)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound (8 * Real.exp 4) ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with n hn
    simp only [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (pow_nonneg hn _), one_mul]
    apply (opxD_le_iff (pow_nonneg hn _)).2
    intro S _ hs _
    have hvol := measureReal_mono (μ := volume) hs isCompact_Icc.measure_ne_top
    simpa [measureReal_def, Real.volume_Icc_pi_toReal (show (0 : Fin (k + 2) → ℝ) ≤
      (fun _ ↦ n) from fun _ ↦ hn)] using hvol
  · filter_upwards [dimension_lower k hQ hne, Filter.eventually_ge_atTop (0 : ℝ)] with n hl hn
    rw [Real.norm_of_nonneg (opxD_nonneg ..), Real.norm_of_nonneg (pow_nonneg hn _)]
    have hb := hl.trans (opxD_mono_of_containsPatternD n h)
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < 8 * Real.exp 4 by positivity)).mp hb

/-- **Nonempty open patterns in dimension at least two.** Let $d \ge 2$, let
$P \subseteq \mathbb{R}^d$ be a nonempty open set, and let $Q_P$ be the set of points of $P$ all
of whose coordinates are rational. Then, as the real number $n \to \infty$,
$\mathrm{opx}(n, P, d) = \Theta(n^d)$ and $\mathrm{opx}(n, Q_P, d) = \Theta(n^d)$.

The paper states this without the hypotheses $P \neq \emptyset$ and $d \ge 2$; both are needed:
$\mathrm{opx}(n, \emptyset, d) = 0$, and for $d = 1$ the interval $P = (0, 1)$ has
$\mathrm{opx}(n, P, 1) \le 1$, since a $P$-free open set $S$ has Lebesgue measure at most $1$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 5.8
(`integers-2024-A1-cor-5-8`). -/
public theorem opxD_open_isTheta {d : ℕ} (hd : 2 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsOpen P) (hne : P.Nonempty) :
    (fun n : ℝ => opxD d n P) =Θ[Filter.atTop] (fun n : ℝ => n ^ d) ∧
      (fun n : ℝ => opxD d n {p ∈ P | ∀ i, ∃ q : ℚ, p i = q}) =Θ[Filter.atTop]
        (fun n : ℝ => n ^ d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨Q, hQ, hQne, f, hgap, hmap⟩ := contains_rational_slice k hP hne
  exact ⟨theta_of_slice k hQ hQne ⟨f, hgap, fun p hp ↦ (hmap p hp).1⟩,
    theta_of_slice k hQ hQne ⟨f, hgap, hmap⟩⟩

end MetaMathlibExt
