/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Packing Lipschitz densities by prescribing separated peaks -/

namespace InformationTheory

open MeasureTheory

-- The extra index contributes zero, so the envelope is nonnegative even for the empty word.
private theorem exists_peak_envelope {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (a : Fin n → X) (o : X) {r : ℝ} (hr : 0 ≤ r)
    (ho : ∀ i, r ≤ dist o (a i))
    (ha : ∀ i j, i ≠ j → r ≤ dist (a i) (a j)) (s : Fin n → Bool) :
    ∃ g : X → ℝ, LipschitzWith 1 g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ r) ∧
      g o = 0 ∧ ∀ i, g (a i) = if s i then r else 0 := by
  classical
  let cone : Option (Fin n) → X → ℝ
    | none, _ => 0
    | some i, x => if s i then r - dist x (a i) else 0
  let g := fun x : X =>
    Finset.univ.sup' Finset.univ_nonempty (fun k : Option (Fin n) => cone k x)
  have small (k : Option (Fin n)) (x : X) : cone k x ≤ g x :=
    Finset.le_sup' (fun j => cone j x) (Finset.mem_univ k)
  have nonneg (x : X) : 0 ≤ g x := small none x
  have upper (x : X) : g x ≤ r := by
    refine Finset.sup'_le _ _ fun k _ => ?_
    cases k with
    | none => exact hr
    | some i =>
      cases h : s i <;> simp [cone, h, hr, dist_nonneg]
  have step (x y : X) : g x ≤ g y + dist x y := by
    refine Finset.sup'_le _ _ fun k _ => ?_
    suffices cone k x ≤ cone k y + dist x y from
      this.trans (add_le_add_left (small k y) _)
    cases k with
    | none => simp [cone, dist_nonneg]
    | some i =>
      have ht := dist_triangle y x (a i)
      rw [dist_comm y x] at ht
      cases h : s i <;> simp [cone, h, dist_nonneg]; linarith
  have hlip : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    apply abs_le.mpr
    have hxy := step x y
    have hyx := step y x
    rw [dist_comm y x] at hyx
    constructor <;> linarith
  refine ⟨g, hlip, fun x => ⟨nonneg x, upper x⟩, ?_, ?_⟩
  · apply le_antisymm _ (nonneg o)
    refine Finset.sup'_le _ _ fun k _ => ?_
    cases k with
    | none => exact le_rfl
    | some i =>
      cases h : s i <;> simp [cone, h, ho i]
  · intro i
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun k _ => ?_
      cases k with
      | none => cases h : s i <;> simp [cone, hr]
      | some j =>
        by_cases he : j = i
        · subst j
          simp [cone]
        · have hd := ha i j (Ne.symm he)
          cases hi : s i <;> cases hj : s j <;>
            simp [cone, hj, hr, hd, dist_nonneg]
    · simpa [cone] using small (some i) (a i)

private theorem anchor_or_site {u v r : ℝ} (h : |u - v| = r) :
    r / 2 ≤ |u| ∨ r / 2 ≤ |v| := by
  have ht : |u - v| ≤ |u| + |v| := by simpa using abs_sub_le u 0 v
  by_cases hu : r / 2 ≤ |u|
  · exact Or.inl hu
  · exact Or.inr (by linarith)

/-- **Separated sites give exponentially many Lipschitz probability densities.**
Let `μ` be a probability measure and `0 < r ≤ 1`. Suppose `n` sites have mutual distances at
least `r` and each is at distance at least `r` from an anchor. There is a density for each
binary word of length `n`; every density is nonnegative, integrable, has integral one and is
1-Lipschitz. Distinct words give densities differing by at least `r/2` at some point.
Any pointwise uniform cover of this family at radius strictly below `r/4` therefore needs at
least `2^n` centers. The centers of the cover need not themselves be densities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §27.4, proof of Theorem 27.13, pp. 536–537, constructs a packing of
interval densities by binary local perturbations. The anchored metric-space version with
mean correction and the stated separation in uniform distance are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem lipschitz_density_packing {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (a : Fin n → X) (o : X) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (ho : ∀ i, r ≤ dist o (a i))
    (ha : ∀ i j, i ≠ j → r ≤ dist (a i) (a j)) :
    ∃ F : (Fin n → Bool) → X → ℝ,
      (∀ s, LipschitzWith 1 (F s) ∧ (∀ x, 0 ≤ F s x) ∧
        Integrable (F s) μ ∧ (∫ x, F s x ∂μ) = 1) ∧
      (∀ s t, s ≠ t → ∃ x, r / 2 ≤ |F s x - F t x|) ∧
      ∀ (k : ℕ) (ε : ℝ), ε < r / 4 → ∀ c : Fin k → X → ℝ,
        (∀ s, ∃ j, ∀ x, |F s x - c j x| ≤ ε) → 2 ^ n ≤ k := by
  classical
  choose g hg using fun s : Fin n → Bool => exists_peak_envelope a o hr.le ho ha s
  let av := fun s : Fin n → Bool => ∫ x, g s x ∂μ
  let F := fun (s : Fin n → Bool) (x : X) => 1 + g s x - av s
  have hi (s) : Integrable (g s) μ := by
    apply (integrable_const (μ := μ) r).mono' (hg s).1.continuous.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg ((hg s).2.1 x).1]
    exact ((hg s).2.1 x).2
  have hav (s) : av s ≤ r := by
    have h := integral_mono (hi s) (integrable_const (μ := μ) r)
      (fun x => ((hg s).2.1 x).2)
    simpa [av] using h
  have hden (s) : LipschitzWith 1 (F s) ∧ (∀ x, 0 ≤ F s x) ∧
      Integrable (F s) μ ∧ (∫ x, F s x ∂μ) = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      have he : F s x - F s y = g s x - g s y := by dsimp only [F]; ring
      rw [Real.dist_eq, he, ← Real.dist_eq]
      exact (hg s).1.dist_le_mul x y
    · intro x
      dsimp only [F]
      linarith [hav s, ((hg s).2.1 x).1]
    · exact ((integrable_const (μ := μ) (1 : ℝ)).add (hi s)).sub (integrable_const _)
    · dsimp only [F]
      have hplus : Integrable (fun x => 1+g s x) μ := (integrable_const 1).add (hi s)
      rw [integral_sub hplus (integrable_const (av s)),
        integral_add (integrable_const (μ := μ) (1 : ℝ)) (hi s)]
      simp [av]
  have hsep (s t : Fin n → Bool) (hne : s ≠ t) :
      ∃ x, r / 2 ≤ |F s x - F t x| := by
    have hdiff : ∃ i, s i ≠ t i := by
      by_contra h
      apply hne
      funext i
      by_contra hi'
      exact h ⟨i, hi'⟩
    obtain ⟨i, hi'⟩ := hdiff
    have hc : (F s (a i) - F t (a i)) - (F s o - F t o) =
        (if s i then r else 0) - (if t i then r else 0) := by
      dsimp only [F]
      rw [(hg s).2.2.2 i, (hg t).2.2.2 i, (hg s).2.2.1, (hg t).2.2.1]
      ring
    have hab : |(F s (a i) - F t (a i)) - (F s o - F t o)| = r := by
      rw [hc]
      cases hs : s i <;> cases ht : t i <;>
        first | exact (hi' (hs.trans ht.symm)).elim | simp [abs_of_nonneg hr.le]
    rcases anchor_or_site hab with h | h
    · exact ⟨a i, h⟩
    · exact ⟨o, h⟩
  refine ⟨F, hden, hsep, ?_⟩
  intro k ε hε c hcover
  choose j hj using hcover
  have hinj : Function.Injective j := by
    intro s t hst
    by_contra hne
    obtain ⟨x, hx⟩ := hsep s t hne
    have hs := hj s x
    rw [hst] at hs
    have ht := hj t x
    have htriangle := abs_sub_le (F s x) (c (j t) x) (F t x)
    rw [abs_sub_comm (c (j t) x) (F t x)] at htriangle
    linarith
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective j hinj

end InformationTheory
