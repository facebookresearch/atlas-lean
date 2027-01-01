/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CategoricalProjection
import Mathlib.Tactic

/-!
# The categorical projection preserves the mean

The categorical projection $\Pi_{\mathcal{C}}$ moves a Borel probability measure on $\mathbb{R}$
onto a fixed grid $z_1 < \dots < z_K$, giving the grid point $z_i$ the mass $\int h_i \, d\nu$,
where $h_i$ is the hat function at $z_i$ (`categoricalProj`). For a law carried by $[z_1, z_K]$ this
keeps the mean, because the hat functions interpolate the identity there.

* `sum_points_mul_gridHat`: $\sum_i z_i h_i(w) = w$ for every $w \in [z_1, z_K]$.
* `integral_categoricalProj`: for $\nu$ with $\nu(\mathbb{R} \setminus [z_1, z_K]) = 0$,
  $\int t \, (\Pi_{\mathcal{C}} \nu)(dt) = \int w \, \nu(dw)$.

**Reading.** On the grid $0 < 1$, the projection of the point mass at $1/2$ has mean $1/2$ (tests).
A law with mass outside $[z_1, z_K]$ is not covered.

## References

* M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis of Categorical
  Distributional Reinforcement Learning*, AISTATS 2018.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Probability.CategoricalProjection

open MathlibExt.Analysis.Integration

variable {a b : ℝ} (P : Partition a b)

-- A point of `[a, b]` lies in a cell of a grid with at least two points.
private lemma exists_cell {w : ℝ} (hw : w ∈ Icc a b) (hn : 0 < P.n) :
    ∃ j : Fin P.n, P.points j.castSucc ≤ w ∧ w ≤ P.points j.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin (P.n + 1) ↦ P.points i ≤ w
  have hS : S.Nonempty := ⟨0, by simp [S, P.first, hw.1]⟩
  set k := S.max' hS with hk
  have hkS : P.points k ≤ w := (Finset.mem_filter.1 (S.max'_mem hS)).2
  by_cases hlast : k = Fin.last P.n
  · refine ⟨⟨P.n - 1, by omega⟩, ?_, ?_⟩
    · have : (⟨P.n - 1, by omega⟩ : Fin P.n).castSucc ≤ k := by
        rw [hlast, Fin.le_def]; simp
      exact (P.ordered.monotone this).trans hkS
    · have e : (⟨P.n - 1, by omega⟩ : Fin P.n).succ = Fin.last P.n := by
        ext; simp; omega
      rw [e, P.last]; exact hw.2
  · refine ⟨k.castPred hlast, by simpa using hkS, ?_⟩
    by_contra hlt
    push Not at hlt
    have hmem : (k.castPred hlast).succ ∈ S := by simp [S, hlt.le]
    have := S.le_max' _ hmem
    rw [← hk, Fin.le_def] at this
    simp at this

/-- **For a grid of K ≥ 1 points, the hat functions interpolate the identity on the grid interval.**
Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers, with hat functions
$h_1, \dots, h_K$ of the categorical projection: $h_i$ is $1$ at $z_i$, $0$ at the other
grid points and linear on each cell. For every $w \in [a, b]$, $\sum_{i=1}^{K} z_i h_i(w) = w$.

Source: derived here. -/
theorem sum_points_mul_gridHat {w : ℝ} (hw : w ∈ Icc a b) :
    ∑ i, P.points i * gridHat P i w = w := by
  rcases Nat.eq_zero_or_pos P.n with hn | hn
  · have h0 : (0 : Fin (P.n + 1)) = Fin.last P.n := Fin.ext (by simp [hn])
    have hab : a = b := by
      calc a = P.points 0 := P.first.symm
        _ = P.points (Fin.last P.n) := by rw [h0]
        _ = b := P.last
    have hwa : w = a := le_antisymm (hab ▸ hw.2) hw.1
    have h1 : Fintype.card (Fin (P.n + 1)) = 1 := by simp [hn]
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 h1
    rw [Fintype.sum_eq_single i fun j hj ↦ (hj (hi j)).elim]
    have hi0 : i = 0 := (hi 0).symm ▸ rfl
    subst hi0
    rw [gridHat_zero_of_le P (by rw [P.first, hwa]), P.first, hwa, mul_one]
  · obtain ⟨j, hj₁, hj₂⟩ := exists_cell P hw hn
    have hgap : 0 < P.points j.succ - P.points j.castSucc :=
      sub_pos.2 (P.ordered (by exact Fin.castSucc_lt_succ))
    rw [Fintype.sum_eq_add j.castSucc j.succ (Fin.castSucc_lt_succ).ne fun i hi ↦ ?_,
      gridHat_castSucc_of_mem P j hj₁ hj₂, gridHat_succ_of_mem P j hj₁ hj₂]
    · field_simp
      ring
    · obtain ⟨h1, h2⟩ := hi
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hne : i ≠ Fin.last P.n := (hlt.trans (Fin.castSucc_lt_last j)).ne
        rw [gridHat_eq_zero_of_ge P hne, mul_zero]
        refine le_trans (P.ordered.monotone ?_) hj₁
        rw [Fin.le_def, Fin.val_succ, Fin.coe_castPred, Fin.val_castSucc]
        rw [Fin.lt_def, Fin.val_castSucc] at hlt
        omega
      · have hgt' : j.succ < i := by
          rw [Fin.lt_def] at hgt ⊢
          rw [Fin.val_succ]
          rw [Fin.val_castSucc] at hgt
          have : (i : ℕ) ≠ j + 1 := fun h ↦ h2 (Fin.ext (by rw [h, Fin.val_succ]))
          omega
        have hne : i ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hgt').ne'
        rw [gridHat_eq_zero_of_le P hne, mul_zero]
        refine hj₂.trans (P.ordered.monotone ?_)
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc, Fin.val_pred]
        rw [Fin.lt_def, Fin.val_succ] at hgt'
        omega

/-- **For a grid of K ≥ 1 points, the categorical projection preserves the mean of a law carried by
the grid interval.** Fix a grid $a = z_1 < z_2 < \dots < z_K = b$ of $K \ge 1$ real numbers, with
categorical projection $\Pi_{\mathcal{C}}$. For every Borel probability measure $\nu$ on
$\mathbb{R}$ with $\nu(\mathbb{R} \setminus [z_1, z_K]) = 0$,
$\int t \, (\Pi_{\mathcal{C}} \nu)(dt) = \int w \, \nu(dw)$.

Source: in substance, M. Rowland, M. G. Bellemare, W. Dabney, R. Munos and Y. W. Teh, *An Analysis
of Categorical Distributional Reinforcement Learning*, AISTATS 2018. -/
theorem integral_categoricalProj {ν : ProbabilityMeasure ℝ} (hν : (ν : Measure ℝ) (Icc a b)ᶜ = 0) :
    ∫ t, t ∂(categoricalProj P ν : Measure ℝ) = ∫ w, w ∂(ν : Measure ℝ) := by
  rw [categoricalProj_eq_sum_integral, integral_finsetSum_measure fun i _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (integral_nonneg (gridHat_nonneg P _))]
  have hae : ∀ᵐ w ∂(ν : Measure ℝ), ∑ i, P.points i * gridHat P i w = w := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hν] with w hw
    exact sum_points_mul_gridHat P (by simpa using hw)
  rw [← integral_congr_ae hae, integral_finsetSum _ fun i _ ↦
    (integrable_gridHat P _ i).const_mul _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, mul_comm]

end MathlibExt.Probability.CategoricalProjection
