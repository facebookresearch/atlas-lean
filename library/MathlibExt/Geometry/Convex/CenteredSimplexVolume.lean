/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Convex.CenteredSimplex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Geometry.Euclidean.SimplexVolumeDeterminant

/-!
# The volume of the centered simplex

In positive dimension `n` the centered simplex has volume `(n + 1) ^ n / n!`, for the Lebesgue
measure that gives the unit cube volume one.

## References

* [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (§41.6, proof of
  Theorem 34.5)][pak2010geometry]
-/

open MeasureTheory Set

namespace MathlibExt.Geometry.CenteredSimplex

/-- The vertices of the centered simplex: `-1`, then `(n + 1) eᵢ - 1` for each `i`. -/
private def centeredVertices (n : ℕ) : Fin (n + 1) → Fin n → ℝ :=
  Fin.cons (-1) fun i => Pi.single i ((n : ℝ) + 1) - 1

private lemma centeredSimplex_eq_convexHull (n : ℕ) :
    centeredSimplex n = convexHull ℝ (range (centeredVertices n)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  apply Subset.antisymm
  · intro y hy
    obtain ⟨hy₀, hy₁⟩ := mem_centeredSimplex_iff.1 hy
    -- The barycentric weights of `y`.
    let w : Fin (n + 1) → ℝ :=
      Fin.cons ((1 - ∑ i, y i) / (n + 1)) fun i => (y i + 1) / (n + 1)
    have hw₀ : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact div_nonneg (sub_nonneg.2 hy₁) hn.le
      · exact div_nonneg (by linarith [hy₀ i]) hn.le
    have hw₁ : ∑ i, w i = 1 := by
      simp only [w, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.sum_div,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    have hwy : ∑ i, w i • centeredVertices n i = y := by
      have hsplit (i : Fin (n + 1)) : w i • centeredVertices n i =
          w i • (Fin.cons 0 fun i => Pi.single i ((n : ℝ) + 1) : Fin (n + 1) → Fin n → ℝ) i -
            w i • 1 := by
        rw [← smul_sub]
        refine congrArg _ (Fin.cases ?_ (fun i => ?_) i) <;> simp [centeredVertices]
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib, ← Finset.sum_smul, hw₁]
      ext j
      simp [w, Fin.sum_univ_succ, Finset.sum_apply, Pi.single_apply, hn.ne']
    rw [← hwy]
    exact (convex_convexHull ℝ _).sum_mem hw₀ hw₁ fun i _ =>
      subset_convexHull ℝ _ (mem_range_self i)
  · refine convexHull_min ?_ (convex_centeredSimplex n)
    rintro _ ⟨i, rfl⟩
    rw [mem_centeredSimplex_iff]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [centeredVertices, Fin.cons_zero]
      simp
      linarith
    · simp only [centeredVertices, Fin.cons_succ]
      refine ⟨fun j => ?_, by simp⟩
      by_cases h : j = i
      · subst h; simp; linarith
      · simp [h]

/-- **Lattice-normalized volume of the centered simplex.** For each $n > 0$, the volume of the
centered simplex $K_n$ (`centeredSimplex n`), its real Lebesgue volume with the unit cube of volume
one and no extra factor of $n!$, is $(n+1)^n / n!$. Here $K_n$ is the image of
$\{x \in \mathbb{R}^n : x_i \ge 0,\ \sum_i x_i \le 1\}$ under $x \mapsto (n+1)x - \mathbf 1$.

Source: [I. Pak, *Lectures on Discrete and Polyhedral Geometry* (§41.6, proof of
Theorem 34.5)][pak2010geometry]: the volume of a $d$-simplex is $1/d!$ times the absolute value of
the determinant of its edge vectors from one vertex, applied here to the vertices $-\mathbf 1$ and
$(n+1)e_i - \mathbf 1$ of $K_n$. -/
public theorem volume_real_centeredSimplex {n : ℕ} (hn : 0 < n) :
    volume.real (centeredSimplex n) = ((n : ℝ) + 1) ^ n / n.factorial := by
  have hdet : (Matrix.of fun i j : Fin n =>
      centeredVertices n j.succ i - centeredVertices n 0 i).det = ((n : ℝ) + 1) ^ n := by
    have h : (Matrix.of fun i j : Fin n => centeredVertices n j.succ i - centeredVertices n 0 i) =
        Matrix.diagonal fun _ => (n : ℝ) + 1 := by
      ext i j
      simp [centeredVertices, Matrix.diagonal_apply, Pi.single_apply]
    rw [h, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [measureReal_def, centeredSimplex_eq_convexHull,
    (volume_convexHull_fin_succ_eq_det_and_eq_zero_iff hn _).1, hdet, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast, abs_of_nonneg (by positivity)]

end MathlibExt.Geometry.CenteredSimplex
