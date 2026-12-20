/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JonesWestPathDecomposition
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# The two Jones–West path contributions on a triangle

The direct path contributes `-4`, the detour contributes `2`, and the covariance
is `(-4 + 2) / 44 = -1/22`. The inverse entry is checked separately by cofactors.
Changing only the weight on `0 — 1` to `1/2` makes the two contributions cancel.
-/

open SimpleGraph Matrix Finset

namespace JonesWestTriangle

private abbrev R {V : Type*} (K : Matrix V V ℝ) (S : Finset V) : Matrix S S ℝ :=
  K.submatrix Subtype.val Subtype.val

private noncomputable abbrev minor {V : Type*} [DecidableEq V] (K : Matrix V V ℝ) (S : Finset V) :=
  (R K S).det

private noncomputable abbrev term {V : Type*} [DecidableEq V] {G : SimpleGraph V} (K : Matrix V V ℝ)
    (S : Finset V) {x y : V} (p : G.Path x y) : ℝ :=
  (-1 : ℝ) ^ p.val.length * (p.val.darts.map fun e ↦ K e.fst e.snd).prod *
    minor K (S \ p.val.support.toFinset)

private noncomputable abbrev pathSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (K : Matrix V V ℝ) (S : Finset V) (x y : V) : ℝ :=
  ∑ p : G.Path x y, if p.val.support.toFinset ⊆ S then term K S p else 0

/- The complete graph on the three indices of the precision matrix. -/
private abbrev G : SimpleGraph (Fin 3) := ⊤

/- Vary only the weight of the edge between `0` and `1`. -/
private def precision (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![4, a, 1; a, 4, 2; 1, 2, 4]

/- The test precision matrix, with `K 0 1 = 1`. -/
private abbrev K := precision 1

/- The edge `0 → 1`. -/
private def direct : G.Path 0 1 :=
  ⟨.cons (by decide) .nil, by rw [Walk.isPath_def]; decide⟩

/- The path `0 → 2 → 1`. -/
private def detour : G.Path 0 1 :=
  ⟨.cons (v := 2) (by decide) (.cons (by decide) .nil), by rw [Walk.isPath_def]; decide⟩

private theorem all_paths : (univ : Finset (G.Path 0 1)) = {direct, detour} := by
  ext ⟨w, hw⟩
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  have hl : w.length < 3 := by simpa using hw.length_lt
  match w with
  | .cons _ .nil => exact Or.inl rfl
  | .cons (v := i) h (.cons h' .nil) =>
    have h₀ : (0 : Fin 3) ≠ i := h
    have h₁ : i ≠ (1 : Fin 3) := h'
    have : i = 2 := by fin_cases i <;> simp_all
    subst i
    exact Or.inr rfl
  | .cons _ (.cons _ (.cons _ _)) => simp only [Walk.length_cons] at hl; omega

private theorem term_direct_at (a : ℝ) : term (precision a) univ direct = -4 * a := by
  have hc : univ \ direct.val.support.toFinset = {2} := by decide
  unfold term
  rw [hc, minor, det_eq_elem_of_subsingleton _ (⟨2, by simp⟩ : ↥({2} : Finset (Fin 3)))]
  change (-1 : ℝ) ^ 1 * (a * 1) * 4 = -4 * a
  ring

private theorem term_detour_at (a : ℝ) : term (precision a) univ detour = 2 := by
  have hc : univ \ detour.val.support.toFinset = ∅ := by decide
  unfold term
  rw [hc, minor, det_isEmpty]
  change (-1 : ℝ) ^ 2 * (1 * (2 * 1)) * 1 = 2
  norm_num

private theorem pathSum_at (a : ℝ) : pathSum G (precision a) univ 0 1 = -4 * a + 2 := by
  have hne : direct ≠ detour := by decide
  unfold pathSum
  rw [all_paths]
  simp [hne, term_direct_at, term_detour_at]

private theorem term_direct : term K univ direct = -4 := by simpa using term_direct_at 1

private theorem term_detour : term K univ detour = 2 := term_detour_at 1

private theorem pathSum_eq : pathSum G K univ 0 1 = -2 := by rw [pathSum_at]; norm_num

private theorem det_K : K.det = 44 := by norm_num [K, precision, det_fin_three]

private theorem posDef_precision {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : (precision a).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    have hs : 0 < ∑ j, x j ^ 2 :=
      sum_pos' (fun j _ ↦ sq_nonneg (x j)) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
    rw [Fin.sum_univ_three] at hs
    simp [dotProduct, mulVec, Fin.sum_univ_three, precision]
    nlinarith only [hs, sq_nonneg (x 0), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 + x 2),
      mul_nonneg ha (sq_nonneg (x 0 + x 1)),
      mul_nonneg (sub_nonneg.mpr ha') (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)))]

private theorem posDef_K : K.PosDef := posDef_precision zero_le_one le_rfl

/- The adjugate gives the inverse entry without using a path expansion. -/
private theorem inv_entry : K⁻¹ 0 1 = -1 / 22 := by
  rw [Matrix.inv_def, det_K, Ring.inverse_eq_inv, adjugate_fin_three]
  norm_num [K, precision]

private theorem normalized_pathSum : pathSum G K univ 0 1 / K.det = K⁻¹ 0 1 := by
  rw [pathSum_eq, det_K, inv_entry]
  norm_num

/- Halving the `0 — 1` edge weight cancels the path sum, not the edge itself. -/
private theorem cancellation :
    let C := precision (1 / 2)
    C.PosDef ∧ G.Adj 0 1 ∧ C 0 1 ≠ 0 ∧ pathSum G C univ 0 1 = 0 ∧ C⁻¹ 0 1 = 0 := by
  dsimp only
  refine ⟨posDef_precision (by norm_num) (by norm_num), by decide, ?_, ?_, ?_⟩
  · norm_num [precision]
  · rw [pathSum_at]; norm_num
  · rw [Matrix.inv_def, adjugate_fin_three]
    norm_num [precision, Matrix.smul_apply]

-- Evaluate the right-hand side of the general theorem, not just the inverse entry.
example : K⁻¹ 0 1 = -1 / 22 := by
  have h := posDef_K.inv_apply_eq_sum_simple_paths G (fun u v huv h => (h huv).elim) 0 1
  have hn := pathSum_eq
  simp only [pathSum, Finset.subset_univ, ↓reduceIte, term, minor, R] at hn
  rw [h, hn, det_K]
  norm_num

end JonesWestTriangle

namespace DisconnectedCovariance

open SimpleGraph Matrix Finset

-- On the empty graph, the off-diagonal expansion is an actual empty sum.
example (K : Matrix (Fin 2) (Fin 2) ℝ) (hp : K.PosDef)
    (hdiag : ∀ i j, i ≠ j → K i j = 0) : K⁻¹ 0 1 = 0 := by
  let G : SimpleGraph (Fin 2) := ⊥
  have hempty : IsEmpty (G.Path 0 1) := by
    constructor
    rintro ⟨p, _⟩
    have h := p.reachable
    simp [G] at h
  rw [hp.inv_apply_eq_sum_simple_paths G (fun i j h _ ↦ hdiag i j h)]
  simp

end DisconnectedCovariance
