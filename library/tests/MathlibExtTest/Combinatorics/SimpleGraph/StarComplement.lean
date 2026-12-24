/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.StarComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open SimpleGraph Matrix Finset

-- Two new vertices have four neighbors each among six independent vertices.
-- Their common-neighbor count of two forces an edge at eigenvalue -2.
private def X : Finset (Fin 8) := {0, 1}
private abbrev O := {v : Fin 8 // v ∉ X}
private abbrev extend (edge : Bool) := fromRel (fun a b : Fin 8 =>
  (a = 0 ∧ 2 ≤ b.val ∧ b.val ≤ 5) ∨ (a = 1 ∧ 4 ≤ b.val) ∨ (edge = true ∧ a = 0 ∧ b = 1))
private abbrev B (g : SimpleGraph (Fin 8)) [DecidableRel g.Adj] :=
  (g.adjMatrix ℝ).submatrix (Subtype.val : O → Fin 8) (Subtype.val : X → Fin 8)
private abbrev A (g : SimpleGraph (Fin 8)) [DecidableRel g.Adj] :=
  (g.adjMatrix ℝ).submatrix (Subtype.val : X → Fin 8) (Subtype.val : X → Fin 8)
private abbrev C (g : SimpleGraph (Fin 8)) [DecidableRel g.Adj] :=
  (g.adjMatrix ℝ).submatrix (Subtype.val : O → Fin 8) (Subtype.val : O → Fin 8)

private lemma outsideInverse (edge : Bool) :
    let q := (-2 : ℝ) • (1 : Matrix O O ℝ) - C (extend edge)
    IsUnit q.det ∧ q⁻¹ = (-1 / 2 : ℝ) • 1 := by
  have independent : ∀ edge (i j : O), ¬(extend edge).Adj i j := by decide +kernel
  have empty : C (extend edge) = 0 := by
    ext i j; change (if (extend edge).Adj i j then (1 : ℝ) else 0) = 0
    rw [ite_eq_right (independent edge i j)]
  dsimp only; rw [empty, sub_zero]
  have left : ((-1 / 2 : ℝ) • (1 : Matrix O O ℝ)) * ((-2 : ℝ) • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]; norm_num
  refine ⟨?_, inv_eq_left_inv left⟩
  rw [det_smul, det_one, mul_one]; exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

private lemma gram (edge : Bool) (i j : X) :
    ((B (extend edge))ᵀ * B (extend edge)) i j = if i = j then 4 else 2 := by
  let g := extend edge
  let s := univ.filter (fun k : O => g.Adj k i ∧ g.Adj k j)
  have count : ∀ edge (i j : X), (univ.filter (fun k : O =>
      (extend edge).Adj k i ∧ (extend edge).Adj k j)).card = if i = j then 4 else 2 := by
    decide +kernel
  have term (k : O) : B g k i * B g k j = if g.Adj k i ∧ g.Adj k j then 1 else 0 := by
    by_cases a : g.Adj k i <;> by_cases b : g.Adj k j <;> simp [B, adjMatrix_apply, a, b]
  change ((B g)ᵀ * B g) i j = _; rw [Matrix.mul_apply]; simp only [transpose_apply, term, sum_boole]
  exact_mod_cast count edge i j

private lemma star_iff (edge : Bool) : (extend edge).IsSpectralStarSet (-2) X ↔ edge = true := by
  rw [isSpectralStarSet_iff_reconstruction]; dsimp only
  obtain ⟨unit, inv⟩ := outsideInverse edge
  change (_ ∧ (-2 : ℝ) • 1 - A (extend edge) =
    (B (extend edge))ᵀ * ((-2 : ℝ) • 1 - C (extend edge))⁻¹ * B (extend edge)) ↔ _
  rw [and_iff_right unit, inv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have inside : ∀ edge (i j : X), (extend edge).Adj i j ↔ edge = true ∧ i ≠ j := by decide +kernel
  constructor
  · intro h; let i : X := ⟨0, by decide⟩; let j : X := ⟨1, by decide⟩
    have v := congrFun (congrFun h i) j; have ne : i ≠ j := by decide
    change (-2 : ℝ) * (1 : Matrix X X ℝ) i j - (extend edge).adjMatrix ℝ i j =
      (-1 / 2) * ((B (extend edge))ᵀ * B (extend edge)) i j at v
    rw [gram, Matrix.one_apply, adjMatrix_apply] at v
    simp only [inside] at v
    cases edge
    · norm_num [ne] at v
    · rfl
  · rintro rfl; ext i j
    change (-2 : ℝ) * (1 : Matrix X X ℝ) i j - (extend true).adjMatrix ℝ i j =
      (-1 / 2) * ((B (extend true))ᵀ * B (extend true)) i j
    rw [gram, Matrix.one_apply, adjMatrix_apply]; simp only [inside]
    by_cases h : i = j <;> norm_num [h]

example : (extend true).IsSpectralStarSet (-2) X ∧ ¬(extend false).IsSpectralStarSet (-2) X :=
  ⟨(star_iff true).mpr rfl, fun h => Bool.noConfusion ((star_iff false).mp h)⟩

-- The resulting graph has a two-dimensional -2 eigenspace. Prescribe 2 and 4
-- at the two inside vertices. Outside vertex 4 sees both, so its value is -3.
example : Module.finrank ℝ (Module.End.eigenspace ((extend true).adjMatrix ℝ).mulVecLin (-2)) = 2 ∧
    ∃ v : Fin 8 → ℝ, (extend true).adjMatrix ℝ *ᵥ v = (-2 : ℝ) • v ∧
      v 0 = 2 ∧ v 1 = 4 ∧ v 4 = -3 := by
  let g := extend true; have hs := (star_iff true).mpr rfl
  refine ⟨hs.1.trans (by decide), ?_⟩
  let x : X → ℝ := fun i => if i.val = 0 then 2 else 4
  let e := g.spectralStarEquiv (-2) X hs
  let v := e.symm x
  have keep (i : X) : v.val i = x i :=
    ((g.spectralStarEquiv_coordinates (-2) X hs).1 v i).symm.trans
      (congrFun (e.apply_symm_apply x) i)
  refine ⟨v.val, Module.End.mem_eigenspace_iff.mp v.prop,
    keep ⟨0, by decide⟩, keep ⟨1, by decide⟩, ?_⟩
  let j : O := ⟨4, by decide⟩
  have out := congrFun ((g.spectralStarEquiv_coordinates (-2) X hs).2 x) j
  change v.val 4 = (((-2 : ℝ) • 1 - C g)⁻¹ *ᵥ (B g *ᵥ x)) j at out
  rw [(outsideInverse true).2, smul_mulVec, one_mulVec] at out; rw [out]
  have hits : ∀ i : X, (extend true).Adj j i := by decide +kernel
  change (-1 / 2 : ℝ) * (∑ i : X, B g j i * x i) = -3
  have each (i : X) : B g j i * x i = if i.val = 0 then 2 else 4 := by
    change (if (extend true).Adj j i then (1 : ℝ) else 0) * x i = _
    rw [ite_eq_left (hits i), one_mul]
  simp_rw [each]; rw [Finset.sum_coe_sort X (fun i : Fin 8 => if i = 0 then (2 : ℝ) else 4)]
  norm_num [X]

-- A single outside vertex is adjacent to both inside vertices. At +1 the two
-- individual neighborhoods each pass the diagonal test, but their mutual pairing
-- is +1, so neither possible choice of the inside edge works. At -1 the same
-- (repeated) neighborhoods are compatible and force the complete triangle.
private def pair : Finset (Fin 3) := {0, 1}
private abbrev hub := {i : Fin 3 // i ∉ pair}
private abbrev K := (⊤ : SimpleGraph (Fin 3))
private abbrev cross := (K.adjMatrix ℝ).submatrix (Subtype.val : hub → Fin 3)
  (Subtype.val : pair → Fin 3)
private abbrev base := (K.adjMatrix ℝ).submatrix (Subtype.val : hub → Fin 3)
  (Subtype.val : hub → Fin 3)

private lemma smallBlocks : base = 0 ∧ ∀ i j, (crossᵀ * cross) i j = 1 := by
  have only : ∀ a b : hub, a = b := by decide +kernel
  let _ : Unique hub := ⟨⟨⟨2, by decide⟩⟩, fun a => only a _⟩
  refine ⟨?_, ?_⟩
  · ext i j; rw [only i j]; simp [base]
  · intro i j; rw [Matrix.mul_apply, Fintype.sum_unique]
    have hit : ∀ (v : hub) (w : pair), K.Adj v w := by decide +kernel
    change (if K.Adj (default : hub) i then (1 : ℝ) else 0) *
      (if K.Adj (default : hub) j then 1 else 0) = 1
    rw [ite_eq_left (hit _ _), ite_eq_left (hit _ _), one_mul]

open Classical in
example : ¬∃ H : SimpleGraph (Fin 3), H.IsSpectralStarSet 1 pair ∧
    ∀ i ∉ pair, ∀ j, H.Adj i j ↔ K.Adj i j := by
  classical
  rintro ⟨H, h, agrees⟩
  have unique : ∃! H : SimpleGraph (Fin 3), H.IsSpectralStarSet 1 pair ∧
      ∀ i ∉ pair, ∀ j, H.Adj i j ↔ K.Adj i j := ⟨H, ⟨h, agrees⟩, fun J k =>
    eq_of_spectralStarSet J 1 pair H k.1 h (fun i hi j => (k.2 i hi j).trans (agrees i hi j).symm)⟩
  have off := ((K.existsUnique_spectralStarCompletion_iff 1 pair).mp unique).2.2
  let i : pair := ⟨0, by decide⟩; let j : pair := ⟨1, by decide⟩
  have bad := off i j (by decide)
  change (crossᵀ * ((1 : ℝ) • 1 - base)⁻¹ * cross) i j = -1 ∨
    (crossᵀ * ((1 : ℝ) • 1 - base)⁻¹ * cross) i j = 0 at bad
  rw [smallBlocks.1, one_smul, sub_zero, inv_one, Matrix.mul_one, smallBlocks.2] at bad
  norm_num at bad

example : K.IsSpectralStarSet (-1) pair := by
  apply (K.isSpectralStarSet_iff_reconstruction (-1) pair).mpr
  change IsUnit ((-1 : ℝ) • 1 - base).det ∧ _
  have q : (-1 : ℝ) • 1 - base = -(1 : Matrix hub hub ℝ) := by rw [smallBlocks.1]; simp
  refine ⟨by rw [q, det_neg, det_one, mul_one]; exact isUnit_iff_ne_zero.mpr (by positivity), ?_⟩
  change (-1 : ℝ) • 1 - (K.adjMatrix ℝ).submatrix (Subtype.val : pair → _) Subtype.val =
    crossᵀ * ((-1 : ℝ) • 1 - base)⁻¹ * cross
  have inv : (-(1 : Matrix hub hub ℝ))⁻¹ = -1 := inv_eq_left_inv (by simp)
  rw [q, inv, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
  ext i j; change -1 * (1 : Matrix pair pair ℝ) i j - K.adjMatrix ℝ i j = -(crossᵀ * cross) i j
  rw [smallBlocks.2]; by_cases h : i = j
  · subst j; simp
  · have ne : i.val ≠ j.val := fun w => h (Subtype.ext w)
    simp [h, K, adjMatrix_apply, ne]
