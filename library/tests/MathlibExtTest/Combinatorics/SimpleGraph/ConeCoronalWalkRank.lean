/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.ConeCoronalWalkRank
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests of the coronal and walk rank of two cones

Two isolated vertices give a path and a rank jump; a singleton gives a single edge and no jump.
The resolvent systems and the real walk matrices are computed separately from the API predictions.
-/

open Matrix Polynomial SimpleGraph.ConeWalk
open scoped Classical

namespace SimpleGraph.ConeWalk.Tests

private abbrev isolated (n : ℕ) : SimpleGraph (Fin n) := ⊥
private abbrev star (n : ℕ) := adjoinApex (isolated n)
local notation "x" => (RatFunc.X : RatFunc ℝ)
local notation "emb" => algebraMap ℝ[X] (RatFunc ℝ)

private lemma isolated_adj (n : ℕ) : (isolated n).adjMatrix ℝ = 0 := by
  ext i j
  simp [isolated, adjMatrix]

private lemma star_adj (n : ℕ) : (star n).adjMatrix ℝ =
    fromBlocks 0 (fun _ _ ↦ 1) (fun _ _ ↦ 1) 0 := by
  ext (i | i) (j | j) <;>
    simp [star, adjoinApex, MetaMathlibExt.graphJoin, isolated, adjMatrix, SimpleGraph.sum, completeBipartiteGraph,
      fromBlocks]

/-- In path order, the labels are first leaf, apex, second leaf. -/
example : let p : Fin 3 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inr (), Sum.inl 1]
    ((star 2).adjMatrix ℝ).submatrix p p = (pathGraph 3).adjMatrix ℝ := by
  dsimp only
  rw [star_adj]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fromBlocks, adjMatrix, pathGraph_adj]

example : star 1 = ⊤ := by
  ext (i | i) (j | j) <;>
    simp [star, adjoinApex, MetaMathlibExt.graphJoin, isolated, SimpleGraph.sum, completeBipartiteGraph]
  exact Subsingleton.elim _ _

/- Direct resolvent check: solve the pencil against ones, then apply its actual inverse. -/
private lemma cor_of_solution {ι : Type*} [Fintype ι] [de : DecidableEq ι] (G : SimpleGraph ι)
    [da : DecidableRel G.Adj] (v : ι → RatFunc ℝ)
    (hv : (scalar ι x - (G.adjMatrix ℝ).map RatFunc.C) *ᵥ v = fun _ ↦ 1) :
    graphCoronal G = ∑ i, v i := by
  have hi : de = Classical.decEq ι := Subsingleton.elim _ _
  have ha : da = (fun i j ↦ Classical.propDecidable (G.Adj i j)) := Subsingleton.elim _ _
  subst de da
  let A := G.adjMatrix ℝ
  let M := scalar ι x - A.map RatFunc.C
  have hp : M = (emb).mapMatrix A.charmatrix := by
    ext i j
    by_cases h : i = j <;> simp [M, charmatrix, Matrix.diagonal, h]
  have hu : IsUnit M.det := by
    rw [hp, ← RingHom.map_det]
    exact (RatFunc.algebraMap_ne_zero A.charpoly_monic.ne_zero).isUnit
  change ∑ i, (M⁻¹ *ᵥ (fun _ ↦ 1)) i = _
  change M *ᵥ v = _ at hv
  rw [← hv, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]

private lemma cor_isolated (n : ℕ) : graphCoronal (isolated n) = n / x := by
  let v : Fin n → RatFunc ℝ := fun _ ↦ 1 / x
  have hv : (scalar (Fin n) x - ((isolated n).adjMatrix ℝ).map RatFunc.C) *ᵥ v = fun _ ↦ 1 := by
    rw [isolated_adj]
    ext i
    simp [v, mulVec_diagonal, RatFunc.X_ne_zero]
  rw [cor_of_solution _ _ hv]
  simp [v, div_eq_mul_inv]

private lemma quad_ne_zero (n : ℕ) : x ^ 2 - n ≠ 0 := by
  have hp : (X : ℝ[X]) ^ 2 - (n : ℝ[X]) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) h
    simp [coeff_X_pow] at hc
  simpa using RatFunc.algebraMap_ne_zero hp

private lemma cor_star (n : ℕ) :
    graphCoronal (star n) = ((x + 2) * n + x) / (x ^ 2 - n) := by
  let d := x ^ 2 - n
  let v : Fin n ⊕ Unit → RatFunc ℝ := Sum.elim (fun _ ↦ (x + 1) / d) (fun _ ↦ (x + n) / d)
  have hd : d ≠ 0 := quad_ne_zero n
  have hv : (scalar _ x - ((star n).adjMatrix ℝ).map RatFunc.C) *ᵥ v = fun _ ↦ 1 := by
    funext i
    rw [sub_mulVec, star_adj]
    cases i <;>
      simp only [Pi.sub_apply, scalar_apply, mulVec_diagonal] <;>
      simp [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks, v] <;>
      field_simp [hd] <;> dsimp [d] <;> ring
  rw [cor_of_solution _ _ hv]
  simp [Fintype.sum_sum_type, v, d]
  ring

example : graphCoronal (star 2) = (3 * x + 4) / (x ^ 2 - 2) := by
  rw [cor_star]
  push_cast
  ring

private lemma edge_coronal : graphCoronal (star 1) = 2 / (x - 1) := by
  have h : x ^ 2 - 1 ≠ 0 := by simpa using quad_ne_zero 1
  have hm : x - 1 ≠ 0 := by
    intro he
    apply h
    rw [sub_eq_zero.mp he]
    norm_num
  rw [cor_star]
  push_cast
  field_simp [h, hm]
  ring

/- Direct rank check: identical nonzero rows for rank one; an explicit minor for rank two. -/
private lemma walk_entry {ι : Type*} [Fintype ι] [de : DecidableEq ι] (G : SimpleGraph ι)
    [da : DecidableRel G.Adj] (i : ι) (j : Fin (Fintype.card ι)) :
    walkMatrix G i j = ((G.adjMatrix ℝ ^ j.val) *ᵥ (fun _ ↦ 1)) i := by
  have hi : de = Classical.decEq ι := Subsingleton.elim _ _
  have ha : da = (fun u v ↦ Classical.propDecidable (G.Adj u v)) := Subsingleton.elim _ _
  subst de da
  rfl

private lemma rank_one {ι κ : Type*} [Finite ι] [Nonempty ι] [Fintype κ]
    (v : κ → ℝ) (hv : v ≠ 0) : (of fun (_ : ι) j ↦ v j).rank = 1 := by
  rw [rank_eq_finrank_span_row]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (fun _ : ι ↦ v))) = 1
  rw [Set.range_const, finrank_span_singleton hv]

private lemma isolated_rank (n : ℕ) [NeZero n] : (walkMatrix (isolated n)).rank = 1 := by
  let v : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ if j.val = 0 then 1 else 0
  have hv : v ≠ 0 := by
    let j : Fin (Fintype.card (Fin n)) := ⟨0, by simp [Nat.pos_of_ne_zero (NeZero.ne n)]⟩
    intro h
    have := congrFun h j
    simp [v, j] at this
  have hw : walkMatrix (isolated n) = of (fun (_ : Fin n) j ↦ v j) := by
    ext i j
    rw [walk_entry]
    by_cases hj : j = 0
    · subst j
      simp [v]
    · have hk : j.val ≠ 0 := fun he ↦ hj (Fin.ext he)
      simp [v, zero_pow hk, hj]
  rw [hw, rank_one _ hv]

private lemma edge_rank : (walkMatrix (star 1)).rank = 1 := by
  let v : Fin 2 → ℝ := fun _ ↦ 1
  have hv : v ≠ 0 := by
    intro h
    simpa [v] using congrFun h 0
  have hw : walkMatrix (star 1) = of (fun (_ : Fin 1 ⊕ Unit) j ↦ v j) := by
    ext i j
    rw [walk_entry, star_adj]
    change Fin 2 at j
    fin_cases j <;> cases i <;>
      norm_num [v, fromBlocks, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  rw [hw]
  exact rank_one v hv

private lemma path_rank : (walkMatrix (star 2)).rank = 2 := by
  let B : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 2; 1, 2, 2]
  let r : Fin 2 ⊕ Unit → Fin 2 := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have hw : walkMatrix (star 2) = B.submatrix r id := by
    ext i j
    rw [walk_entry, star_adj]
    change Fin 3 at j
    fin_cases j <;> cases i <;>
      norm_num [B, r, fromBlocks, pow_two, mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply] <;>
      norm_num [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  rw [hw]
  apply le_antisymm
  · exact (B.rank_submatrix_le r id).trans B.rank_le_height
  · let s : Fin 2 → Fin 2 ⊕ Unit := ![Sum.inl 0, Sum.inr ()]
    let c : Fin 2 → Fin 3 := ![0, 1]
    have hd : ((B.submatrix r id).submatrix s c).det ≠ 0 := by
      norm_num [det_fin_two, B, r, s, c, submatrix]
    have hle := (B.submatrix r id).rank_submatrix_le s c
    rwa [rank_of_det_ne_zero hd, Fintype.card_fin] at hle

/-- The singleton refutes an unconditional version of the rank-jump conclusion. -/
private theorem no_jump : (walkMatrix (adjoinApex (⊥ : SimpleGraph (Fin 1)))).rank ≠
    (walkMatrix (⊥ : SimpleGraph (Fin 1))).rank + 1 := by
  change (walkMatrix (star 1)).rank ≠ (walkMatrix (isolated 1)).rank + 1
  rw [edge_rank, isolated_rank]
  decide

example : (walkMatrix (isolated 2)).rank = 1 ∧ (walkMatrix (star 2)).rank = 2 :=
  ⟨isolated_rank 2, path_rank⟩

/- Public API tests: instantiate the update in both branches, and reduce before using the rank
formula in the cancellation branch. -/
private lemma two_coprime (m : ℝ[X]) : IsCoprime 2 m := by
  have hu : IsUnit (2 : ℝ[X]) := (show (2 : ℝ) ≠ 0 by norm_num).isUnit.map Polynomial.C
  exact isCoprime_one_left.of_isCoprime_of_dvd_left hu.dvd

example : (graphCoronal (star 2)).num = 3 * X + 4 ∧ (graphCoronal (star 2)).denom = X ^ 2 - 2 ∧
    (walkMatrix (star 2)).rank = 2 ∧ (graphCoronal (star 2)).denom.eval 0 = -2 ∧
    (graphCoronal (star 2)).num.eval (-1) = 1 := by
  have he : graphCoronal (isolated 2) = emb 2 / emb X := by simp [cor_isolated, map_ofNat]
  have hr := rank_of_reduced_coronal (isolated 2) 2 X monic_X (two_coprime _) he
  have h := (cone_update (isolated 2) 2 X monic_X (two_coprime _) he).2 (by norm_num)
  obtain ⟨hn, hd, hj, h0, h1⟩ := h
  refine ⟨hn.trans (by ring), hd.trans (by ring), ?_, ?_, ?_⟩
  · simpa [hr] using hj
  · simpa using h0
  · norm_num at h1 ⊢
    exact h1

example : (X : ℝ[X]).eval (-1) + (1 : ℝ[X]).eval (-1) = 0 := by norm_num

example : graphCoronal (star 1) = (2 * x + 2) / (x ^ 2 - 1) ∧
    (2 * x + 2) / (x ^ 2 - 1) = 2 / (x - 1) ∧ (walkMatrix (star 1)).rank = 1 := by
  have he : graphCoronal (isolated 1) = emb 1 / emb X := by simp [cor_isolated]
  have h := (cone_update (isolated 1) 1 X monic_X isCoprime_one_left he).1
  have raw : graphCoronal (star 1) = (2 * x + 2) / (x ^ 2 - 1) := by
    calc
      _ = _ := h
      _ = _ := by simp [map_ofNat]; ring
  refine ⟨raw, raw.symm.trans edge_coronal, ?_⟩
  have hm : (X - 1 : ℝ[X]).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hr := rank_of_reduced_coronal (star 1) 2 (X - 1) hm (two_coprime _) (by
    simp [edge_coronal, map_ofNat])
  exact hr.trans (natDegree_X_sub_C (1 : ℝ))

end SimpleGraph.ConeWalk.Tests
