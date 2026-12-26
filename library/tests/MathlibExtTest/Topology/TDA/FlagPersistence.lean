/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Checks for the degree-one flag-filtration model. -/

public section

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared

namespace MathlibExtTest.Topology.TDA

/-- Even if higher faces have appeared, a stage with no new edges has no births in H₁. -/
theorem no_birth_without_new_edges (K J : Finset (Finset ℕ)) (hK : facesOfCard J 2 ⊆ K) :
    oneBirthMultiplicity K J = 0 := by
  classical
  unfold oneBirthMultiplicity
  dsimp only
  have h (e : facesOfCard J 2) : e.val ∈ K := hK e.property
  simp [h, Module.finrank_zero_of_subsingleton]

-- Four vertices: opposite parts are adjacent, but neither of the two diagonals is.
example : (balancedFlagGraph 4).Adj 0 2 ∧ (balancedFlagGraph 4).Adj 1 3 ∧
    ¬ (balancedFlagGraph 4).Adj 0 1 ∧ ¬ (balancedFlagGraph 4).Adj 2 3 := by
  unfold balancedFlagGraph
  decide

example : [1, 2, 3, 4, 5, 6].map flagPairBound = [0, 0, 0, 1, 2, 4] := by decide

-- Ordinary integer subtraction makes the expression 1, not 0, on zero vertices.
example : flagBettiOne (balancedFlagGraph 0) ≠ flagPairBound 0 := by
  rw [flagBettiOne_empty]
  decide

-- Opposite decisions exactly at the distance between two different labelled points.
private def twoPoints : Fin 2 ↪ ℝ :=
  ⟨fun i => (i.val : ℝ), fun _ _ h => Fin.ext (Nat.cast_injective h)⟩

-- Two explicit values avoid any choice of a real-coordinate metric on a product.
example : ¬ (strictRipsGraph twoPoints 1).Adj 0 1 ∧
    ((ripsGraph 1 : SimpleGraph ℝ).comap twoPoints).Adj 0 1 := by
  have hz : twoPoints 0 = 0 := by change ((0 : ℕ) : ℝ) = 0; simp
  have ho : twoPoints 1 = 1 := by change ((1 : ℕ) : ℝ) = 1; simp
  norm_num [strictRipsGraph, ripsGraph_adj, hz, ho, Real.dist_eq]

-- A singleton has no off-diagonal critical distances.
example {X : Type*} [MetricSpace X] (p : Fin 1 ↪ X) : ripsOnePairCount p = 0 := by
  classical
  have h (e : Fin 1 × Fin 1) : ¬ e.1 < e.2 := by rw [Subsingleton.elim e.1 e.2]; simp
  simp [ripsOnePairCount, h]

-- Label the two parts of K₂,₂ by {0,1} and {2,3}.
private def vertices : Finset (Finset ℕ) := {∅, {0}, {1}, {2}, {3}}
private def square : Finset (Finset ℕ) := vertices ∪ {{0, 2}, {0, 3}, {1, 2}, {1, 3}}
private def tetrahedron : Finset (Finset ℕ) := ({0, 1, 2, 3} : Finset ℕ).powerset

-- Expose the finite filter with the graph's decidable adjacency, rather than classical choice.
private theorem eval_flag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    flagFaces G = (Finset.univ.filter
      (fun s : Finset (Fin n) => G.IsClique (s : Set (Fin n)))).image
      (fun s => s.map Fin.valEmbedding) := by
  unfold flagFaces
  congr 1
  ext s
  simp

private theorem edgeless_faces : flagFaces (⊥ : SimpleGraph (Fin 4)) = vertices := by
  rw [eval_flag]
  decide +kernel

private theorem cycle_faces : flagFaces (balancedFlagGraph 4) = square := by
  let _ : DecidableRel (balancedFlagGraph 4).Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))
  rw [eval_flag]
  decide +kernel

private theorem simplex_faces : flagFaces (⊤ : SimpleGraph (Fin 4)) = tetrahedron := by
  rw [eval_flag]
  decide +kernel

-- The three tree edges 02, 03 and 12 give three independent columns. The fourth
-- boundary column (13) is −02 + 03 + 12, so these columns also span the range.
private def treeEdge : Fin 3 → facesOfCard square 2 :=
  ![⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{1, 2}, by decide⟩]

private def minorRow : Fin 3 → facesOfCard square 1 :=
  ![⟨{1}, by decide⟩, ⟨{2}, by decide⟩, ⟨{3}, by decide⟩]

private theorem square_rank : (boundaryMatrix square 1).rank = 3 := by
  let A := boundaryMatrix square 1
  let T := A.submatrix id treeEdge
  let C : Matrix (Fin 3) (facesOfCard square 2) ℚ := fun i e =>
    if e = treeEdge i then 1 else if e.val = {1, 3} then ![-1,1,1] i else 0
  have hfac : T * C = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  have hu := (T.rank_mul_le_left C).trans T.rank_le_card_width
  rw [hfac] at hu
  have hl := A.rank_submatrix_le minorRow treeEdge
  have hd : (A.submatrix minorRow treeEdge).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    decide +kernel
  rw [Matrix.rank_of_det_ne_zero hd] at hl
  exact le_antisymm hu hl

private theorem square_triangles : boundaryMatrix square 2 = 0 := by
  ext _ t
  have h : facesOfCard square 3 = ∅ := by decide
  exact (Finset.notMem_empty t.val ((congrArg (t.val ∈ ·) h).mp t.property)).elim

private theorem cycle_betti : flagBettiOne (balancedFlagGraph 4) = 1 := by
  have h : (facesOfCard square 2).card = 4 := by decide
  rw [flagBettiOne, cycle_faces, reducedBetti]
  simp [h, square_rank, square_triangles]

private theorem square_birth : oneBirthMultiplicity vertices square = 1 := by
  let Z := LinearMap.ker (boundaryMatrix square 1).mulVecLin
  have hZ : Module.finrank ℚ Z = 1 := by
    have h := (boundaryMatrix square 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Matrix.finrank_range_mulVecLin, square_rank, Module.finrank_pi] at h
    change 3 + Module.finrank ℚ Z = 4 at h
    omega
  have hold : (⨅ (e : facesOfCard square 2) (_ : e.val ∉ vertices),
      LinearMap.ker ((LinearMap.proj e : (_ → ℚ) →ₗ[ℚ] ℚ).comp Z.subtype)) = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    apply Subtype.ext
    funext e
    have he : e.val ∉ vertices := by fin_cases e <;> decide
    simp only [Submodule.mem_iInf] at hz
    exact hz e he
  unfold oneBirthMultiplicity
  dsimp only
  rw [hold, square_triangles, Matrix.mulVecLin_zero, LinearMap.range_zero, bot_sup_eq,
    Submodule.comap_bot, Submodule.ker_subtype]
  exact ((⊥ : Submodule ℚ Z).quotEquivOfEqBot rfl).finrank_eq.trans hZ

-- Coning a face not containing 0 to vertex 0 gives a contracting homotopy of
-- the tetrahedron in degree one. The apex is first in the boundary orientation.
private def cone (k : ℕ) :
    Matrix (facesOfCard tetrahedron (k + 1)) (facesOfCard tetrahedron k) ℚ :=
  fun s t => if 0 ∉ t.val ∧ insert 0 t.val = s.val then 1 else 0

private theorem simplex_birth (K : Finset (Finset ℕ)) :
    oneBirthMultiplicity K tetrahedron = 0 := by
  let A := boundaryMatrix tetrahedron 1
  let B := boundaryMatrix tetrahedron 2
  have hcone : B * cone 2 + cone 1 * A = 1 := by
    ext e f
    fin_cases e <;> fin_cases f <;> decide +kernel
  have hb : (LinearMap.range B.mulVecLin).comap A.mulVecLin.ker.subtype = ⊤ := by
    apply top_unique
    intro z _
    refine ⟨(cone 2).mulVec z.val, ?_⟩
    have hz : A.mulVec z.val = 0 := z.property
    have h := congrArg (fun M => M.mulVec z.val) hcone
    simpa [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hz] using h
  unfold oneBirthMultiplicity
  dsimp only
  rw [hb, sup_top_eq]
  exact Module.finrank_zero_of_subsingleton

-- Distances in the four-cycle: 0 on the diagonal, 1 across parts, 2 otherwise.
private def steps (i j : Fin 4) : ℕ :=
  if i = j then 0 else if decide (i.val < 2) = decide (j.val < 2) then 2 else 1

private noncomputable local instance : MetricSpace (Fin 4) where
  dist i j := (steps i j : ℝ)
  dist_self i := by simp [steps]
  dist_comm i j := by
    have h : ∀ a b, steps a b = steps b a := by decide
    exact_mod_cast h i j
  dist_triangle i j k := by
    have h : ∀ a b c, steps a c ≤ steps a b + steps b c := by decide
    exact_mod_cast h i j k
  eq_of_dist_eq_zero {i j} h := by
    have hz : steps i j = 0 := by exact_mod_cast h
    exact (by decide : ∀ a b, steps a b = 0 → a = b) i j hz

private abbrev cloud : Fin 4 ↪ Fin 4 := Function.Embedding.refl _

private theorem strict_one : strictRipsGraph cloud 1 = ⊥ := by
  ext i j
  change (i ≠ j ∧ (steps i j : ℝ) < 1) ↔ False
  norm_cast
  revert i j
  decide

private theorem closed_one : ((ripsGraph 1 : SimpleGraph (Fin 4)).comap cloud) =
    balancedFlagGraph 4 := by
  ext i j
  change (i ≠ j ∧ (steps i j : ℝ) ≤ 1) ↔ decide (i.val < 2) ≠ decide (j.val < 2)
  norm_cast
  revert i j
  decide

private theorem strict_two : strictRipsGraph cloud 2 = balancedFlagGraph 4 := by
  ext i j
  change (i ≠ j ∧ (steps i j : ℝ) < 2) ↔ decide (i.val < 2) ≠ decide (j.val < 2)
  norm_cast
  revert i j
  decide

private theorem closed_two : ((ripsGraph 2 : SimpleGraph (Fin 4)).comap cloud) = ⊤ := by
  ext i j
  change (i ≠ j ∧ (steps i j : ℝ) ≤ 2) ↔ i ≠ j
  norm_cast
  revert i j
  decide

private theorem critical_distances :
    (((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun e => e.1 < e.2)).image
      (fun e => dist (cloud e.1) (cloud e.2))) = {1, 2} := by
  let pairs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun e => e.1 < e.2)
  have hs : pairs.image (fun e => steps e.1 e.2) = {1, 2} := by decide +kernel
  classical
  change pairs.image (((↑) : ℕ → ℝ) ∘ fun e => steps e.1 e.2) = _
  rw [← Finset.image_image, hs]
  norm_num

-- At 1 all four sides arrive together (one birth); at 2 the diagonals and
-- triangles arrive together (no birth). The test exercises the actual stage sum.
private theorem four_cycle_pair_count : ripsOnePairCount cloud = 1 := by
  classical
  unfold ripsOnePairCount
  dsimp only
  rw [critical_distances]
  norm_num [strict_one, closed_one, strict_two, closed_two, edgeless_faces, cycle_faces,
    simplex_faces, square_birth, simplex_birth]

end MathlibExtTest.Topology.TDA
