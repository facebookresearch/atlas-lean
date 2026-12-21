/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.BarJointRigidity
public import MathlibExt.Geometry.Euclidean.UnitBallGraph

/-!
# Identifiability of haploid single-cell 3D genome reconstruction

In a haploid cell each genomic locus (bead) `i : Fin n` has one position `X i ∈ ℝ^d`
(`HaploidStructure n d`). Under the contact-threshold model a single-cell Hi-C experiment
records the `0/1` contact matrix `contactMatrix dc X`, whose entry `(i, j)` is `1` exactly when
`i ≠ j` and the beads lie within the contact threshold `dc`. When distances are measured on
the edges of a data graph `G` on the beads (`measuredDistances G X`), the structure is
identifiable if every structure with the same measured distances is congruent to it
(`IsIdentifiable`).

## Main results

* `contactMatrix_eq_one_iff`: for `dc > 0`, the contact matrix is the adjacency matrix of the
  unit ball graph of `X / dc`.
* `exists_pairwise_not_similar_contactMatrix`: for `n ≥ 3`, `d ≥ 1` and `dc > 0`, every
  structure has a sequence of structures with the same contact matrix, no two of them similar;
  contact data alone never identify the structure, even up to scaling.
* `isIdentifiable_iff_isGloballyRigid`: identifiability from distances on `G` is global
  rigidity of the framework `(G, X)`.
* `isIdentifiable_of_pathPower_le`: if the data graph contains every pair of beads at most
  `d + 1` apart along the backbone, then every generic structure in `ℝ^d` is identifiable.
* `isIdentifiable_pathPower_four`: in `ℝ^3`, distances between all beads at most `4` apart
  along the backbone identify every generic structure.

## References

* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  Section 2.2 (bead model and contact matrices), Section 3 (threshold model, Lemma 3.4) and
  Section 4.3 (equality constraints, Lemma 4.6).
-/

@[expose] public section

open MathlibExt.Geometry.Rigidity MathlibExt.Geometry.UnitBall

namespace Domains.Biology.Omics.HaploidGenomeReconstruction

/-- **Haploid bead structures.** A haploid structure of `n` beads in dimension `d` assigns one
position `X i ∈ ℝ^d` to every bead `i : Fin n`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.2 (beads with positions `X = [x_1, …, x_n]^T ∈ ℝ^{n × d}`). -/
abbrev HaploidStructure (n d : ℕ) : Type := Fin n → EuclideanSpace ℝ (Fin d)

variable {n d : ℕ}

open scoped Classical in
/-- **Single-cell contact matrix of the threshold model.** For a contact threshold `dc` and a
haploid structure `X`, the entry `(i, j)` of `contactMatrix dc X` is `1` when `i ≠ j` and
`dist (X i) (X j) ≤ dc`, and `0` otherwise.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.2 and Section 3 (threshold model with contact distance `d_c`). -/
noncomputable def contactMatrix (dc : ℝ) (X : HaploidStructure n d) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ dist (X i) (X j) ≤ dc then 1 else 0

open scoped Classical in
/-- **Measured distances on a data graph.** For a data graph `G` on the beads and a haploid
structure `X`, `measuredDistances G X i j` is `dist (X i) (X j)` when `i` and `j` are adjacent
in `G`, and `0` otherwise.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.2 (known distances between neighbouring beads and from microscopy data). -/
noncomputable def measuredDistances (G : SimpleGraph (Fin n)) (X : HaploidStructure n d) :
    Fin n → Fin n → ℝ :=
  fun i j ↦ if G.Adj i j then dist (X i) (X j) else 0

/-- **Identifiable reconstruction.** A haploid structure `X` is identifiable from distances
measured on the data graph `G` when every haploid structure `Y` with
`measuredDistances G Y = measuredDistances G X` is congruent to `X`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.2, Table 1 ("uniqueness for fixed edge lengths"). -/
def IsIdentifiable (G : SimpleGraph (Fin n)) (X : HaploidStructure n d) : Prop :=
  ∀ Y : HaploidStructure n d, measuredDistances G Y = measuredDistances G X → Congruent Y X

private theorem dist_smul_of_pos {c : ℝ} (hc : 0 < c) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (c • x) (c • y) = c * dist x y := by
  rw [dist_smul₀, Real.norm_of_nonneg hc.le]

/-- **The contact matrix is the adjacency matrix of a unit ball graph.** For a contact
threshold `dc > 0`, the entry `(i, j)` of `contactMatrix dc X` is `1` exactly when `i` and `j`
are adjacent in the unit ball graph of the rescaled structure `k ↦ dc⁻¹ • X k`, and it is `0`
otherwise.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 3.2 (the Hi-C matrix is the adjacency matrix of a unit ball graph). -/
theorem contactMatrix_eq_one_iff {dc : ℝ} (hdc : 0 < dc) (X : HaploidStructure n d)
    (i j : Fin n) :
    contactMatrix dc X i j = 1 ↔ (unitBallGraph fun k ↦ dc⁻¹ • X k).Adj i j := by
  rw [unitBallGraph_adj, dist_smul_of_pos (inv_pos.mpr hdc), inv_mul_le_iff₀ hdc, mul_one]
  simp only [contactMatrix, Matrix.of_apply]
  split_ifs with h <;> simp [h]

/-- **Contact data never identify the structure.** Let `n ≥ 3`, `d ≥ 1` and `dc > 0`. For
every haploid structure `X` of `n` beads in `ℝ^d` there is a sequence of haploid structures
`f k`, each with the contact matrix of `X`, no two of which are similar (their pairwise
distances are not proportional).

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 3.4. -/
theorem exists_pairwise_not_similar_contactMatrix (h3 : 3 ≤ n) (hd : 1 ≤ d) {dc : ℝ}
    (hdc : 0 < dc) (X : HaploidStructure n d) :
    ∃ f : ℕ → HaploidStructure n d, (∀ k, contactMatrix dc (f k) = contactMatrix dc X) ∧
      Pairwise fun k l ↦ ¬ Similar (f k) (f l) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨g, hg, hgsim⟩ := exists_pairwise_not_similar_unitBallGraph
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact h3) fun k ↦ dc⁻¹ • X k
  refine ⟨fun k i ↦ dc • g k i, fun k ↦ ?_, fun k l hkl hsim ↦ hgsim hkl ?_⟩
  · have hscale : (fun i ↦ dc⁻¹ • (fun i ↦ dc • g k i) i) = g k := by
      funext i
      simp [smul_smul, inv_mul_cancel₀ hdc.ne']
    ext i j
    have h1 := contactMatrix_eq_one_iff hdc (fun i ↦ dc • g k i) i j
    have h2 := contactMatrix_eq_one_iff hdc X i j
    rw [hscale, hg k] at h1
    have h01 : ∀ Y : HaploidStructure n d, contactMatrix dc Y i j = 0 ∨
        contactMatrix dc Y i j = 1 := fun Y ↦ by
      simp only [contactMatrix, Matrix.of_apply]
      split_ifs <;> simp
    rcases h01 (fun i ↦ dc • g k i) with h | h <;> rcases h01 X with h' | h'
    · rw [h, h']
    · exact absurd (h1.mpr (h2.mp h')) (by rw [h]; decide)
    · exact absurd (h2.mpr (h1.mp h)) (by rw [h']; decide)
    · rw [h, h']
  · obtain ⟨r, hr, hrd⟩ := similar_iff_exists_pos_dist_eq.mp hsim
    refine similar_iff_exists_pos_dist_eq.mpr ⟨r, hr, fun i j ↦ ?_⟩
    have := hrd i j
    simp only [dist_smul_of_pos hdc] at this
    have h' : dc * (dist (g k i) (g k j) - r * dist (g l i) (g l j)) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' hdc.ne'
    · linarith

/-- **Identifiability is global rigidity.** A haploid structure `X` is identifiable from
distances measured on the data graph `G` exactly when the framework `(G, X)` is globally
rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Remark 4.3 and Section 4.3 (a unique solution is global rigidity). -/
theorem isIdentifiable_iff_isGloballyRigid {G : SimpleGraph (Fin n)}
    {X : HaploidStructure n d} : IsIdentifiable G X ↔ IsGloballyRigid G X := by
  classical
  constructor
  · intro h Y hY
    refine h Y (funext fun i ↦ funext fun j ↦ ?_)
    by_cases hij : G.Adj i j
    · simp [measuredDistances, hij, hY hij]
    · simp [measuredDistances, hij]
  · intro h Y hY
    refine h Y fun i j hij ↦ ?_
    have := congrFun (congrFun hY i) j
    simpa [measuredDistances, hij] using this

/-- **Backbone distances identify generic structures.** Let `G` be a data graph on `n` beads
that contains `pathPower n (d + 1)`, so every two beads at most `d + 1` apart along the
backbone have a measured distance. Then every generic haploid structure `X` in `ℝ^d` is
identifiable from the distances measured on `G`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 4.6. -/
theorem isIdentifiable_of_pathPower_le {G : SimpleGraph (Fin n)}
    (hG : pathPower n (d + 1) ≤ G) {X : HaploidStructure n d}
    (hX : IsGenericConfiguration X) : IsIdentifiable G X :=
  isIdentifiable_iff_isGloballyRigid.mpr
    ((isGenericallyGloballyRigid_pathPower n d X hX).mono hG)

/-- **Three-dimensional identifiability from backbone distances.** For every generic haploid
structure `X` of `n` beads in `ℝ^3`, the distances between all beads at most `4` apart along
the backbone identify `X` up to congruence.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 4.6 with `d = 3`. -/
theorem isIdentifiable_pathPower_four {X : HaploidStructure n 3}
    (hX : IsGenericConfiguration X) : IsIdentifiable (pathPower n 4) X :=
  isIdentifiable_of_pathPower_le le_rfl hX

end Domains.Biology.Omics.HaploidGenomeReconstruction
