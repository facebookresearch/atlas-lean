/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Topology.MetricSpace.Congruence

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Global rigidity of bar-joint frameworks

A bar-joint framework is a graph `G` on a vertex type `V` together with a realization
`ρ : V → P` in a metric space. A second realization `q` is equivalent to `ρ` if every edge
has the same length in `q` and in `ρ` (`IsEquivalentFramework`); `(G, ρ)` is globally rigid
if every equivalent realization in the same space is congruent to `ρ` in the sense of
Mathlib's `Congruent`, that is, has the same distance between every pair of vertices
(`IsGloballyRigid`). It is rigid if, for some `ε > 0`, the equivalent realizations with every
vertex within distance `ε` of its position under `ρ` have only finitely many distance
matrices (`IsRigid`).

A configuration `ρ : V → ℝ^d` is generic when its coordinates are algebraically independent
over `ℚ` (`IsGenericConfiguration`), and a graph is generically globally `d`-rigid when every
generic configuration in `ℝ^d` gives a globally rigid framework
(`IsGenericallyGloballyRigid`). The `k`-th power of the path on `Fin n` joins distinct
vertices at most `k` apart (`pathPower`). Equilibrium stresses and their stress matrices are
defined for later use (`IsEquilibriumStress`, `stressMatrix`).

## Main results

* `isGloballyRigid_top`, `IsGloballyRigid.mono`, `IsGloballyRigid.isRigid`: complete graphs
  are globally rigid, adding edges preserves global rigidity, and global rigidity implies
  rigidity.
* `dist_eq_of_mem_affineSpan`: in a Euclidean affine space, if `ρ y` lies in the affine span
  of `ρ '' S` and a realization `q` keeps the distances among `S ∪ {y}` and from `x` to `S`,
  then `dist (q x) (q y) = dist (ρ x) (ρ y)`.
* `isGloballyRigid_of_vertexAddition`: adding a vertex `v` whose neighbours' positions
  affinely span the positions of all other vertices preserves global rigidity.
* `isGloballyRigid_pathPower`: if every `k` consecutive vertices of a realization of the path
  power `pathPower n k` affinely span the space, the framework is globally rigid.
* `affineIndependent_of_isGenericConfiguration`: `d + 1` distinct points of a generic
  configuration in `ℝ^d` are affinely independent.
* `exists_isGenericConfiguration`: every finite vertex type has generic configurations.
* `isGenericallyGloballyRigid_pathPower`: the `(d + 1)`-th power of a path is generically
  globally `d`-rigid.

## References

* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  Section 2.1 (frameworks, equivalence, congruence, rigidity, global rigidity, genericity),
  Section 4.3 (equilibrium stresses, stress matrices, graph powers, Lemma 4.6).
-/

@[expose] public section

open scoped Congruent

namespace MathlibExt.Geometry.Rigidity

variable {V : Type*}

section Metric

variable {P : Type*} [MetricSpace P]

/-- **Equivalent realizations of a framework.** For a graph `G` on `V` and realizations
`ρ q : V → P`, `q` is equivalent to `ρ` when `dist (q i) (q j) = dist (ρ i) (ρ j)` for every
edge `ij` of `G`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (equivalent frameworks via the rigidity map). -/
def IsEquivalentFramework (G : SimpleGraph V) (ρ q : V → P) : Prop :=
  ∀ ⦃i j : V⦄, G.Adj i j → dist (q i) (q j) = dist (ρ i) (ρ j)

/-- **Globally rigid framework.** The framework `(G, ρ)` with `ρ : V → P` is globally rigid
when every realization `q : V → P` in the same space that is equivalent to `ρ` is congruent
to it: `Congruent q ρ`, that is, `q` and `ρ` have equal extended distances between every
pair of vertices.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (global rigidity). -/
def IsGloballyRigid (G : SimpleGraph V) (ρ : V → P) : Prop :=
  ∀ q : V → P, IsEquivalentFramework G ρ q → Congruent q ρ

/-- **Rigid framework.** The framework `(G, ρ)` with `ρ : V → P` is rigid when there is
`ε > 0` such that the realizations `q` equivalent to `ρ` with `dist (q i) (ρ i) < ε` for
every vertex `i` have only finitely many distance matrices `fun i j ↦ dist (q i) (q j)`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (rigid and flexible frameworks, flexibility through continuous motions). -/
def IsRigid (G : SimpleGraph V) (ρ : V → P) : Prop :=
  ∃ ε > 0, ((fun q : V → P ↦ fun i j ↦ dist (q i) (q j)) ''
    {q | (∀ i, dist (q i) (ρ i) < ε) ∧ IsEquivalentFramework G ρ q}).Finite

/-- **Complete graphs are globally rigid.** For every realization `ρ : V → P`, the framework
of the complete graph on `V` is globally rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3, proof of Lemma 4.6 (complete graphs are globally `d`-rigid). -/
theorem isGloballyRigid_top (ρ : V → P) : IsGloballyRigid (⊤ : SimpleGraph V) ρ := by
  intro q hq
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · exact hq hij

/-- **Adding edges preserves global rigidity.** If `G ≤ H` and the framework `(G, ρ)` is
globally rigid, then so is `(H, ρ)`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (global rigidity: every equivalent framework is congruent). -/
theorem IsGloballyRigid.mono {G H : SimpleGraph V} {ρ : V → P} (hGH : G ≤ H)
    (hG : IsGloballyRigid G ρ) : IsGloballyRigid H ρ :=
  fun q hq ↦ hG q fun _ _ hij ↦ hq (hGH hij)

/-- **Global rigidity implies rigidity.** If the framework `(G, ρ)` is globally rigid, then it
is rigid: every equivalent realization has the distance matrix of `ρ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 and Remark 4.3 (global rigidity and rigidity). -/
theorem IsGloballyRigid.isRigid {G : SimpleGraph V} {ρ : V → P} (hG : IsGloballyRigid G ρ) :
    IsRigid G ρ := by
  refine ⟨1, one_pos, (Set.finite_singleton fun i j ↦ dist (ρ i) (ρ j)).subset ?_⟩
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  funext i j
  exact congruent_iff_dist_eq.mp (hG q hq) i j

end Metric

/-- **Powers of a path.** For `n k : ℕ`, `pathPower n k` is the graph on `Fin n` in which
distinct vertices `i` and `j` are adjacent exactly when `|i - j| ≤ k`, written as
`i ≤ j + k` and `j ≤ i + k` in `ℕ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3 (the `k`-th power of a graph, applied to a path). -/
def pathPower (n k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i : ℕ) ≤ j + k ∧ (j : ℕ) ≤ i + k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Decidable adjacency in path powers.** Adjacency in `pathPower n k` is decided by the
three conditions `i ≠ j`, `i ≤ j + k` and `j ≤ i + k` of its definition.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3 (the `k`-th power of a graph). -/
instance (n k : ℕ) : DecidableRel (pathPower n k).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ (i : ℕ) ≤ j + k ∧ (j : ℕ) ≤ i + k))

/-- **Adjacency in a path power.** Distinct vertices of `pathPower n k` are adjacent exactly
when their indices differ by at most `k`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3 (the `k`-th power of a graph). -/
theorem pathPower_adj {n k : ℕ} {i j : Fin n} :
    (pathPower n k).Adj i j ↔ i ≠ j ∧ (i : ℕ) ≤ j + k ∧ (j : ℕ) ≤ i + k :=
  Iff.rfl

/-- **The first path power is the path.** `pathPower n 1` is Mathlib's path graph on
`Fin n`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.2 (the backbone joins neighbouring beads). -/
theorem pathPower_one (n : ℕ) : pathPower n 1 = SimpleGraph.pathGraph n := by
  ext i j
  rw [pathPower_adj, SimpleGraph.pathGraph_adj, ne_eq, Fin.ext_iff]
  omega

section Euclidean

variable {W P : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace P]
  [NormedAddTorsor W P]

/-- **Distances to a point in an affine span are determined.** Let `ρ q : V → P` be
realizations in a Euclidean affine space, `S` a set of vertices and `x y` vertices. Assume
that `ρ y` lies in the affine span of `ρ '' S`, that `q` and `ρ` have the same distance
between every two vertices of `S`, between `y` and every vertex of `S`, and between `x` and
every vertex of `S`. Then `dist (q x) (q y) = dist (ρ x) (ρ y)`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3, proof of Lemma 4.6 (vertex additions whose neighbours affinely
span `ℝ^d`). -/
theorem dist_eq_of_mem_affineSpan {ρ q : V → P} {S : Set V} {x y : V}
    (hy : ρ y ∈ affineSpan ℝ (ρ '' S))
    (hS : ∀ a ∈ S, ∀ b ∈ S, dist (q a) (q b) = dist (ρ a) (ρ b))
    (hSy : ∀ a ∈ S, dist (q a) (q y) = dist (ρ a) (ρ y))
    (hSx : ∀ a ∈ S, dist (q a) (q x) = dist (ρ a) (ρ x)) :
    dist (q x) (q y) = dist (ρ x) (ρ y) := by
  rw [Set.image_eq_range] at hy
  obtain ⟨s, w, hw, hρy⟩ := eq_affineCombination_of_mem_affineSpan hy
  have key : ∀ z : V, (∀ a ∈ S, dist (q a) (q z) = dist (ρ a) (ρ z)) →
      dist (s.affineCombination ℝ (fun a : S ↦ q a) w) (q z) ^ 2 =
        dist (s.affineCombination ℝ (fun a : S ↦ ρ a) w) (ρ z) ^ 2 := by
    intro z hz
    rw [EuclideanGeometry.dist_affineCombination_const_sq _ _ hw,
      EuclideanGeometry.dist_affineCombination_const_sq _ _ hw]
    have h1 : ∀ i ∈ s, w i * dist (q i) (q z) ^ 2 = w i * dist (ρ i) (ρ z) ^ 2 :=
      fun i _ ↦ by rw [hz _ i.2]
    have h2 : ∀ i ∈ s, ∀ j ∈ s, w i * w j * dist (q i) (q j) ^ 2 =
        w i * w j * dist (ρ i) (ρ j) ^ 2 :=
      fun i _ j _ ↦ by rw [hS _ i.2 _ j.2]
    rw [Finset.sum_congr rfl h1,
      Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl (h2 i hi)]
  have hqy : s.affineCombination ℝ (fun a : S ↦ q a) w = q y := by
    have h := key y hSy
    rw [← hρy, dist_self, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at h
    exact dist_eq_zero.mp h
  have h := key x hSx
  rw [hqy, ← hρy] at h
  rw [dist_comm (q x), dist_comm (ρ x)]
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- **Vertex addition preserves global rigidity.** Let `G` be a graph on `V`, `v` a vertex and
`ρ : V → P` a realization in a Euclidean affine space. Assume that the framework of the
subgraph induced on the vertices other than `v`, realized by the restriction of `ρ`, is
globally rigid, and that `ρ w` lies in the affine span of the positions of the neighbours
of `v` for every vertex `w ≠ v`. Then the framework `(G, ρ)` is globally rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3, proof of Lemma 4.6 (adding a vertex of degree `d + 1` preserves global
rigidity when its neighbours affinely span `ℝ^d`). -/
theorem isGloballyRigid_of_vertexAddition {G : SimpleGraph V} {ρ : V → P} (v : V)
    (hG : IsGloballyRigid (G.induce {w | w ≠ v}) fun w : {w | w ≠ v} ↦ ρ w)
    (hspan : ∀ w, w ≠ v → ρ w ∈ affineSpan ℝ (ρ '' G.neighborSet v)) :
    IsGloballyRigid G ρ := by
  intro q hq
  have hold : ∀ a b, a ≠ v → b ≠ v → dist (q a) (q b) = dist (ρ a) (ρ b) := by
    intro a b ha hb
    have h := hG (fun w : {w | w ≠ v} ↦ q w) fun i j hij ↦ hq hij
    exact congruent_iff_dist_eq.mp h ⟨a, ha⟩ ⟨b, hb⟩
  have hv : ∀ b, b ≠ v → dist (q v) (q b) = dist (ρ v) (ρ b) := by
    intro b hb
    refine dist_eq_of_mem_affineSpan (S := G.neighborSet v) (hspan b hb) ?_ ?_ ?_
    · exact fun a ha c hc ↦ hold a c (G.ne_of_adj ha).symm (G.ne_of_adj hc).symm
    · exact fun a ha ↦ hold a b (G.ne_of_adj ha).symm hb
    · exact fun a ha ↦ hq ha.symm
  refine congruent_iff_dist_eq.mpr fun a b ↦ ?_
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha hb
    simp
  · subst ha
    exact hv b hb
  · subst hb
    rw [dist_comm, dist_comm (ρ a)]
    exact hv a ha
  · exact hold a b ha hb

/-- **Global rigidity of path powers.** Let `ρ : Fin n → P` realize the path power
`pathPower n k` in a Euclidean affine space, and assume that for every `m` with
`m + k ≤ n` the positions of the `k` consecutive vertices `m, …, m + k - 1` affinely span
the whole space. Then the framework `(pathPower n k, ρ)` is globally rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 4.6 and its proof. -/
theorem isGloballyRigid_pathPower {n k : ℕ} (ρ : Fin n → P)
    (hspan : ∀ m : ℕ, m + k ≤ n →
      affineSpan ℝ (ρ '' {i : Fin n | m ≤ (i : ℕ) ∧ (i : ℕ) < m + k}) = ⊤) :
    IsGloballyRigid (pathPower n k) ρ := by
  intro q hq
  have key : ∀ m : ℕ, ∀ i j : Fin n, (i : ℕ) < m → (j : ℕ) < m →
      dist (q i) (q j) = dist (ρ i) (ρ j) := by
    intro m
    induction m with
    | zero => intro i j hi; omega
    | succ m ih =>
      intro i j hi hj
      by_cases hm : m ≤ k
      · by_cases hij : i = j
        · subst hij
          simp
        · exact hq ⟨hij, by omega, by omega⟩
      · have main : ∀ a b : Fin n, (a : ℕ) = m → (b : ℕ) < m →
            dist (q a) (q b) = dist (ρ a) (ρ b) := by
          intro a b ha hb
          have hwin : m - k + k ≤ n := by omega
          refine dist_eq_of_mem_affineSpan
            (S := {i : Fin n | m - k ≤ (i : ℕ) ∧ (i : ℕ) < m - k + k}) ?_ ?_ ?_ ?_
          · rw [hspan (m - k) hwin]
            exact AffineSubspace.mem_top _ _ _
          · rintro c ⟨-, hc⟩ e ⟨-, he⟩
            exact ih c e (by omega) (by omega)
          · rintro c ⟨-, hc⟩
            exact ih c b (by omega) hb
          · rintro c ⟨hc1, hc2⟩
            exact hq ⟨fun h ↦ by rw [h] at hc2; omega, by omega, by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi <;>
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
        · exact ih i j hi hj
        · rw [dist_comm, dist_comm (ρ i)]
          exact main j i hj hi
        · exact main i j hi hj
        · have hij : i = j := Fin.ext (hi.trans hj.symm)
          subst hij
          simp
  exact congruent_iff_dist_eq.mpr fun i j ↦ key n i j i.2 j.2

end Euclidean

section Generic

/-- **Generic configurations.** A configuration `ρ : V → ℝ^d` is generic when the family of
its coordinates `ρ i k`, indexed by `(i, k) ∈ V × Fin d`, is algebraically independent over
`ℚ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (generic frameworks). -/
def IsGenericConfiguration {d : ℕ} (ρ : V → EuclideanSpace ℝ (Fin d)) : Prop :=
  AlgebraicIndependent ℚ fun p : V × Fin d ↦ ρ p.1 p.2

/-- **Generically globally rigid graphs.** A graph `G` on `V` is generically globally
`d`-rigid when the framework `(G, ρ)` is globally rigid for every generic configuration
`ρ : V → ℝ^d`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (global `d`-rigidity of graphs in the generic case). -/
def IsGenericallyGloballyRigid (d : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ → IsGloballyRigid G ρ

/-- **Augmented coordinate matrix.** The `(d + 1) × (d + 1)` matrix whose row `i` is
`(1, x i 0, …, x i (d - 1))`. -/
private def augmented {d : ℕ} {R : Type*} [One R] (x : Fin (d + 1) → Fin d → R) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases 1 (x i) j

private theorem affineIndependent_of_det_ne_zero {d : ℕ}
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (h : (augmented fun i k ↦ p i k).det ≠ 0) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw 0,
    Finset.weightedVSubOfPoint_apply] at hv
  simp only [vsub_eq_sub, sub_zero] at hv
  have hvec : Matrix.vecMul w (augmented fun i k ↦ p i k) = 0 := by
    funext j
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · simpa [Matrix.vecMul, dotProduct, augmented] using hw
    · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hv
      simpa [Matrix.vecMul, dotProduct, augmented] using hk
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero h hvec
  intro i
  simp [h0]

private noncomputable def detPoly {d : ℕ} (f : Fin (d + 1) → V) :
    MvPolynomial (V × Fin d) ℚ :=
  (augmented fun i k ↦ MvPolynomial.X (f i, k)).det

private theorem aeval_detPoly {d : ℕ} (f : Fin (d + 1) → V) (x : V × Fin d → ℝ) :
    MvPolynomial.aeval x (detPoly f) = (augmented fun i k ↦ x (f i, k)).det := by
  have h := (MvPolynomial.aeval x : MvPolynomial (V × Fin d) ℚ →ₐ[ℚ] ℝ).toRingHom.map_det
    (augmented fun i k ↦ MvPolynomial.X (f i, k))
  rw [detPoly]
  refine h.trans (congrArg Matrix.det ?_)
  ext i j
  refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [augmented]

private theorem detPoly_ne_zero {d : ℕ} {f : Fin (d + 1) → V} (hf : Function.Injective f) :
    detPoly f ≠ 0 := by
  classical
  intro h0
  have h1 := aeval_detPoly f fun p ↦ if p.1 = f p.2.succ then 1 else 0
  rw [h0, map_zero] at h1
  have hmat : (augmented fun i k ↦ if f i = f k.succ then (1 : ℝ) else 0) =
      augmented fun i k ↦ if i = k.succ then (1 : ℝ) else 0 := by
    simp only [hf.eq_iff]
  have hdet : (augmented fun (i : Fin (d + 1)) (k : Fin d) ↦
      if i = k.succ then (1 : ℝ) else 0).det = 1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : (augmented fun (i : Fin (d + 1)) (k : Fin d) ↦
        if i = k.succ then (1 : ℝ) else 0).submatrix Fin.succ Fin.succ = 1 := by
      ext a b
      simp [augmented, Matrix.one_apply]
    have hz : ∀ i : Fin d, ((0 : Fin (d + 1)) = i.succ) = False :=
      fun i ↦ eq_false (Fin.succ_ne_zero i).symm
    simp only [Fin.succAbove_zero, hsub, Matrix.det_one]
    simp [augmented, hz]
  simp only at h1
  rw [hmat, hdet] at h1
  exact one_ne_zero h1.symm

/-- **Generic points are affinely independent.** If `ρ : V → ℝ^d` is generic and
`f : Fin (d + 1) → V` is injective, then the `d + 1` points `ρ (f 0), …, ρ (f d)` are
affinely independent.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3, proof of Lemma 4.6 (the `d + 1` neighbours affinely span `ℝ^d` in the
generic case). -/
theorem affineIndependent_of_isGenericConfiguration {d : ℕ}
    {ρ : V → EuclideanSpace ℝ (Fin d)} (hρ : IsGenericConfiguration ρ)
    {f : Fin (d + 1) → V} (hf : Function.Injective f) : AffineIndependent ℝ (ρ ∘ f) := by
  apply affineIndependent_of_det_ne_zero
  intro h
  apply detPoly_ne_zero hf
  apply hρ.eq_zero_of_aeval_eq_zero
  rw [aeval_detPoly]
  exact h

/-- **Generic points span.** If `ρ : V → ℝ^d` is generic and `f : Fin (d + 1) → V` is
injective, then the points `ρ (f 0), …, ρ (f d)` affinely span `ℝ^d`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3, proof of Lemma 4.6 (the `d + 1` neighbours affinely span `ℝ^d` in the
generic case). -/
theorem affineSpan_eq_top_of_isGenericConfiguration {d : ℕ}
    {ρ : V → EuclideanSpace ℝ (Fin d)} (hρ : IsGenericConfiguration ρ)
    {f : Fin (d + 1) → V} (hf : Function.Injective f) :
    affineSpan ℝ (Set.range (ρ ∘ f)) = ⊤ :=
  (affineIndependent_of_isGenericConfiguration hρ hf
    ).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

/-- **Existence of generic configurations.** For a finite vertex type `V` and every `d`,
some configuration `ρ : V → ℝ^d` is generic.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 2.1 (almost all realisations are generic). -/
theorem exists_isGenericConfiguration [Finite V] (d : ℕ) :
    ∃ ρ : V → EuclideanSpace ℝ (Fin d), IsGenericConfiguration ρ := by
  classical
  have : FaithfulSMul ℚ ℝ :=
    (faithfulSMul_iff_algebraMap_injective ℚ ℝ).2 (algebraMap ℚ ℝ).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hinf : s.Infinite := by
    intro hfin
    have := hfin.to_subtype
    have := hs.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ
    have hc : (Set.range (MvPolynomial.aeval ((↑) : s → ℝ) :
        MvPolynomial s ℚ →ₐ[ℚ] ℝ)).Countable := Set.countable_range _
    have h2 : Cardinal.mk (Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ))) ≤ Cardinal.aleph0 := by
      rw [Algebra.adjoin_range_eq_range_aeval]
      have : Countable (MvPolynomial.aeval ((↑) : s → ℝ) :
          MvPolynomial s ℚ →ₐ[ℚ] ℝ).range := by
        rw [← Set.countable_coe_iff] at hc
        exact hc
      exact Cardinal.mk_le_aleph0
    have h3 : Cardinal.mk ℝ ≤ Cardinal.aleph0 := h1.trans (max_le h2 le_rfl)
    rw [Cardinal.mk_real] at h3
    exact absurd h3 (not_le.mpr Cardinal.aleph0_lt_continuum)
  have := hinf.to_subtype
  obtain ⟨g⟩ := nonempty_embedding_nat (V × Fin d)
  let e : V × Fin d ↪ s := g.trans (Infinite.natEmbedding s)
  refine ⟨fun i ↦ WithLp.toLp 2 fun k ↦ (e (i, k) : ℝ), ?_⟩
  have h := hs.1.comp e e.injective
  have hfun : (fun p : V × Fin d ↦ (WithLp.toLp 2 fun k ↦ (e (p.1, k) : ℝ)) p.2) =
      Subtype.val ∘ e := by
    funext p
    simp
  unfold IsGenericConfiguration
  rw [hfun]
  exact h

/-- **Path powers are generically globally rigid.** For all `n d : ℕ`, the graph
`pathPower n (d + 1)`, which joins vertices at most `d + 1` apart along a path, is
generically globally `d`-rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Lemma 4.6. -/
theorem isGenericallyGloballyRigid_pathPower (n d : ℕ) :
    IsGenericallyGloballyRigid d (pathPower n (d + 1)) := by
  intro ρ hρ
  apply isGloballyRigid_pathPower
  intro m hm
  let f : Fin (d + 1) → Fin n := fun t ↦ ⟨m + t, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    simp only [f, Fin.mk.injEq, add_right_inj] at hab
    exact Fin.ext hab
  rw [← affineSpan_eq_top_of_isGenericConfiguration hρ hf]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Function.comp_apply, f]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨i - m, by omega⟩, by congr 1; ext; simp only; omega⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨by simp only; omega, by simp only; omega⟩, rfl⟩

end Generic

section Stress

variable {W P : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace P]
  [NormedAddTorsor W P]

/-- **Equilibrium stresses.** For a graph `G` on a finite vertex type `V` and a realization
`ρ : V → P` in a Euclidean affine space, `ω : V → V → ℝ` is an equilibrium stress of
`(G, ρ)` when `ω i j = ω j i` for all `i j`, `ω i j = 0` whenever `i` and `j` are not adjacent
(so `ω i i = 0`), and `∑ j, ω i j • (ρ j -ᵥ ρ i) = 0` for every vertex `i`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3 (equilibrium stresses as vectors in the cokernel of the rigidity matrix). -/
def IsEquilibriumStress [Fintype V] (G : SimpleGraph V) (ρ : V → P) (ω : V → V → ℝ) : Prop :=
  (∀ i j, ω i j = ω j i) ∧ (∀ i j, ¬ G.Adj i j → ω i j = 0) ∧
    ∀ i, ∑ j, ω i j • (ρ j -ᵥ ρ i) = 0

/-- **Stress matrices.** For `ω : V → V → ℝ` on a finite vertex type, the stress matrix
`Ω` has off-diagonal entries `Ω i j = -ω i j` and diagonal entries `Ω i i = ∑ k, ω i k`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
Section 4.3 (the stress matrix as the Laplacian of `G` weighted by `ω`). -/
def stressMatrix [Fintype V] [DecidableEq V] (ω : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k, ω i k else -ω i j

end Stress

end MathlibExt.Geometry.Rigidity
