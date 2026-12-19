/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.TDA.FlagPersistence
import MathlibExt.Combinatorics.AcyclicLinksIntervalDecomposition
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Births in first homology when a filtration adds one edge

For rational simplicial chains, a single new edge can account for at most one birth. It gives
a birth precisely when some cycle uses it with a nonzero coefficient and no new triangle fills
through it. The result applies to the change from the strict to the closed Rips graph at each
distance of a finite metric cloud with distinct distances on unordered pairs.

## References

* J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
  *Entropy* 24 (2022), 896, Proposition 4, p. 9.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author’s online edition, §2.1, printed pp. 104–106, for the simplicial chain groups and boundary.
  The single-edge and Rips conclusions are derived here.
-/

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open LinearMap Matrix Finset

namespace MathlibExt.Topology.TDA

private abbrev ComplexSet := Finset (Finset ℕ)
private abbrev Edge (J : ComplexSet) := facesOfCard J 2
private abbrev Tri (J : ComplexSet) := facesOfCard J 3
private noncomputable abbrev cycles (J : ComplexSet) := LinearMap.ker (boundaryMatrix J 1).mulVecLin
private noncomputable abbrev coeff (J : ComplexSet) (e : Edge J) :=
  (LinearMap.proj e : (_ → ℚ) →ₗ[ℚ] ℚ).comp (cycles J).subtype
private noncomputable abbrev old (K J : ComplexSet) : Submodule ℚ (cycles J) :=
  ⨅ (e : Edge J) (_ : e.val ∉ K), (coeff J e).ker
private noncomputable abbrev bounds (J : ComplexSet) :=
  (LinearMap.range (boundaryMatrix J 2).mulVecLin).comap (cycles J).subtype

private lemma old_eq {J K : ComplexSet} (e : Edge J) (he : ∀ a : Edge J, a.val ∉ K ↔ a = e) :
    old K J = (coeff J e).ker := by
  ext z
  change (z ∈ ⨅ (a : Edge J) (_ : a.val ∉ K), (coeff J a).ker) ↔ _
  simp_rw [Submodule.mem_iInf]
  exact ⟨fun h ↦ h e ((he e).mpr rfl), fun h a ha ↦ (he a).mp ha ▸ h⟩

private lemma entry_ne {J : ComplexSet} (e : Edge J) (t : Tri J) (het : e.val ⊆ t.val) :
    boundaryMatrix J 2 e t ≠ 0 := by
  classical
  have hc := Finset.card_sdiff_of_subset het
  rw [(Finset.mem_filter.mp e.2).2, (Finset.mem_filter.mp t.2).2] at hc
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
  have hvt : v ∈ t.val := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self _)).1
  have hve : v ∉ e.val := (Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self _)).2
  have heq : t.val.erase v = e.val := by
    have h : t.val = insert v e.val := by rw [← Finset.sdiff_union_of_subset het, hv]; simp
    rw [h, Finset.erase_insert hve]
  unfold boundaryMatrix
  rw [Finset.sum_eq_single_of_mem v hvt]
  · simp [heq]
  · intro b hb hbv
    have hn : t.val.erase b ≠ e.val := fun h ↦ hbv ((t.val.erase_inj hb).mp (h.trans heq.symm))
    simp [hn]

private lemma entry_zero {J : ComplexSet} (e : Edge J) (t : Tri J) (h : ¬ e.val ⊆ t.val) :
    boundaryMatrix J 2 e t = 0 := by
  apply Finset.sum_eq_zero
  intro b _
  have hn : t.val.erase b ≠ e.val := fun eqn ↦ h (eqn ▸ t.val.erase_subset b)
  simp [hn]

/-- **Support of an oriented triangle boundary.** In the rational simplicial boundary matrix
from triangles to edges, the entry at an edge and a triangle is nonzero precisely when the
edge is a face of that triangle.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=114),
online edition, §2.1, pp. 104–105, for the alternating face formula, here for a finite family
of vertex-labelled simplices and rational coefficients. -/
public theorem triangle_boundary_ne_zero_iff {J : Finset (Finset ℕ)} (e : facesOfCard J 2)
    (t : facesOfCard J 3) : boundaryMatrix J 2 e t ≠ 0 ↔ e.val ⊆ t.val := by
  exact ⟨fun h ↦ by_contra fun hn ↦ h (entry_zero e t hn), entry_ne e t⟩

-- A boundary with a nonzero new-edge coefficient can cancel that coefficient in any cycle.
private lemma top_of_pivot {V : Type*} [AddCommGroup V] [Module ℚ V] (f : V →ₗ[ℚ] ℚ)
    (B : Submodule ℚ V) {z : V} (hz : z ∈ B) (hn : f z ≠ 0) : f.ker ⊔ B = ⊤ := by
  rw [sup_comm]
  exact top_unique ((f.span_singleton_sup_ker_eq_top hn).ge.trans
    (sup_le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)) _))

private lemma top_of_triangle {J : ComplexSet} (hJ : IsSimplicialComplex J) (e : Edge J)
    (t : Tri J) (het : e.val ⊆ t.val) : (coeff J e).ker ⊔ bounds J = ⊤ := by
  classical
  let v : Tri J → ℚ := Pi.single t 1
  let z := (boundaryMatrix J 2).mulVecLin v
  have hz : z ∈ cycles J := by
    change (boundaryMatrix J 1) *ᵥ (boundaryMatrix J 2) *ᵥ v = 0
    rw [Matrix.mulVec_mulVec, boundaryMatrix_mul_succ J hJ 1, Matrix.zero_mulVec]
  apply top_of_pivot (coeff J e) (bounds J) (z := ⟨z, hz⟩)
    (show z ∈ (boundaryMatrix J 2).mulVecLin.range from ⟨v, rfl⟩)
  change ((boundaryMatrix J 2) *ᵥ Pi.single t 1) e ≠ 0
  rw [Matrix.mulVec_single_one]
  exact entry_ne e t het

private lemma le_ker_of_no_triangle {J : ComplexSet} (e : Edge J)
    (h : ∀ t : Tri J, ¬ e.val ⊆ t.val) :
    bounds J ≤ (coeff J e).ker := by
  rintro ⟨z, hz⟩ ⟨v, hv⟩
  change z e = 0
  change (boundaryMatrix J 2) *ᵥ v = z at hv
  rw [← hv]
  change ∑ t, boundaryMatrix J 2 e t * v t = 0
  exact Finset.sum_eq_zero (fun t _ ↦ by rw [entry_zero e t (h t), zero_mul])

private lemma ker_rank {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : V →ₗ[ℚ] ℚ) : Module.finrank ℚ (V ⧸ f.ker) ≤ 1 ∧
      (Module.finrank ℚ (V ⧸ f.ker) = 1 ↔ ∃ z, f z ≠ 0) := by
  rw [f.quotKerEquivRange.finrank_eq]
  have hl := f.range.finrank_le
  rw [Module.finrank_self] at hl
  refine ⟨hl, ?_, ?_⟩
  · intro ht
    by_contra! h
    have eqz : f = 0 := LinearMap.ext h
    rw [eqz, LinearMap.range_zero, finrank_bot] at ht
    omega
  · rintro ⟨z, hz⟩
    have hne : f ≠ 0 := fun h ↦ hz (DFunLike.congr_fun h z)
    have hr := LinearMap.range_eq_top.mpr (LinearMap.surjective hne)
    rw [hr, finrank_top, Module.finrank_self]

/-- **An edge gives one birth exactly when a cycle uses it and no triangle contains it.**
Let $J$ be a finite simplicial complex with natural-number vertex labels. Designate a family
$K$ of old faces, with exactly one edge $e$ of $J$ absent from $K$. Over the rationals, the
space of one-cycles of $J$ modulo old-supported cycles and triangle boundaries has dimension
at most one. It has dimension one exactly when some one-cycle has nonzero coefficient at $e$
and no triangle of $J$ contains $e$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §2.1, printed pp. 104–106, for the simplicial chain groups and boundary.
The rational single-edge criterion is proved here.

Source: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
*Entropy* 24 (2022), 896, Proposition 4, p. 9. -/
public theorem oneBirthMultiplicity_single_edge {J K : Finset (Finset ℕ)}
    (hJ : IsSimplicialComplex J) (e : facesOfCard J 2)
    (he : ∀ a : facesOfCard J 2, a.val ∉ K ↔ a = e) :
    oneBirthMultiplicity K J ≤ 1 ∧ (oneBirthMultiplicity K J = 1 ↔
      (∃ z : LinearMap.ker (boundaryMatrix J 1).mulVecLin, z.val e ≠ 0) ∧
        ∀ t : facesOfCard J 3, ¬ e.val ⊆ t.val) := by
  classical
  change Module.finrank ℚ (_ ⧸ (old K J ⊔ bounds J)) ≤ 1 ∧
    (Module.finrank ℚ (_ ⧸ (old K J ⊔ bounds J)) = 1 ↔ _)
  rw [old_eq e he]
  by_cases h : ∀ t : Tri J, ¬ e.val ⊆ t.val
  · rw [sup_eq_left.mpr (le_ker_of_no_triangle e h), and_iff_left h]
    exact ker_rank (coeff J e)
  · obtain ⟨t, ht⟩ := not_forall.mp h
    rw [top_of_triangle hJ e t (not_not.mp ht)]
    have hr : Module.finrank ℚ (cycles J ⧸ (⊤ : Submodule ℚ (cycles J))) = 0 := by
      rw [Submodule.finrank_quotient, finrank_top, Nat.sub_self]
    rw [hr]
    exact ⟨by decide, ⟨fun hz ↦ (Nat.zero_ne_one hz).elim, fun hh ↦ (h hh.2).elim⟩⟩

private lemma mem_flag_map {n : ℕ} (G : SimpleGraph (Fin n)) (s : Finset (Fin n)) :
    s.map Fin.valEmbedding ∈ flagFaces G ↔ G.IsClique (s : Set (Fin n)) := by
  classical
  constructor
  · intro hs
    obtain ⟨t, ht, eqn⟩ := Finset.mem_image.mp hs
    obtain rfl : t = s := Finset.map_injective _ eqn
    exact (Finset.mem_filter.mp ht).2
  · intro h
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

private lemma mem_pair {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n} (hab : a ≠ b) :
    ({a, b} : Finset (Fin n)).map Fin.valEmbedding ∈ flagFaces G ↔ G.Adj a b := by
  rw [mem_flag_map, Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
  simp [hab]

private lemma edge_vertices {n : ℕ} {G : SimpleGraph (Fin n)} (e : Edge (flagFaces G)) :
    ∃ i j : Fin n, i < j ∧ e.val = ({i, j} : Finset (Fin n)).map Fin.valEmbedding := by
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp e.2
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hm
  rw [← hs, Finset.card_map] at hc
  obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
  rcases hij.lt_or_gt with h | h
  · exact ⟨i, j, h, hs.symm⟩
  · exact ⟨j, i, h, by rw [Finset.pair_comm]; exact hs.symm⟩

variable {X : Type*} [MetricSpace X] {n : ℕ} (p : Fin n ↪ X)

/-- **A Rips edge that completes a triangle contributes no birth in first homology.**
In a finite metric cloud with distinct distances on unordered pairs, fix a pair $a,b$ at
distance $r$. The rational first-homology birth multiplicity from the strict to the closed
Rips complex at $r$ is at most one. It is zero if a point of the cloud is at distance strictly
less than $r$ from both $a$ and $b$.

Source: The strict-to-closed Rips stage bound is derived here from the rational
single-edge criterion and the definition of a flag complex.

Source: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
*Entropy* 24 (2022), 896, Proposition 4, p. 9. -/
public theorem oneBirthMultiplicity_rips_single_distance
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2})
    {a b : Fin n} (hab : a < b) :
    let r := dist (p a) (p b)
    let K := flagFaces (strictRipsGraph p r)
    let J := flagFaces ((ripsGraph r : SimpleGraph X).comap p)
    oneBirthMultiplicity K J ≤ 1 ∧
      ((∃ c : Fin n, dist (p a) (p c) < r ∧ dist (p b) (p c) < r) →
        oneBirthMultiplicity K J = 0) := by
  classical
  let r := dist (p a) (p b)
  let G := strictRipsGraph p r
  let H := (ripsGraph r : SimpleGraph X).comap p
  let e : Edge (flagFaces H) := ⟨({a, b} : Finset (Fin n)).map Fin.valEmbedding,
    Finset.mem_filter.mpr ⟨(mem_pair H hab.ne).mpr ⟨p.injective.ne hab.ne, le_rfl⟩,
      by rw [Finset.card_map, Finset.card_pair hab.ne]⟩⟩
  have he : ∀ d : Edge (flagFaces H), d.val ∉ flagFaces G ↔ d = e := by
    intro d
    constructor
    · intro h
      obtain ⟨i, j, hij, hpair⟩ := edge_vertices d
      have hH := (Finset.mem_filter.mp d.2).1
      rw [hpair, mem_pair H hij.ne] at hH
      rw [hpair, mem_pair G hij.ne] at h
      have eqd : dist (p i) (p j) = r := le_antisymm hH.2 (le_of_not_gt fun hh ↦ h ⟨hij.ne, hh⟩)
      obtain eqp : (i, j) = (a, b) := hd (x₁ := (i, j)) (x₂ := (a, b)) hij hab eqd
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eqp
      exact Subtype.ext hpair
    · rintro rfl h
      exact (lt_irrefl r) ((mem_pair G hab.ne).mp h).2
  have hs := oneBirthMultiplicity_single_edge (flagFaces_isSimplicialComplex H) e he
  refine ⟨hs.1, ?_⟩
  rintro ⟨c, hac, hbc⟩
  have hca : c ≠ a := by rintro rfl; exact (lt_irrefl r) ((dist_comm (p c) (p b)).trans_lt hbc)
  have hcb : c ≠ b := by rintro rfl; exact (lt_irrefl r) hac
  have ca : H.Adj c a := ⟨p.injective.ne hca, (dist_comm _ _).trans_le hac.le⟩
  have cb : H.Adj c b := ⟨p.injective.ne hcb, (dist_comm _ _).trans_le hbc.le⟩
  let t : Tri (flagFaces H) := ⟨(insert c {a, b} : Finset (Fin n)).map Fin.valEmbedding,
    Finset.mem_filter.mpr ⟨by
      rw [mem_flag_map, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        SimpleGraph.isClique_insert]
      refine ⟨SimpleGraph.isClique_pair.mpr (fun _ ↦ ⟨p.injective.ne hab.ne, le_rfl⟩), ?_⟩
      rintro j (hj | hj) _ <;> subst j
      · exact ca
      · exact cb,
      by rw [Finset.card_map, Finset.card_insert_of_notMem (by simp [hca, hcb]),
             Finset.card_pair hab.ne]⟩⟩
  have het : e.val ⊆ t.val := Finset.map_subset_map.mpr (Finset.subset_insert ..)
  have hn : oneBirthMultiplicity (flagFaces G) (flagFaces H) ≠ 1 := fun h ↦ ((hs.2.mp h).2 t) het
  change oneBirthMultiplicity (flagFaces G) (flagFaces H) = 0
  omega

open scoped Classical in
/-- **Counting edges without a shorter two-edge detour bounds the number of Rips births.**
For a finite metric cloud with distinct distances on unordered pairs, the sum of its rational
first-homology birth multiplicities is at most the number of pairs $a,b$ for which no third
point is strictly closer to both endpoints than they are to each other.

Source: The count is derived here by summing the single-edge stage bounds. It is a
bound in terms of the actual pairs, not a sharp formula in the number of vertices.

Source: J. Aslam, S. Ardanza-Trevijano, J. Xiong, J. Arsuaga and R. Sazdanović,
*Entropy* 24 (2022), 896, Proposition 4, p. 9. -/
public theorem ripsOnePairCount_le_card_no_shorter_triangle
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2}) :
    ripsOnePairCount p ≤ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e ↦ e.1 < e.2 ∧
      ¬ ∃ c : Fin n, dist (p e.1) (p c) < dist (p e.1) (p e.2) ∧
        dist (p e.2) (p c) < dist (p e.1) (p e.2))).card := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e ↦ e.1 < e.2)
  let d (e : Fin n × Fin n) := dist (p e.1) (p e.2)
  have hd' : Set.InjOn d (pairs : Set _) := fun _ ha _ hb ↦
    hd (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  change (∑ r ∈ pairs.image d, _) ≤ _
  rw [Finset.sum_image hd', ← Finset.filter_filter, Finset.card_filter]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨hl, hz⟩ := oneBirthMultiplicity_rips_single_distance p hd (Finset.mem_filter.mp he).2
  split_ifs with h
  · exact (hz h).le
  · exact hl

end MathlibExt.Topology.TDA
