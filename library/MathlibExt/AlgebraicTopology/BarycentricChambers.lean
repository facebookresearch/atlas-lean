/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.BarycentricSimplexMesh
public import MathlibExt.Data.Finset.PrefixSet
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # The chambers in the barycentric subdivision of a simplex

The existing `child S p` uses the centroids of successive prefixes of the permutation
`p`. We keep exactly those simplices: a child coordinate is a scaled drop between
successive parent coordinates. A strict drop forces its prefix set in every ordering.
-/

public noncomputable section

open Affine Set Function
open MathlibExt.Analysis.Convex.BarycentricSimplexMesh (child)
namespace BarycentricChamber

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

private def drop (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :=
  u j - if h : j.val < n then u ⟨j.val + 1, by omega⟩ else 0

def weights (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ :=
  (j.val + 1 : ℝ) * drop (w ∘ p) j

@[simp] theorem weights_next (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) (i : Fin n) :
    weights p w i.castSucc = (i.val + 1 : ℝ) * (w (p i.castSucc) - w (p i.succ)) := by
  simp [weights, drop, i.isLt, Fin.succ]

@[simp] theorem weights_last (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) :
    weights p w (Fin.last n) = (n + 1 : ℝ) * w (p (Fin.last n)) := by simp [weights, drop]

private lemma tail_sum (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j ∈ Finset.Ici i, drop u j = u i := by
  induction i using Fin.reverseInduction with
  | last => rw [show Finset.Ici (Fin.last n) = {Fin.last n} from Finset.Ici_top]; simp [drop]
  | cast i h =>
    have e : Finset.Ioi i.castSucc = Finset.Ici i.succ := by
      ext j; simp [Fin.lt_def, Fin.le_def]
    rw [← Finset.insert_Ioi, Finset.sum_insert (by simp), e, h]; simp [drop, i.isLt, Fin.succ]

private lemma recover (v : Fin (n + 1) → E) (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) :
    ∑ j, weights p w j • (Finset.Iic j).centroid ℝ (v ∘ p) = ∑ i, w i • v i := by
  have line (j : Fin (n + 1)) : weights p w j • (Finset.Iic j).centroid ℝ (v ∘ p) =
      ∑ i ∈ Finset.Iic j, drop (w ∘ p) j • v (p i) := by
    rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      ((Finset.Iic j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Iic),
      Finset.smul_sum]
    apply Finset.sum_congr rfl; intro i _
    simp [weights, Finset.centroidWeights_apply, Fin.card_Iic, smul_smul, mul_right_comm,
      mul_inv_cancel₀ (show (j.val + 1 : ℝ) ≠ 0 by positivity)]
  simp_rw [line]
  calc _ = ∑ i, ∑ j ∈ Finset.Ici i, drop (w ∘ p) j • v (p i) := Finset.sum_comm' (by simp)
       _ = _ := by simp_rw [← Finset.sum_smul, tail_sum]; exact Equiv.sum_comp p (fun i ↦ w i • v i)

private lemma mass (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) :
    ∑ j, weights p w j = ∑ i, w i := by
  have hc (j : Fin (n + 1)) : (Finset.Iic j).centroid ℝ ((fun _ ↦ (1 : ℝ)) ∘ p) = 1 := by
    change (Finset.Iic j).centroid ℝ (fun _ ↦ (1 : ℝ)) = 1
    exact (Finset.Iic j).affineCombination_apply_const _ _
      ((Finset.Iic j).sum_centroidWeights_eq_one_of_nonempty ℝ Finset.nonempty_Iic)
  simpa only [hc, smul_eq_mul, mul_one] using recover (fun _ ↦ (1 : ℝ)) p w

/-- **Consecutive drops are barycentric coordinates in the child simplex.**
Order the parent vertices by $p$, and write $u_j=w_{p(j)}$ for parent coordinates
of total one. Give the centroid of the first $j+1$ vertices the coefficient
$(j+1)(u_j-u_{j+1})$, taking the coordinate after the last to be zero. These child
coefficients sum to one and give the same affine point, even for signed parent weights.
The mesh construction already proves the underlying signed weight and mass identities
privately for arbitrary weights; sorting is used only in its coverage argument.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 24, p. 133; the face-centroid coordinates are on p. 120. -/
theorem coordinates (S : Simplex ℝ E n) (p : Equiv.Perm (Fin (n + 1)))
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) :
    (∑ j, weights p w j = 1) ∧ Finset.univ.affineCombination ℝ (child S p).points (weights p w) =
      Finset.univ.affineCombination ℝ S.points w := by
  have h := (mass p w).trans hw
  refine ⟨h, ?_⟩; rw [Finset.affineCombination_eq_linear_combination _ _ _ h,
    Finset.affineCombination_eq_linear_combination _ _ _ hw]; exact recover S.points p w

private lemma weights_nonneg_iff (p : Equiv.Perm (Fin (n + 1))) (w : Fin (n + 1) → ℝ) :
    (∀ i, 0 ≤ weights p w i) ↔ Antitone (w ∘ p) ∧ 0 ≤ w (p (Fin.last n)) := by
  constructor
  · intro h; constructor
    · apply Fin.antitone_iff_succ_le.mpr; intro j
      change w (p j.succ) ≤ w (p j.castSucc)
      simpa only [weights_next, mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < j.val + 1),
        sub_nonneg] using h j.castSucc
    · simpa only [weights_last, mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < n + 1)]
        using h (Fin.last n)
  · rintro ⟨ho, hlast⟩ i; cases i using Fin.lastCases with
    | last => rw [weights_last]; exact mul_nonneg (by positivity) hlast
    | cast j => rw [weights_next]; exact mul_nonneg (by positivity) (sub_nonneg.mpr
        (ho (Fin.castSucc_le_succ j)))

/-- **A closed barycentric chamber consists exactly of points with ordered coordinates.**
For a point of a real simplex, the child indexed by $p$ contains the point exactly
when the barycentric coordinates in that vertex order are weakly decreasing. Equal
coordinates are allowed. The use of decreasing rather than increasing order matches
the existing construction by growing prefixes; reverse the permutation for increasing order.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 24, p. 133, for the standard simplex. The formulation for
every affine simplex in a real vector space is derived here. -/
theorem mem_child_iff (S : Simplex ℝ E n) (p : Equiv.Perm (Fin (n + 1)))
    {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1) (hn : ∀ i, 0 ≤ w i) :
    Finset.univ.affineCombination ℝ S.points w ∈ (child S p).closedInterior ↔ Antitone (w ∘ p) := by
  obtain ⟨h, e⟩ := coordinates S p hw
  rw [← e, Simplex.affineCombination_mem_closedInterior_iff h]
  exact ⟨fun h' ↦ ((weights_nonneg_iff p w).mp (fun i ↦ (h' i).1)).1,
    fun ho i ↦ by
      have h' := (weights_nonneg_iff p w).2 ⟨ho, hn _⟩
      exact ⟨h' _, h ▸ Finset.single_le_sum (fun j _ ↦ h' j) (Finset.mem_univ i)⟩⟩

/- The set of parent indices in the prefix ending at position j. -/
abbrev prefixSet (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  Finset.prefixSet (fun i => p i) (j.val + 1)

private lemma prefixSet_eq_map (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    prefixSet p j = (Finset.Iic j).map p.toEmbedding := by
  ext a
  simp only [prefixSet, Finset.mem_prefixSet_iff, Nat.lt_succ_iff, Finset.mem_map,
    Finset.mem_Iic, Equiv.coe_toEmbedding, Fin.le_def]

theorem mem_prefixSet (p : Equiv.Perm (Fin (n + 1))) (j a : Fin (n + 1)) :
    a ∈ prefixSet p j ↔ p.symm a ≤ j := by
  simp only [prefixSet_eq_map, Finset.mem_map, Finset.mem_Iic, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by simpa using hi, fun h ↦ ⟨_, h, p.apply_symm_apply _⟩⟩

private lemma vertex (S : Simplex ℝ E n) (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (child S p).points j = (prefixSet p j).centroid ℝ S.points := by
  rw [prefixSet_eq_map]
  exact ((Finset.Iic j).centroid_map ℝ p.toEmbedding S.points).symm

private lemma card_prefix (p : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (prefixSet p j).card = j.val + 1 := by simp [prefixSet_eq_map, Fin.card_Iic]

def cuts (p q : Equiv.Perm (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun j ↦ prefixSet p j = prefixSet q j

@[simp] theorem mem_cuts (p q : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    j ∈ cuts p q ↔ prefixSet p j = prefixSet q j := by simp [cuts]

private lemma last_cut (p q : Equiv.Perm (Fin (n + 1))) : Fin.last n ∈ cuts p q := by
  simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and]; ext a
  simp only [mem_prefixSet, Fin.le_last]

private lemma cut_size (p q : Equiv.Perm (Fin (n + 1))) :
    (cuts p q).card = (cuts p q).card - 1 + 1 := by
  have := Finset.card_pos.mpr (show (cuts p q).Nonempty from ⟨_, last_cut p q⟩); omega

private lemma shared_of_nonzero {p q : Equiv.Perm (Fin (n + 1))} {w : Fin (n + 1) → ℝ}
    (hp : Antitone (w ∘ p)) (hq : Antitone (w ∘ q)) (j : Fin (n + 1))
    (h : weights p w j ≠ 0) : j ∈ cuts p q := by
  cases j using Fin.lastCases with
  | last => exact last_cut ..
  | cast i =>
    have gap : w (p i.succ) < w (p i.castSucc) := by
      refine lt_of_le_of_ne (hp (Fin.castSucc_le_succ i)) ?_
      intro e; apply h; rw [weights_next, e, sub_self, mul_zero]
    simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and]; by_contra ne
    have fail (a b : Equiv.Perm (Fin (n + 1)))
        (hne : prefixSet a i.castSucc ≠ prefixSet b i.castSucc) :
        ∃ x, a.symm x ≤ i.castSucc ∧ i.castSucc < b.symm x := by
      have ns : ¬ prefixSet a i.castSucc ⊆ prefixSet b i.castSucc := fun hs ↦ hne
        (Finset.eq_of_subset_of_card_le hs (by rw [card_prefix, card_prefix]))
      obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp ns
      exact ⟨x, (mem_prefixSet ..).mp hx, lt_of_not_ge (fun le ↦ hx' ((mem_prefixSet ..).mpr le))⟩
    obtain ⟨a, hpa, hqa⟩ := fail p q ne
    obtain ⟨b, hqb, hpb⟩ := fail q p (Ne.symm ne)
    have ab := hq (hqb.trans hqa.le)
    have lb := hp (show i.succ ≤ p.symm b from hpb)
    have ua := hp hpa
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at ab lb ua
    linarith

private lemma in_parent_span (S : Simplex ℝ E n) (p : Equiv.Perm (Fin (n + 1))) {x : E}
    (hx : x ∈ (child S p).closedInterior) : x ∈ affineSpan ℝ (range S.points) := by
  apply (show affineSpan ℝ (range (child S p).points) ≤ affineSpan ℝ (range S.points) from ?_)
    ((child S p).closedInterior_subset_affineSpan hx)
  apply affineSpan_le.mpr; rintro _ ⟨j, rfl⟩; rw [vertex]
  apply centroid_mem_affineSpan_of_nonempty ℝ _
  exact ⟨p 0, (mem_prefixSet ..).mpr (by simp)⟩

def commonFace (S : Simplex ℝ E n) (p q : Equiv.Perm (Fin (n + 1))) :
    Simplex ℝ E ((cuts p q).card - 1) := (child S p).face (cut_size p q)

/-- **Two closed barycentric chambers meet in their common prefix face.**
For two permutations of the parent simplex, keep precisely those positions where
the sets of vertices seen so far agree, regardless of their order. The face of the
first child on those positions is exactly its intersection with the second child.
There is always at least one such position: the full prefix gives the parent centroid.

Source: Derived here from the chamber problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 24, p. 133, and the face-centroid description on p. 120. -/
theorem intersection_face (S : Simplex ℝ E n) (p q : Equiv.Perm (Fin (n + 1))) :
    (child S p).closedInterior ∩ (child S q).closedInterior =
      (commonFace S p q).closedInterior := by
  unfold commonFace
  let h := cut_size p q
  apply Subset.antisymm
  · rintro x ⟨hxp, hxq⟩
    obtain ⟨w, hw, rfl⟩ :=
      eq_affineCombination_of_mem_affineSpan_of_fintype (in_parent_span S p hxp)
    have nonneg (k : Equiv.Perm (Fin (n + 1)))
        (hk : Finset.univ.affineCombination ℝ S.points w ∈ (child S k).closedInterior) :
        ∀ i, 0 ≤ weights k w i := by
      obtain ⟨hm, e⟩ := coordinates S k hw
      rw [← e, Simplex.affineCombination_mem_closedInterior_iff hm] at hk; exact fun i ↦ (hk i).1
    have hp := nonneg p hxp; have hq := nonneg q hxq
    obtain ⟨hm, e⟩ := coordinates S p hw
    rw [← e, Simplex.affineCombination_mem_closedInterior_face_iff_nonneg _ _ hm]
    refine ⟨fun i _ ↦ hp i, fun j hj ↦ ?_⟩
    by_contra hn; exact hj (shared_of_nonzero ((weights_nonneg_iff ..).mp hp).1
      ((weights_nonneg_iff ..).mp hq).1 j hn)
  · apply subset_inter ((child S p).closedInterior_face_subset_closedInterior h)
    rw [← Simplex.convexHull_eq_closedInterior, Simplex.range_face_points]
    apply convexHull_min _ (by rw [← Simplex.convexHull_eq_closedInterior]; apply convex_convexHull)
    rintro _ ⟨j, hj, rfl⟩
    have e : prefixSet p j = prefixSet q j := (Finset.mem_filter.mp
      (show j ∈ Finset.univ.filter (fun j ↦ prefixSet p j = prefixSet q j) from hj)).2
    rw [vertex, e, ← vertex]; exact (child S q).point_mem_closedInterior j

theorem shared_vertices (S : Simplex ℝ E n) (p q : Equiv.Perm (Fin (n + 1))) :
    range (child S p).points ∩ range (child S q).points =
      (child S p).points '' (cuts p q : Set (Fin (n + 1))) := by
  ext x; constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, e⟩⟩
    have hi : (child S p).points i ∈ (child S p).closedInterior ∩ (child S q).closedInterior :=
      ⟨(child S p).point_mem_closedInterior i, e ▸ (child S q).point_mem_closedInterior j⟩
    rw [intersection_face, commonFace, Simplex.point_mem_closedInterior_face_iff] at hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; refine ⟨⟨i, rfl⟩, i, ?_⟩
    have e : prefixSet p i = prefixSet q i := (Finset.mem_filter.mp
      (show i ∈ Finset.univ.filter (fun j ↦ prefixSet p j = prefixSet q j) from hi)).2
    rw [vertex, vertex, e]

/-- **The intersection is the convex hull of the shared centroid vertices.**
For an affine simplex over the reals, intersecting two maximal closed cells in its
first barycentric subdivision introduces no new vertices. Take just the centroids
of the equal prefix sets, including the full set, and take their convex hull.

Source: Derived here for the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 24, p. 133; p. 120 describes the subdivision by face centroids. -/
theorem intersection_hull (S : Simplex ℝ E n) (p q : Equiv.Perm (Fin (n + 1))) :
    (child S p).closedInterior ∩ (child S q).closedInterior =
      convexHull ℝ (range (child S p).points ∩ range (child S q).points) := by
  rw [shared_vertices, intersection_face, commonFace, ← Simplex.convexHull_eq_closedInterior,
    Simplex.range_face_points]

private def orders (S : Simplex ℝ E n) {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hn : ∀ i, 0 ≤ w i) :
    {p : Equiv.Perm (Fin (n + 1)) //
      Finset.univ.affineCombination ℝ S.points w ∈ (child S p).closedInterior} ≃
      {g : Equiv.Perm (Fin (n + 1)) // rangeFactorization w ∘ g = rangeFactorization w} := by
  let r := Tuple.sortDesc w
  have hr : Antitone (w ∘ r) := Tuple.antitone_sortDesc w
  refine ⟨fun p ↦ ⟨r.symm.trans p.val, funext fun i ↦ Subtype.ext ?_⟩,
    fun g ↦ ⟨r.trans g.val, (mem_child_iff S _ hw hn).mpr ?_⟩, ?_, ?_⟩
  · have e := congrFun (Tuple.unique_antitone ((mem_child_iff S _ hw hn).mp p.property) hr)
      (r.symm i)
    change w (p.val (r.symm i)) = w i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using e
  · have e (i) : w (g.val i) = w i := congrArg Subtype.val (congrFun g.property i)
    intro i j hij; change w (g.val (r j)) ≤ w (g.val (r i)); rw [e, e]; exact hr hij
  · intro p; apply Subtype.ext; apply Equiv.ext; intro i
    exact congrArg p.val (r.symm_apply_apply i)
  · intro g; apply Subtype.ext; apply Equiv.ext; intro i
    exact congrArg g.val (r.apply_symm_apply i)

/-- **The number of incident chambers is the product of the tie-block factorials.**
For a point with normalized nonnegative parent weights, every weakly decreasing
ordering gives an incident closed child. A weight value occurring $k$ times permits
$k!$ independent orders within its block. Zero weights count as a tie block too:
this counts the closed children even at a point on the boundary of the parent.

Source: Derived here from the ordered-coordinate problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.1, Exercise 24, p. 133. -/
theorem incident_count (S : Simplex ℝ E n) {w : Fin (n + 1) → ℝ} (hw : ∑ i, w i = 1)
    (hn : ∀ i, 0 ≤ w i) :
    Nat.card {p : Equiv.Perm (Fin (n + 1)) //
      Finset.univ.affineCombination ℝ S.points w ∈ (child S p).closedInterior} =
      ∏ t : range w, (Nat.card {i // w i = t.val}).factorial := by
  classical
  let f := rangeFactorization w
  rw [Nat.card_congr (orders S hw hn), Nat.card_eq_fintype_card, DomMulAct.stabilizer_card f]
  apply Finset.prod_congr rfl; intro t _
  rw [← Nat.card_eq_fintype_card]; congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun i ↦ Subtype.ext_iff))

/-- **A chamber of the standard simplex is cut out by adjacent inequalities.**
In the standard coordinate simplex, a point lies in the child for $p$ if and only
if $w_{p(i+1)}\le w_{p(i)}$ for every adjacent pair. For dimension zero there are
no inequalities. The coordinates here are the point itself, not an independently
chosen representation in its affine span.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.1, Exercise 24, p. 133; the vertex order is reversed to use prefix centroids. -/
theorem standard (w : Convexity.StdSimplex ℝ (Fin (n + 1))) (p : Equiv.Perm (Fin (n + 1))) :
    let S : Simplex ℝ (Fin (n + 1) → ℝ) n := ⟨Pi.basisFun ℝ (Fin (n + 1)),
      (Pi.basisFun ℝ (Fin (n + 1))).linearIndependent.affineIndependent ℝ⟩
    (w.weights : Fin (n + 1) → ℝ) ∈ (child S p).closedInterior ↔
      ∀ i : Fin n, w.weights (p i.succ) ≤ w.weights (p i.castSucc) := by
  intro S
  have e : Finset.univ.affineCombination ℝ S.points w.weights = (w.weights : Fin (n + 1) → ℝ) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ w.total_of_fintype]
    exact (Pi.basisFun ℝ (Fin (n + 1))).sum_repr (w.weights : Fin (n + 1) → ℝ)
  conv_lhs => rw [← e]
  exact (mem_child_iff S p w.total_of_fintype w.weights_nonneg).trans Fin.antitone_iff_succ_le

end BarycentricChamber
