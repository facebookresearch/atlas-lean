/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricSteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# GEOMETRIC STEINER TREE at the least possible budget

Under the discretized metric every edge between distinct integer points has weight at least `1`,
and weight exactly `1` only between unit neighbours. Hence a spanning tree for `P ∪ Q` has weight
at least `|P| - 1 + (k - 1) / 3`, where `k` is the number of connected components of the
unit-distance graph on `P`. When `3 m + 1 = k`, a spanning tree of weight at most
`|P| - 1 + m` exists exactly when adding at most `m` integer points to `P` makes its
unit-distance graph connected.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal

open GeometricTravelingSalesman (point discreteDist)

/-- Integer points at Euclidean distance one. -/
def UnitAdj (p q : ℤ × ℤ) : Prop := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1

/-- `UnitAdj` is symmetric. -/
theorem unitAdj_comm {p q : ℤ × ℤ} : UnitAdj p q ↔ UnitAdj q p := by
  unfold UnitAdj
  rw [show (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 by ring]

/-- The unit-distance graph on a finite set of integer points. -/
def unitGraph (S : Finset (ℤ × ℤ)) : SimpleGraph {x // x ∈ S} where
  Adj x y := UnitAdj x.1 y.1
  symm := ⟨fun _ _ h ↦ unitAdj_comm.1 h⟩
  loopless := ⟨fun _ h ↦ by simp [UnitAdj] at h⟩

private theorem sqrt_cast_eq_one_iff {n : ℤ} (h0 : 0 ≤ n) :
    ⌈Real.sqrt (n : ℝ)⌉₊ = 1 ↔ n = 1 := by
  rcases (show n = 0 ∨ n = 1 ∨ 2 ≤ n by omega) with rfl | rfl | h2
  · simp
  · simp
  · have h1 : (1 : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have : 1 < ⌈Real.sqrt (n : ℝ)⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h1)
    constructor
    · intro h; omega
    · intro h; omega

private theorem two_le_ceil_sqrt {n : ℤ} (h2 : 2 ≤ n) : 2 ≤ ⌈Real.sqrt (n : ℝ)⌉₊ := by
  have h1 : (1 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    linarith
  exact Nat.lt_ceil.mpr (by exact_mod_cast h1)

/-- The discretized distance is `1` exactly between unit neighbours. -/
private theorem discreteDist_eq_one_iff (p q : ℤ × ℤ) : discreteDist p q = 1 ↔ UnitAdj p q := by
  unfold discreteDist UnitAdj
  exact sqrt_cast_eq_one_iff (by positivity)

/-- Distinct points that are not unit neighbours are at discretized distance at least `2`. -/
private theorem two_le_discreteDist {p q : ℤ × ℤ} (hpq : p ≠ q) (hu : ¬ UnitAdj p q) :
    2 ≤ discreteDist p q := by
  unfold discreteDist
  unfold UnitAdj at hu
  apply two_le_ceil_sqrt
  have h0 : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≠ 0 := by
    intro h
    apply hpq
    have ha : p.1 - q.1 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    have hb : p.2 - q.2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
    exact Prod.ext (by omega) (by omega)
  have : 0 ≤ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by positivity
  omega

/-- A unit neighbour of `p` is one of the four grid neighbours of `p`. -/
theorem mem_gridNbrs_of_unitAdj {p q : ℤ × ℤ} (h : UnitAdj p q) :
    q ∈ ({p + (1, 0), p - (1, 0), p + (0, 1), p - (0, 1)} : Finset (ℤ × ℤ)) := by
  unfold UnitAdj at h
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h
  have ha : (p1 - q1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p2 - q2)]
  have hb : (p2 - q2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p1 - q1)]
  have ha' : -1 ≤ p1 - q1 ∧ p1 - q1 ≤ 1 := by constructor <;> nlinarith
  have hb' : -1 ≤ p2 - q2 ∧ p2 - q2 ≤ 1 := by constructor <;> nlinarith
  obtain ⟨ha1, ha2⟩ := ha'
  obtain ⟨hb1, hb2⟩ := hb'
  have key : (q1 = p1 + 1 ∧ q2 = p2) ∨ (q1 = p1 - 1 ∧ q2 = p2) ∨ (q1 = p1 ∧ q2 = p2 + 1) ∨
      (q1 = p1 ∧ q2 = p2 - 1) := by
    rcases (show p1 - q1 = -1 ∨ p1 - q1 = 0 ∨ p1 - q1 = 1 by omega) with h1 | h1 | h1 <;>
    rcases (show p2 - q2 = -1 ∨ p2 - q2 = 0 ∨ p2 - q2 = 1 by omega) with h2 | h2 | h2 <;>
    rw [h1, h2] at h <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk, Prod.mk_sub_mk,
    Prod.mk.injEq]
  omega


/-! ### Counting the edges of a spanning tree -/

section Counting

variable {P Q : Finset (ℤ × ℤ)}

/-- The inclusion of the points of `P` into the points of `P ∪ Q`. -/
private def inclLeft (P Q : Finset (ℤ × ℤ)) : {x // x ∈ P} → {x // x ∈ P ∪ Q} :=
  fun x ↦ ⟨x.1, Finset.mem_union_left Q x.2⟩

private theorem inclLeft_injective : Function.Injective (inclLeft P Q) := fun a b h ↦
  Subtype.ext (by have := congrArg Subtype.val h; exact this)

private theorem edgeLength_mk {S : Finset (ℤ × ℤ)} (a b : {x // x ∈ S}) :
    edgeLength (s(a, b).map Subtype.val) = discreteDist a.1 b.1 := by
  simp [edgeLength]

/-- Edges of weight other than `1` have weight at least `2`. -/
private theorem two_le_edgeLength {S : Finset (ℤ × ℤ)} {T : SimpleGraph {x // x ∈ S}}
    {e : Sym2 {x // x ∈ S}} (he : e ∈ T.edgeSet) (h1 : edgeLength (e.map Subtype.val) ≠ 1) :
    2 ≤ edgeLength (e.map Subtype.val) := by
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeLength_mk] at h1 ⊢
    have hab : a ≠ b := T.ne_of_adj he
    exact two_le_discreteDist (fun h ↦ hab (Subtype.ext h))
      (fun h ↦ h1 ((discreteDist_eq_one_iff _ _).2 h))

/-- The weight of a spanning tree is at least the number of its edges plus the number of its
edges of weight other than `1`. -/
private theorem card_add_card_le_weight {S : Finset (ℤ × ℤ)} (T : SimpleGraph {x // x ∈ S})
    [Fintype T.edgeSet] :
    (T.edgeFinset.filter fun e ↦ edgeLength (e.map Subtype.val) = 1).card +
        2 * (T.edgeFinset.filter fun e ↦ ¬ edgeLength (e.map Subtype.val) = 1).card ≤
      ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not T.edgeFinset
    (fun e ↦ edgeLength (e.map Subtype.val) = 1)]
  gcongr
  · rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_congr rfl fun e he ↦ (Finset.mem_filter.1 he).2.symm).le
  · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e he ↦ by
      obtain ⟨he, h1⟩ := Finset.mem_filter.1 he
      exact two_le_edgeLength (SimpleGraph.mem_edgeFinset.1 he) h1

open Classical in
/-- Unit edges between two points of `P` are at most `|P| - k`, where `k` is the number of
components of the unit-distance graph on `P`. -/
private theorem card_unitEdges_inside_add_le (T : SimpleGraph {x // x ∈ P ∪ Q}) [Fintype T.edgeSet]
    (hT : T.IsAcyclic) :
    (T.edgeFinset.filter fun e ↦ edgeLength (e.map Subtype.val) = 1 ∧ ∀ x ∈ e, x.1 ∈ P).card +
        Nat.card (unitGraph P).ConnectedComponent ≤ P.card := by
  set H : SimpleGraph {x // x ∈ P} := T.comap (inclLeft P Q) ⊓ unitGraph P with hHdef
  have hH : H.IsAcyclic :=
    (hT.comap ⟨inclLeft P Q, fun h ↦ h⟩ inclLeft_injective).anti inf_le_left
  have hcount := hH.ncard_edgeSet_add_card_connectedComponent
  have hcc : Nat.card (unitGraph P).ConnectedComponent ≤ Nat.card H.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.card_le_card_of_le inf_le_right
  have hsub : ((T.edgeFinset.filter fun e ↦
      edgeLength (e.map Subtype.val) = 1 ∧ ∀ x ∈ e, x.1 ∈ P) : Set (Sym2 {x // x ∈ P ∪ Q})) ⊆
      Sym2.map (inclLeft P Q) '' H.edgeSet := by
    intro e he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heT, h1, hP⟩ := he
    induction e using Sym2.ind with
    | h a b =>
      have ha : a.1 ∈ P := hP a (Sym2.mem_mk_left a b)
      have hb : b.1 ∈ P := hP b (Sym2.mem_mk_right a b)
      rw [edgeLength_mk, discreteDist_eq_one_iff] at h1
      refine ⟨s(⟨a.1, ha⟩, ⟨b.1, hb⟩), ?_, ?_⟩
      · exact ⟨heT, h1⟩
      · rfl
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have himg := Set.ncard_image_le (f := Sym2.map (inclLeft P Q)) (s := H.edgeSet)
    (Set.toFinite _)
  rw [Set.ncard_coe_finset] at hle
  have hcardP : Nat.card {x // x ∈ P} = P.card := by simp
  omega

open Classical in
/-- Unit edges with an endpoint outside `P` are at most `4 |Q \ P|`. -/
private theorem card_unitEdges_outside_le (T : SimpleGraph {x // x ∈ P ∪ Q}) [Fintype T.edgeSet] :
    (T.edgeFinset.filter fun e ↦
        edgeLength (e.map Subtype.val) = 1 ∧ ¬ ∀ x ∈ e, x.1 ∈ P).card ≤ 4 * (Q \ P).card := by
  set X : Finset {x // x ∈ P ∪ Q} := Finset.univ.filter fun x ↦ x.1 ∉ P with hX
  set N : {x // x ∈ P ∪ Q} → Finset {x // x ∈ P ∪ Q} :=
    fun x ↦ Finset.univ.filter fun y ↦ T.Adj x y ∧ UnitAdj x.1 y.1 with hN
  have hNcard : ∀ x, (N x).card ≤ 4 := by
    intro x
    have hmap : (N x).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        ({x.1 + (1, 0), x.1 - (1, 0), x.1 + (0, 1), x.1 - (0, 1)} : Finset (ℤ × ℤ)) := by
      intro z hz
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact mem_gridNbrs_of_unitAdj (Finset.mem_filter.1 hy).2.2
    have := Finset.card_le_card hmap
    rw [Finset.card_map] at this
    exact this.trans Finset.card_le_four
  have hXcard : X.card = (Q \ P).card := by
    apply Finset.card_bij (fun x _ ↦ x.1)
    · intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      have hxPQ := x.2
      rw [Finset.mem_union] at hxPQ
      exact Finset.mem_sdiff.2 ⟨hxPQ.resolve_left hx', hx'⟩
    · intro a _ b _ h
      exact Subtype.ext h
    · intro y hy
      obtain ⟨hyQ, hyP⟩ := Finset.mem_sdiff.1 hy
      exact ⟨⟨y, Finset.mem_union_right P hyQ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyP⟩,
        rfl⟩
  have hsub : (T.edgeFinset.filter fun e ↦
      edgeLength (e.map Subtype.val) = 1 ∧ ¬ ∀ x ∈ e, x.1 ∈ P) ⊆
      X.biUnion fun x ↦ (N x).image fun y ↦ s(x, y) := by
    intro e he
    obtain ⟨heT, h1, hP⟩ := Finset.mem_filter.1 he
    rw [SimpleGraph.mem_edgeFinset] at heT
    induction e using Sym2.ind with
    | h a b =>
      rw [edgeLength_mk, discreteDist_eq_one_iff] at h1
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, not_and_or] at hP
      rw [Finset.mem_biUnion]
      rcases hP with ha | hb
      · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_image.2
          ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, heT, h1⟩, rfl⟩⟩
      · exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, Finset.mem_image.2
          ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, heT.symm, unitAdj_comm.1 h1⟩,
            Sym2.eq_swap⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, ((N x).image fun y ↦ s(x, y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ X, 4 := Finset.sum_le_sum fun x _ ↦ Finset.card_image_le.trans (hNcard x)
    _ = 4 * (Q \ P).card := by rw [Finset.sum_const, hXcard, smul_eq_mul, mul_comm]

open Classical in
/-- The bounds of this section on the edges of a spanning tree `T` of `P ∪ Q`, in one place:
`T` has `|P| + |Q \ P| - 1` edges, of which `u` have weight `1` and `l` do not; at most
`|P| - k + 4 |Q \ P|` have weight `1`; and the weight of `T` is at least `u + 2 l`. -/
private theorem edge_counts (T : SimpleGraph {x // x ∈ P ∪ Q}) [Fintype T.edgeSet] (hT : T.IsTree) :
    ∃ u l : ℕ, u + l + 1 = P.card + (Q \ P).card ∧
      u + Nat.card (unitGraph P).ConnectedComponent ≤ P.card + 4 * (Q \ P).card ∧
      u + 2 * l ≤ ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) ∧
      (l = 0 → ∀ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) = 1) := by
  have hE := hT.card_edgeFinset
  rw [Fintype.card_coe] at hE
  have hU := card_unitEdges_inside_add_le T hT.isAcyclic
  have hO := card_unitEdges_outside_le T
  have hW := card_add_card_le_weight T
  have hsplit1 := Finset.card_filter_add_card_filter_not (s := T.edgeFinset)
    (fun e ↦ edgeLength (e.map Subtype.val) = 1)
  have hsplit2 := Finset.card_filter_add_card_filter_not
    (s := T.edgeFinset.filter fun e ↦ edgeLength (e.map Subtype.val) = 1)
    (fun e ↦ ∀ x ∈ e, x.1 ∈ P)
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hunion : (P ∪ Q).card = P.card + (Q \ P).card := by
    rw [Finset.union_comm, ← Finset.card_sdiff_add_card, add_comm]
  refine ⟨_, _, ?_, ?_, hW, ?_⟩
  · omega
  · omega
  · intro hl e he
    by_contra hne
    have : e ∈ T.edgeFinset.filter fun e ↦ ¬ edgeLength (e.map Subtype.val) = 1 :=
      Finset.mem_filter.2 ⟨he, hne⟩
    rw [Finset.card_eq_zero] at hl
    simp [hl] at this

open Classical in
/-- **Lower bound.** Every spanning tree of `P ∪ Q` has weight at least `|P| - 1 + (k - 1) / 3`,
where `k` is the number of components of the unit-distance graph on `P`. -/
private theorem three_mul_card_add_le_weight (T : SimpleGraph {x // x ∈ P ∪ Q}) [Fintype T.edgeSet]
    (hT : T.IsTree) :
    3 * P.card + Nat.card (unitGraph P).ConnectedComponent ≤
      3 * ∑ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) + 4 := by
  obtain ⟨u, l, h1, h2, h3, -⟩ := edge_counts T hT
  omega

end Counting

/-! ### The least possible budget -/

private theorem unitGraph_connected_of_eq {S S' : Finset (ℤ × ℤ)} (h : S = S')
    (hS : (unitGraph S).Connected) : (unitGraph S').Connected := by
  subst h; exact hS

/-- With `3 m + 1` components and bound `|P| - 1 + m`, `i` is feasible iff `≤ m` points join `P`. -/
theorem feasible_iff_exists_connect {i : GeometricSteinerTreeInstance} {m : ℕ}
    (hk : Nat.card (unitGraph (points i)).ConnectedComponent = 3 * m + 1)
    (hB : i.2 + 1 = (points i).card + m) :
    GeometricSteinerTreeFeasible i ↔
      ∃ S : Finset (ℤ × ℤ), S.card ≤ m ∧ (unitGraph (points i ∪ S)).Connected := by
  classical
  constructor
  · rintro ⟨Q, T, hT, hW⟩
    obtain ⟨u, l, h1, h2, h3, h4⟩ := edge_counts T hT
    have hl : l = 0 := by omega
    have hall := h4 hl
    refine ⟨Q \ points i, by omega, ?_⟩
    refine unitGraph_connected_of_eq (Finset.union_sdiff_self_eq_union).symm ?_
    refine hT.connected.mono ?_
    intro a b hab
    have he : s(a, b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.2 hab
    have := hall _ he
    rw [edgeLength_mk, discreteDist_eq_one_iff] at this
    exact this
  · rintro ⟨S, hS, hconn⟩
    obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
    refine ⟨S, T, hT, ?_⟩
    have hone : ∀ e ∈ T.edgeFinset, edgeLength (e.map Subtype.val) = 1 := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b =>
        rw [edgeLength_mk, discreteDist_eq_one_iff]
        exact hle he
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    have hE := hT.card_edgeFinset
    rw [Fintype.card_coe] at hE
    have := Finset.card_union_le (points i) S
    omega


/-- **Reductions through the least possible budget.** A polynomial-time map to instances whose
points have `3 m + 1` unit-distance components and whose bound is `|P| - 1 + m`, such that a
bit string is a yes-instance of `L` exactly when at most `m` added integer points make the
unit-distance graph connected, is a polynomial-time many-one reduction from `L` to
GEOMETRIC STEINER TREE. -/
private theorem polyManyOneRed_of_perfect {L : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (inst : List Bool → GeometricSteinerTreeInstance) (m : List Bool → ℕ)
    (hpoly : MetaMathlibExt.ComplexityTheory.IsPolyTime
      fun x ↦ MetaMathlibExt.BitstringEncoding.bitEncode (inst x))
    (hk : ∀ x, Nat.card (unitGraph (points (inst x))).ConnectedComponent = 3 * m x + 1)
    (hB : ∀ x, (inst x).2 + 1 = (points (inst x)).card + m x)
    (hpos : ∀ x, 0 < (inst x).2)
    (hiff : ∀ x, L x = true ↔
      ∃ S : Finset (ℤ × ℤ), S.card ≤ m x ∧ (unitGraph (points (inst x) ∪ S)).Connected) :
    Cslib.Complexity.PolyManyOneRed L geometricSteinerTreeDec := by
  refine ⟨_, hpoly, fun x ↦ ?_⟩
  rw [Bool.eq_iff_iff]
  simp only [geometricSteinerTreeDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [hiff x, ← feasible_iff_exists_connect (hk x) (hB x)]
  exact ⟨fun h ↦ ⟨hpos x, h⟩, fun h ↦ h.2⟩

end MetaMathlibExt.Complexity.NPComplete.GeometricSteinerTree.Internal
