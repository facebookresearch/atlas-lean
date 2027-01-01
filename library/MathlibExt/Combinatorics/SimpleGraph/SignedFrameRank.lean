/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.SignedCycleBalance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Signed incidence rank and the frame matroid

A true sign marks a negative edge. We use a difference of endpoint coordinates for a
positive edge and a sum for a negative edge. All restrictions retain isolated vertices.

`frame_rank` gives the subset rank of the represented matroid. `frame_indep` classifies
its independent sets by the spanning components; `binary_indep` distinguishes the
characteristic-two case. `rankCode_spec` verifies a finite computation against matrix rank.
-/
namespace SimpleGraph.SignedFrame
open Finset Function Module Matrix
open scoped Matrix
variable {V : Type*} (G : SimpleGraph V) (σ : Sym2 V → Bool)

/-- **Balanced edge signs.** A consistent two-side assignment makes a link negative
exactly when it crosses between sides. Isolated vertices impose no condition.

Source: Thomas Zaslavsky, [*Signed Graphs and Geometry*, §2.1, pp. 4–5](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=4). -/
@[expose] public def Balanced := ∃ s : V → Bool, ∀ ⦃u v⦄, G.Adj u v → σ s(u, v) = (s u ^^ s v)

/-- **Balance by circuit parity.** A component admits a side assignment exactly when
every simple cycle has evenly many negative edges. This uses the graph's actual walks.

Source: Zaslavsky, [§2.1, pp. 4–5](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=4), balance; the equivalence uses the library balance theorem. -/
public theorem balanced_iff :
    Balanced G σ ↔ ∀ v (p : G.Walk v v), p.IsCycle → Even (p.edges.countP σ) :=
  exists_side_iff_forall_isCycle_even σ

private def restricted (c : G.ConnectedComponent) : Sym2 c → Bool := fun e => σ (e.map Subtype.val)
private abbrev good (c : G.ConnectedComponent) := Balanced c.toSimpleGraph (restricted G σ c)

variable (K : Type*) [Field K]
private def factor (b : Bool) : K := if b then -1 else 1
private lemma twice (b) (a : K) : factor K b * (factor K b * a) = a := by cases b <;> simp [factor]

/-- **Signed incidence column of a link.** Choose an ordering of the endpoints and
place a `1` at the first and minus the edge sign at the second. Changing the auxiliary
order only changes the possible column sign. Actual graph edges have distinct endpoints.

Source: Zaslavsky, [§§3.1–3.2, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12), edge vectors and the incidence matrix. -/
public noncomputable def column (e : Sym2 V) (v : V) : K := by
  classical exact (if v = e.out.1 then 1 else 0) - (if v = e.out.2 then factor K (σ e) else 0)

/-- **Signed incidence matrix.** The rows are vertices and the columns are the actual
edges. Column restriction along a spanning subgraph therefore leaves the vertex space
unchanged, including rows indexed by isolated vertices.

Source: Zaslavsky, [§3.2, Theorem 3.6, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). -/
public noncomputable def incidence : Matrix V G.edgeSet K := fun v e => column σ K e.val v

private def sections : Submodule K (V → K) where
  carrier := {f | ∀ ⦃u v⦄, G.Adj u v → f u = factor K (σ s(u, v)) * f v}
  zero_mem' := by simp
  add_mem' := by intro f g h j u v e; change f u + g u = _ * (f v + g v); rw [h e, j e, mul_add]
  smul_mem' := by intro a f h u v e; change a * f u = _ * (a * f v); rw [h e, mul_left_comm]

private lemma mul_col [Fintype V] (e : G.edgeSet) (x : V → K) :
    ((incidence G σ K).transpose *ᵥ x) e = x e.val.out.1 - factor K (σ e.val) * x e.val.out.2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidence, column, sub_mul,
    sum_sub_distrib]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma ker_eq [Fintype V] :
    LinearMap.ker (incidence G σ K).transpose.mulVecLin = sections G σ K := by
  classical
  ext f; change ((incidence G σ K).transpose *ᵥ f = 0) ↔ _; constructor
  · intro van u v e; let z := s(u, v); let a : G.edgeSet := ⟨z, e⟩
    have zero := congrFun van a; rw [mul_col] at zero
    have eq : f z.out.1 = factor K (σ z) * f z.out.2 := sub_eq_zero.mp zero
    rcases (Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out z) : _ ∨ _) with ⟨h, j⟩ | ⟨h, j⟩
    · simpa only [h, j] using eq
    · rw [h, j] at eq; change f u = factor K (σ z) * f v; rw [eq, twice]
  · intro h; funext e; rw [mul_col]; apply sub_eq_zero.mpr
    have edge : G.Adj e.val.out.1 e.val.out.2 := by
      change s(e.val.out.1, e.val.out.2) ∈ G.edgeSet; rw [Sym2.mk_fst_out_snd_out]; exact e.prop
    simpa only [Sym2.mk_fst_out_snd_out] using h edge

private lemma propagate {f : V → K} (h : f ∈ sections G σ K) {u v} (p : G.Walk u v) :
    f u = f v ∨ f u = -f v := by
  induction p with
  | nil => exact Or.inl rfl
  | @cons u w v e p ih =>
    have eq := h e; cases sign : σ s(u, w) <;> simp [sign, factor] at eq <;>
      rcases ih with tail | tail <;> simp [eq, tail]

open Classical in
private lemma section_dim [Finite V] (conn : G.Connected) :
    finrank K (sections G σ K) = (if (2 : K) = 0 ∨ Balanced G σ then 1 else 0) := by
  classical
  obtain ⟨r⟩ := conn.nonempty
  let ev : sections G σ K →ₗ[K] K := (LinearMap.proj r).comp (sections G σ K).subtype
  have inj : Injective ev := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr
    intro f hz; apply Subtype.ext; funext x
    obtain eq | eq := propagate G σ K f.prop (conn x r).some <;>
      change f.val r = 0 at hz <;> simp [eq, hz]
  have bound : finrank K (sections G σ K) ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  split_ifs with yes
  · have exists_pos : ∃ f : sections G σ K, f ≠ 0 := by
      rcases yes with ch | ⟨s, side⟩
      · have eq : (-1 : K) = 1 := by linear_combination -ch
        refine ⟨⟨fun _ => 1, ?_⟩, fun h =>
          one_ne_zero (congrArg (fun f : sections G σ K => f.val r) h)⟩
        intro x y e; cases h : σ s(x, y) <;> simp [factor, eq]
      · let f (x : V) := factor K (s x)
        have mem : f ∈ sections G σ K := by
          intro x y e; rw [side e]; cases sx : s x <;> cases sy : s y <;> simp [f, factor, sx, sy]
        refine ⟨⟨f, mem⟩, fun h => ?_⟩; have z := congrArg (fun p : sections G σ K => p.val r) h
        change factor K (s r) = 0 at z; cases sr : s r <;> simp [sr, factor] at z
    have : 0 < finrank K (sections G σ K) := Module.finrank_pos_iff_exists_ne_zero.mpr exists_pos
    omega
  · have allzero (f : sections G σ K) : f = 0 := by
      by_contra ne
      have nz : f.val r ≠ 0 := fun hz => ne (inj (show ev f = ev 0 from hz))
      have diff : f.val r ≠ -f.val r := by
        intro eq; have prod : (2 : K) * f.val r = 0 := by linear_combination eq
        exact yes (Or.inl ((mul_eq_zero.mp prod).resolve_right nz))
      let s (x : V) : Bool := decide (f.val x ≠ f.val r)
      apply yes; right; refine ⟨s, ?_⟩; intro x y edge
      have h := f.prop edge; have hx := propagate G σ K f.prop (conn x r).some
      have hy := propagate G σ K f.prop (conn y r).some
      cases b : σ s(x, y) <;>
        simp only [b, factor, Bool.false_eq_true, ite_false, ite_true,
          one_mul, neg_one_mul] at h <;>
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all [s, Ne.symm diff]
    have : Subsingleton (sections G σ K) := ⟨fun x y => (allzero x).trans (allzero y).symm⟩
    exact Module.finrank_eq_zero_of_subsingleton K _

private abbrev localSpace (c : G.ConnectedComponent) :=
  sections c.toSimpleGraph (restricted G σ c) K
private def glue (y : ∀ c, localSpace G σ K c) (v : V) : K :=
  (y (G.connectedComponentMk v)).val ⟨v, rfl⟩
private lemma glue_at (y : ∀ c, localSpace G σ K c) (c : G.ConnectedComponent) (v : c) :
    glue G σ K y v.val = (y c).val v := by
  obtain ⟨v, h⟩ := v; change G.connectedComponentMk v = c at h; subst c; rfl

private def decompose : sections G σ K ≃ₗ[K] (∀ c, localSpace G σ K c) where
  toFun f c := ⟨fun x => f.val x.val, fun {x y} e => f.prop (show G.Adj x.val y.val from e)⟩
  invFun y := ⟨glue G σ K y, by
    intro a b e; let c := G.connectedComponentMk a
    let x : c := ⟨a, rfl⟩
    let z : c := ⟨b, (ConnectedComponent.connectedComponentMk_eq_of_adj e).symm⟩
    exact (glue_at G σ K y c x).trans (((y c).prop (show c.toSimpleGraph.Adj x z from e)).trans
      (congrArg (factor K (σ s(a, b)) * ·) (glue_at G σ K y c z).symm))⟩
  left_inv _ := rfl
  right_inv y := by funext c; apply Subtype.ext; funext x; exact glue_at G σ K y c x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Number of balanced components.** A component of the spanning graph is balanced when the
signing pulled back to it is switching-compatible. For finitely many balanced components count
them; for infinitely many `Nat.card` returns zero. An isolated vertex contributes one, so the
count is meaningful on a finite edgeless graph as well.

Source: Zaslavsky, [§§2.1 and 3.1–3.2, pp. 4, 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12), the number `b(S)` in the rank formula. -/
public noncomputable def balancedCount := Nat.card {c : G.ConnectedComponent // good G σ c}

private lemma rank_decomp [Fintype V] [Fintype G.edgeSet] [Fintype G.ConnectedComponent]
    [DecidablePred (fun c => good G σ c)] [Decidable ((2 : K) = 0)] :
    (incidence G σ K).rank + (∑ c : G.ConnectedComponent,
      if (2 : K) = 0 ∨ good G σ c then 1 else 0) = Fintype.card V := by
  classical
  have h := (incidence G σ K).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, ker_eq, (decompose G σ K).finrank_eq,
    Module.finrank_pi_fintype,
    Module.finrank_fintype_fun_eq_card] at h
  convert h using 2
  apply sum_congr rfl; intro c _
  rw [section_dim c.toSimpleGraph (restricted G σ c) K c.connected_toSimpleGraph]; split_ifs <;> rfl

/-- **Signed incidence rank outside characteristic two.** Rank plus the number of
balanced components is the full vertex count. Each balanced component contributes one
independent vertex potential to the left kernel. An unbalanced component contributes none.

Source: Thomas Zaslavsky, [*Signed Graphs and Geometry*, §3.2, Theorem 3.6, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). -/
public theorem rank_add_balanced [Finite V] [Fintype G.edgeSet] (ch : (2 : K) ≠ 0) :
    (incidence G σ K).rank + balancedCount G σ = Nat.card V := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.ConnectedComponent
  have h := rank_decomp G σ K; simp only [ch, false_or] at h
  rw [← sum_filter] at h
  simpa [balancedCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- **Signed incidence rank in characteristic two.** When the two signs coincide in the
field, every component contributes one dimension to the left kernel of the incidence matrix,
regardless of its sign cycles. This recovers the ordinary graphic rank on the same graph.

Source: Zaslavsky, [§§3.1–3.2, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12), for the incidence vectors and characteristic restriction; the characteristic-two calculation is derived here. -/
public theorem rank_add_components [Finite V] [Fintype G.edgeSet] (ch : (2 : K) = 0) :
    (incidence G σ K).rank + Nat.card G.ConnectedComponent = Nat.card V := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.ConnectedComponent
  simpa [ch, Nat.card_eq_fintype_card] using rank_decomp G σ K

private lemma subset_edges {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) :
    (fromEdgeSet S).edgeSet = S := by
  rw [edgeSet_fromEdgeSet]; ext e
  exact ⟨And.left, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (sub h)⟩⟩

/-- **Rank of an arbitrary subset of signed incidence columns.** Over a field of characteristic
other than two, keep all vertices, restrict to the specified graph edges, and count balanced
components of that spanning restriction. The selected columns are the original vectors, not vectors
on a smaller vertex carrier.

Source: Zaslavsky, [§3.1, Theorem 3.5 and §3.2, Theorem 3.6, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). -/
public theorem subset_rank [Finite V] {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) (ch : (2 : K) ≠ 0) :
    finrank K (Submodule.span K (column σ K '' S))
      = Nat.card V - balancedCount (fromEdgeSet S) σ := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite (fromEdgeSet S).edgeSet
  have h := rank_add_balanced (fromEdgeSet S) σ K ch
  rw [Matrix.rank_eq_finrank_span_cols] at h
  have eq : Set.range (incidence (fromEdgeSet S) σ K).col = column σ K '' S := by
    change Set.range (fun e : (fromEdgeSet S).edgeSet => column σ K e.val) = _
    rw [subset_edges G sub]; ext x; constructor
    · rintro ⟨e, rfl⟩; exact ⟨e.val, e.prop, rfl⟩
    · rintro ⟨e, m, rfl⟩; exact ⟨⟨e, m⟩, rfl⟩
  rw [eq] at h; omega

private lemma span_indep_iff [Finite V] (S : Set (Sym2 V)) :
    LinearIndepOn K (column σ K) S ↔ S.ncard = finrank K (Submodule.span K (column σ K '' S)) := by
  classical
  let _ := Fintype.ofFinite S; rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  have image : Set.range (fun e : S => column σ K e.val) = column σ K '' S := by
    ext x; exact ⟨fun ⟨e, eq⟩ => ⟨e.val, e.prop, eq⟩, fun ⟨e, m, eq⟩ => ⟨⟨e, m⟩, eq⟩⟩
  rw [Set.finrank, image, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- **Matroid represented by signed incidence columns.** The ground set is exactly the
edges of the given graph. Outside characteristic two this is the signed-graph frame
matroid. In characteristic two it is the ordinary graphic representation, not an
alternative representation of all signed frame matroids.

Source: Zaslavsky, [§3.1, Theorem 3.1 and §3.3, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), for the field distinction and the frame matroid. -/
public noncomputable def represented [Finite V] : Matroid (Sym2 V) := by
  classical
  let col := column σ K
  apply IndepMatroid.matroid
  refine IndepMatroid.ofFinite G.edgeSet.toFinite (fun S => S ⊆ G.edgeSet ∧ LinearIndepOn K col S)
    ⟨Set.empty_subset _, linearIndepOn_empty ..⟩
    (fun i j hj sub => ⟨sub.trans hj.1, hj.2.mono sub⟩) ?_ (fun _ h => h.1)
  intro I J hI hJ lt
  have more : ∃ e ∈ J, col e ∉ Submodule.span K (col '' I) := by
    by_contra! all
    have incl : Submodule.span K (col '' J) ≤ Submodule.span K (col '' I) := by
      apply Submodule.span_le.mpr; rintro _ ⟨e, m, rfl⟩; exact all e m
    have le := Submodule.finrank_mono incl
    have j := (span_indep_iff σ K J).mp hJ.2; have i := (span_indep_iff σ K I).mp hI.2
    exact lt.not_ge (j.trans_le (le.trans_eq i.symm))
  obtain ⟨e, m, ne⟩ := more
  exact ⟨e, m, fun ei => ne (Submodule.subset_span ⟨e, ei, rfl⟩),
    Set.insert_subset (hJ.1 m) hI.1, hI.2.insert ne⟩

/-- **Independence in the column matroid.** An independent set contains only graph
edges, and its indexed family of signed edge vectors is linearly independent.

Source: Zaslavsky, [§3.3, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). -/
public theorem indep_iff [Finite V] (S : Set (Sym2 V)) :
    (represented G σ K).Indep S ↔ S ⊆ G.edgeSet ∧ LinearIndepOn K (column σ K) S := Iff.rfl

private lemma rank_span [Finite V] {S : Set (Sym2 V)} (hS : S ⊆ G.edgeSet) :
    (represented G σ K).eRk S = (finrank K (Submodule.span K (column σ K '' S)) : ℕ) := by
  classical
  obtain ⟨I, b⟩ := (represented G σ K).exists_isBasis S (show S ⊆ (represented G σ K).E from hS)
  obtain ⟨sub, ind⟩ := (indep_iff ..).mp b.indep
  have eq : Submodule.span K (column σ K '' I) = Submodule.span K (column σ K '' S) := by
    apply le_antisymm (Submodule.span_mono (Set.image_mono b.subset)); apply Submodule.span_le.mpr
    rintro _ ⟨e, m, rfl⟩; by_contra ne
    have ie := b.mem_of_insert_indep m
      ((indep_iff ..).mpr ⟨Set.insert_subset (hS m) sub, ind.insert ne⟩)
    exact ne (Submodule.subset_span ⟨e, ie, rfl⟩)
  rw [← b.encard_eq_eRk, ← eq, ← (span_indep_iff σ K I).mp ind, I.toFinite.cast_ncard_eq]

/-- **Rank function of the signed frame matroid.** Every restricted edge set has rank
`|V| − b(S)`, where isolated vertices of the spanning edge restriction count among the
balanced components. This is the rank of a Mathlib matroid, not just a numerical invariant.

Source: Zaslavsky, [§§3.1–3.3, Theorems 3.5–3.6, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12). -/
public theorem frame_rank [Finite V] {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) (ch : (2 : K) ≠ 0) :
    (represented G σ K).eRk S = ((Nat.card V - balancedCount (fromEdgeSet S) σ : ℕ) : ℕ∞) := by
  rw [rank_span G σ K sub, subset_rank G σ K sub ch]

private lemma indep_full [Fintype G.edgeSet] : LinearIndepOn K (column σ K) G.edgeSet ↔
    Nat.card G.edgeSet = (incidence G σ K).rank := by
  change LinearIndependent K (incidence G σ K).col ↔ _
  rw [linearIndependent_iff_card_eq_finrank_span, Nat.card_eq_fintype_card,
    Matrix.rank_eq_finrank_span_cols]; rfl

/-- **A unicyclic connected component as a spanning tree plus one edge.** Deleting a
single edge leaves a tree on the same vertices. This definition distinguishes an extra
edge from an isolated component or an edge in a different component.

Source: Zaslavsky, [§§2.4 and 3.1, pp. 7–8, 11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), for frame circuits and independent edge sets; the deletion formulation is derived here. -/
@[expose] public def Unicyclic := ∃ e ∈ G.edgeSet, (G.deleteEdges {e}).IsTree

private lemma unicyclic_iff [Finite V] (conn : G.Connected) :
    Unicyclic G ↔ Nat.card G.edgeSet = Nat.card V := by
  classical
  constructor
  · rintro ⟨e, m, t⟩; have size := t.ncard_edgeSet_add_one
    rw [edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem m] at size
    have pos := (Set.ncard_pos (s := G.edgeSet)).mpr (show G.edgeSet.Nonempty from ⟨e, m⟩)
    rw [Nat.card_coe_set_eq]; omega
  · intro size; obtain ⟨T, sub, t⟩ := conn.exists_isTree_le
    have incl := edgeSet_mono sub; have count := t.ncard_edgeSet_add_one
    have one : (G.edgeSet \ T.edgeSet).ncard = 1 := by
      rw [Set.ncard_sdiff incl, ← Nat.card_coe_set_eq, size]; omega
    obtain ⟨e, eq⟩ := Set.ncard_eq_one.mp one
    have inG : e ∈ G.edgeSet := ((Set.ext_iff.mp eq e).mpr rfl).1
    have cut : G.deleteEdges {e} = T := by
      apply edgeSet_injective; rw [edgeSet_deleteEdges]; ext f
      have iff := Set.ext_iff.mp eq f; simp only [Set.mem_sdiff, Set.mem_singleton_iff] at *; grind
    exact ⟨e, inG, cut ▸ t⟩

private lemma balanced_tree (acyc : G.IsAcyclic) : Balanced G σ :=
  (balanced_iff ..).mpr (fun _ p hc => (acyc p hc).elim)

open Classical in
private lemma comp_local [Finite V] (c : G.ConnectedComponent) :
    Nat.card c ≤ c.toSimpleGraph.edgeSet.ncard + (if (2 : K) = 0 ∨ good G σ c then 1 else 0) := by
  classical
  have hc := c.connected_toSimpleGraph; have lower := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_coe_set_eq] at lower; split_ifs with yes; · exact lower
  by_contra! lt
  have eq : Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c := by rw [Nat.card_coe_set_eq]; omega
  have t := isTree_iff_connected_and_card.mpr ⟨hc, eq⟩
  exact yes (Or.inr (balanced_tree c.toSimpleGraph _ t.isAcyclic))

open Classical in
private lemma indep_local [Finite V] : LinearIndepOn K (column σ K) G.edgeSet ↔
    ∀ c : G.ConnectedComponent, Nat.card c = c.toSimpleGraph.edgeSet.ncard +
      (if (2 : K) = 0 ∨ good G σ c then 1 else 0) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  let _ := Fintype.ofFinite G.ConnectedComponent
  let d (c : G.ConnectedComponent) : ℕ := if (2 : K) = 0 ∨ good G σ c then 1 else 0
  have rank := rank_decomp G σ K
  change (incidence G σ K).rank + ∑ c, d c = Fintype.card V at rank
  have vertices : ∑ c : G.ConnectedComponent, Nat.card c = Nat.card V := by
    simpa only [ConnectedComponent.ncard_supp] using G.sum_connectedComponent_ncard_supp
  have edges := G.sum_connectedComponent_ncard_edgeSet
  have sum := Finset.sum_eq_sum_iff_of_le (s := (univ : Finset G.ConnectedComponent))
    (f := fun c => Nat.card c) (g := fun c => c.toSimpleGraph.edgeSet.ncard + d c)
    (fun c _ => comp_local G σ K c)
  rw [vertices, Finset.sum_add_distrib, edges, Nat.card_eq_fintype_card (α := V)] at sum
  rw [indep_full, Nat.card_coe_set_eq]
  change G.edgeSet.ncard = _ ↔ ∀ c : G.ConnectedComponent,
    Nat.card c = c.toSimpleGraph.edgeSet.ncard + d c
  constructor
  · intro eq c; exact sum.mp (by omega) c (mem_univ _)
  · intro h; have := sum.mpr (fun c _ => h c); omega

/-- **Unbalanced unicyclic components.** The graph becomes a spanning tree after deleting
one edge, and has a simple cycle with oddly many negative edges. Thus the exceptional
cycle is negative; a balanced cycle is not an independent frame component.

Source: Zaslavsky, [§§2.4, 3.1 and Theorem 3.9, pp. 7–8, 11, 13](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=13), for the frame-circuit and negative-cycle distinction. -/
@[expose] public def NegativeUnicycle :=
  Unicyclic G ∧ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ Odd (p.edges.countP σ)

private lemma neg_iff :
    ¬Balanced G σ ↔ ∃ x, ∃ p : G.Walk x x, p.IsCycle ∧ Odd (p.edges.countP σ) := by
  rw [balanced_iff]; push Not; rfl

/-- **Component test for frame independence.** Outside characteristic two the incidence
columns are independent precisely when every component is a tree or a negative unicycle.
In particular, two cycles in the same component never qualify, even if both are negative.

Source: Zaslavsky, [§§2.4, 3.1–3.3 and Theorem 3.9, pp. 7–8, 11–13](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), for frame independence.
This component characterization is not stated there and is derived here. -/
public theorem independent_components [Finite V] (ch : (2 : K) ≠ 0) :
    LinearIndepOn K (column σ K) G.edgeSet ↔
    ∀ c : G.ConnectedComponent, c.toSimpleGraph.IsTree ∨
      NegativeUnicycle c.toSimpleGraph (fun e => σ (e.map Subtype.val)) := by
  classical
  rw [indep_local]; apply forall_congr'; intro c
  let H := c.toSimpleGraph; let t := restricted G σ c
  have conn : H.Connected := c.connected_toSimpleGraph
  have tr := isTree_iff_connected_and_card (G := H); rw [Nat.card_coe_set_eq] at tr
  have un := unicyclic_iff H conn; rw [Nat.card_coe_set_eq] at un
  change (Nat.card c = H.edgeSet.ncard + (if (2 : K) = 0 ∨ Balanced H t then 1 else 0)) ↔
    H.IsTree ∨ NegativeUnicycle H t
  rw [NegativeUnicycle, ← neg_iff]; by_cases bal : Balanced H t
  · simp [ch, bal, tr, conn, eq_comm]
  · have nt : ¬ H.IsTree := fun tree => bal (balanced_tree H t tree.isAcyclic)
    simp [ch, bal, nt, un, eq_comm]

/-- **Independent sets of the signed frame matroid.** Over a field of characteristic other than
two, on an arbitrary subset of the original edges, independence is equivalent to the
tree/negative-unicycle condition on its own spanning restriction. This is not the bicircular
criterion, which permits either sign on the unique cycle.

Source: Zaslavsky, [§§3.1–3.3, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), frame-matroid representation. -/
public theorem frame_indep [Finite V] {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) (ch : (2 : K) ≠ 0) :
    (represented G σ K).Indep S ↔ ∀ c : (fromEdgeSet S).ConnectedComponent,
      c.toSimpleGraph.IsTree ∨ NegativeUnicycle c.toSimpleGraph
        (fun e => σ (e.map Subtype.val)) := by
  rw [indep_iff, and_iff_right sub, ← independent_components (fromEdgeSet S) σ K ch,
    subset_edges G sub]

/-- **Characteristic two gives graphic independence.** For any signing, a subset of
graph edges is independent exactly when its spanning subgraph is a forest. In particular
an unbalanced cycle, independent by itself in the frame matroid over the rationals,
becomes dependent after reduction to characteristic two.

Source: Zaslavsky, [§3.1, Theorem 3.1(2), p. 11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), specialized to links in simple graphs. -/
public theorem binary_indep [Finite V] {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) (ch : (2 : K) = 0) :
    (represented G σ K).Indep S ↔ (fromEdgeSet S).IsAcyclic := by
  classical
  let H : SimpleGraph V := fromEdgeSet S
  rw [indep_iff, and_iff_right sub, ← subset_edges G sub, indep_local, fromEdgeSet_edgeSet]
  change _ ↔ H.IsAcyclic
  simp only [ch, true_or, ite_true]; constructor
  · intro h v p cycle; let c := H.connectedComponentMk v
    have tree : c.toSimpleGraph.IsTree := isTree_iff_connected_and_card.mpr
      ⟨c.connected_toSimpleGraph, by rw [Nat.card_coe_set_eq]; exact (h c).symm⟩
    have supp (x) (m : x ∈ p.support) : x ∈ c.supp :=
      ConnectedComponent.sound (p.reachable_of_mem_support m p.start_mem_support)
    exact tree.isAcyclic (p.induce c.supp supp) (Walk.isCycle_induce.mpr cycle)
  · intro ac c; exact (ac.isTree_connectedComponent c).ncard_edgeSet_add_one.symm

/-- **Switching a signing at a vertex cut.** Negate precisely the edges whose endpoints
receive different switch bits. This leaves every cycle sign unchanged, although a column
may now be a sum instead of a difference.

Source: Zaslavsky, [§2.2, pp. 5–6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=6), switching by vertex signs. -/
@[expose] public def switch (t : V → Bool) : Sym2 V → Bool := Sym2.lift
  ⟨fun x y => σ s(x, y) ^^ (t x ^^ t y), fun x y => by
    dsimp only; rw [Sym2.eq_swap (a := x) (b := y), Bool.xor_comm (t x) (t y)]⟩

/-- **Switching preserves balance.** A side assignment for one signing is converted
into one for the switched signing by toggling its bits at the switched vertices.

Source: Zaslavsky, [§2.2, pp. 5–6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=6), switching invariance. -/
public theorem switch_balanced (t : V → Bool) : Balanced G (switch σ t) ↔ Balanced G σ := by
  constructor <;> rintro ⟨s, h⟩ <;> refine ⟨fun v => s v ^^ t v, ?_⟩ <;> intro u v e
  · have eq := h e; change (σ s(u, v) ^^ (t u ^^ t v)) = (s u ^^ s v) at eq
    have cancel : ∀ a b c d z : Bool, (z ^^ (c ^^ d)) = (a ^^ b)
        → z = ((a ^^ c) ^^ (b ^^ d)) := by decide
    exact cancel _ _ _ _ _ eq
  · change (σ s(u, v) ^^ (t u ^^ t v)) = ((s u ^^ t u) ^^ (s v ^^ t v)); rw [h e]
    cases s u <;> cases s v <;> cases t u <;> cases t v <;> decide

private lemma switch_count (t : V → Bool) : balancedCount G (switch σ t) = balancedCount G σ := by
  apply Nat.card_congr; apply Equiv.subtypeEquivRight; intro c
  have eq : restricted G (switch σ t) c = switch (restricted G σ c) (fun x => t x.val) := by
    funext e; induction e using Sym2.ind with | _ a b => rfl
  change Balanced c.toSimpleGraph _ ↔ _; rw [eq]; exact switch_balanced ..

/-- **Switching preserves the represented matroid on the same edge labels.** The result
is an equality of matroids, not an isomorphism that permutes edges. Away from characteristic
two it follows by applying switching invariance to every balanced-component count; in
characteristic two both signings already give the graphic matroid.

Source: Zaslavsky, [§§2.2, 3.1–3.3, pp. 5–6, 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12); the equality here follows from the rank formula. -/
public theorem switch_matroid [Finite V] (t : V → Bool) :
    represented G (switch σ t) K = represented G σ K := by
  refine Matroid.ext_indep ?_ ?_; · rfl
  intro S sub; change S ⊆ G.edgeSet at sub
  by_cases ch : (2 : K) = 0
  · rw [binary_indep G _ K sub ch, binary_indep G _ K sub ch]
  · simp only [indep_iff, sub, and_iff_right, span_indep_iff,
      subset_rank G _ K sub ch, switch_count]

/-- **Field independence away from characteristic two.** The represented matroid is
the same on the original edges over any two fields of characteristic other than two,
including fields with different positive characteristics.

Source: Zaslavsky, [§3.1, Theorem 3.1 and §3.3, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11). -/
public theorem same_frame [Finite V] (L : Type*) [Field L] (hK : (2 : K) ≠ 0) (hL : (2 : L) ≠ 0) :
    represented G σ K = represented G σ L := by
  refine Matroid.ext_indep ?_ ?_; · rfl
  intro S sub; change S ⊆ G.edgeSet at sub; rw [frame_indep G σ K sub hK, frame_indep G σ L sub hL]

/-- **Every signing gives the same graphic matroid in characteristic two.** Equality
holds on each edge label: altering any or all signs cannot change independence.

Source: Zaslavsky, [§3.1, Theorem 3.1(2), p. 11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11). -/
public theorem same_binary [Finite V] (τ : Sym2 V → Bool) (ch : (2 : K) = 0) :
    represented G σ K = represented G τ K := by
  refine Matroid.ext_indep ?_ ?_; · rfl
  intro S sub; change S ⊆ G.edgeSet at sub
  rw [binary_indep G σ K sub ch, binary_indep G τ K sub ch]

section Compute
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj]

/-- **One representative per spanning component.** Pick each component's least vertex
in a supplied linear order. This counts singleton components without introducing a quotient
into the executable loop.

Source: Zaslavsky, [§2.1, p. 5](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=5), for spanning components; this finite scheme is derived here. -/
@[expose] public def roots : Finset V := univ.filter fun x => ∀ y, G.Reachable x y → x ≤ y

/-- **Check balance in the component containing one vertex.** Search side assignments
only for constraints on edges reachable from the root. Values chosen on the other components
place no constraints on this test.

Source: Zaslavsky, [§§2.1–2.2, pp. 4–6](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=5), balanced signed components and switching. -/
@[expose] public def balancedAt (r : V) : Bool := decide (∃ f : V → Bool, ∀ u v,
  G.Reachable r u → G.Adj u v → σ s(u, v) = (f u ^^ f v))

private lemma check_at (r : V) : balancedAt G σ r = true ↔ good G σ (G.connectedComponentMk r) := by
  classical
  let c := G.connectedComponentMk r
  have mem (u) : u ∈ c.supp ↔ G.Reachable r u := ConnectedComponent.eq.trans reachable_comm
  rw [balancedAt, decide_eq_true_eq]; constructor
  · rintro ⟨f, h⟩; refine ⟨fun x => f x.val, ?_⟩; intro x y e
    exact h x.val y.val ((mem x.val).mp x.prop) e
  · rintro ⟨f, h⟩
    let s (x : V) := if m : x ∈ c.supp then f ⟨x, m⟩ else false
    refine ⟨s, ?_⟩; intro x y reach e
    have xm := (mem x).mpr reach; have ym := (mem y).mpr (reach.trans e.reachable)
    have eq := h (show c.toSimpleGraph.Adj ⟨x, xm⟩ ⟨y, ym⟩ from e)
    change σ s(x, y) = (f ⟨x, xm⟩ ^^ f ⟨y, ym⟩) at eq
    simpa only [s, dite_eq_left xm, dite_eq_left ym] using eq

private lemma roots_bij :
    Function.Bijective (fun x : ↥(roots G) => G.connectedComponentMk x.val) := by
  constructor
  · intro x y eq; apply Subtype.ext; have r := ConnectedComponent.exact eq
    exact le_antisymm ((mem_filter.mp x.prop).2 y.val r) ((mem_filter.mp y.prop).2 x.val r.symm)
  · intro c; obtain ⟨a, m⟩ := c.nonempty_supp
    let U := univ.filter fun x => G.Reachable a x
    have non : U.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, .refl _⟩⟩
    let b := U.min' non; have bm := U.min'_mem non; have r := (mem_filter.mp bm).2
    refine ⟨⟨b, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · intro y by'; exact U.min'_le y (mem_filter.mpr ⟨mem_univ _, r.trans by'⟩)
    · exact (ConnectedComponent.sound r.symm).trans m

private lemma root_count : (roots G).card = Nat.card G.ConnectedComponent := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe]
    using Nat.card_congr (Equiv.ofBijective _ (roots_bij G))

/-- **Count the balanced components by their representatives.** Each balanced component
contributes once, independently of its size, and an unbalanced one is omitted.

Source: Zaslavsky, [§2.1, p. 5 and §3.2, p. 12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12); this verifies the finite count. -/
public theorem count_spec :
    ((roots G).filter fun x => balancedAt G σ x).card = balancedCount G σ := by
  classical
  let T := (roots G).filter fun x => balancedAt G σ x
  let f (x : T) : {c // good G σ c} :=
    ⟨G.connectedComponentMk x.val, (check_at ..).mp (mem_filter.mp x.prop).2⟩
  have bij : Bijective f := by
    constructor
    · intro x y eq; apply Subtype.ext
      let a : ↥(roots G) := ⟨x.val, (mem_filter.mp x.prop).1⟩
      let b : ↥(roots G) := ⟨y.val, (mem_filter.mp y.prop).1⟩
      have same : a = b :=
        (roots_bij G).1 (congrArg Subtype.val eq)
      exact congrArg (fun z : ↥(roots G) => z.val) same
    · intro c; obtain ⟨x, eq⟩ := (roots_bij G).2 c.val
      change G.connectedComponentMk x.val = c.val at eq
      have yes : good G σ (G.connectedComponentMk x.val) := eq.symm ▸ c.prop
      exact ⟨⟨x.val, mem_filter.mpr ⟨x.prop, (check_at ..).mpr yes⟩⟩, Subtype.ext eq⟩
  unfold balancedCount
  simpa only [T, Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_congr (Equiv.ofBijective f bij)

/-- **Executable rank of a finite signed graph.** Choose `false` to count only balanced
components, or `true` for the characteristic-two calculation counting every component.
Apply it to the spanning restriction to test an edge subset. This finite reference checker
enumerates sign assignments and makes no efficiency claim.

Source: Zaslavsky, [§3.1, Theorem 3.1 and §3.2, Theorem 3.6, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12); the finite checker is derived here. -/
@[expose] public def rankCode (binary : Bool) : ℕ := Fintype.card V -
  (if binary then (roots G).card else ((roots G).filter fun x => balancedAt G σ x).card)

/-- **Correctness of the rank checker.** The characteristic flag is selected from the
field, and the computed number equals the rank of the actual signed incidence matrix.

Source: Zaslavsky, [§§3.1–3.2, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12); the verified computation specializes the rank theorems. -/
public theorem rankCode_spec [DecidableEq K] :
    rankCode G σ (decide ((2 : K) = 0)) = (incidence G σ K).rank := by
  by_cases ch : (2 : K) = 0
  · have h := rank_add_components G σ K ch; rw [Nat.card_eq_fintype_card (α := V)] at h
    simp only [rankCode, decide_eq_true ch, ite_true, root_count]; omega
  · have h := rank_add_balanced G σ K ch; rw [Nat.card_eq_fintype_card (α := V)] at h
    simp only [rankCode, decide_eq_false ch, Bool.false_eq_true, ite_false, count_spec]; omega

end Compute

/-- **Matroid rank in characteristic two on every edge subset.** The rank equals the
number of vertices minus the total number of spanning components, without considering
edge signs. A cycle of either sign has a dependence in this characteristic.

Source: Zaslavsky, [§3.1, Theorem 3.1(2), p. 11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11); the rank formula is derived from the incident vertex equations. -/
public theorem binary_rank [Finite V] {S : Set (Sym2 V)} (sub : S ⊆ G.edgeSet) (ch : (2 : K) = 0) :
    (represented G σ K).eRk S
      = ((Nat.card V - Nat.card (fromEdgeSet S).ConnectedComponent : ℕ) : ℕ∞) := by
  classical
  let H := fromEdgeSet S
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite H.edgeSet
  have h := rank_add_components H σ K ch
  have edges : H.edgeSet = S := subset_edges G sub
  have image : Set.range (incidence H σ K).col = column σ K '' S := by
    change Set.range (fun e : H.edgeSet => column σ K e.val) = _
    rw [edges]; ext x; exact ⟨fun ⟨e, eq⟩ => ⟨e.val, e.prop, eq⟩, fun ⟨e, m, eq⟩ => ⟨⟨e, m⟩, eq⟩⟩
  rw [Matrix.rank_eq_finrank_span_cols, image] at h; rw [rank_span G σ K sub]; congr 1
  change _ = Nat.card V - Nat.card H.ConnectedComponent; omega

/-- **Field-free canonical frame matroid.** Take rational signed incidence columns. The
represented matroid over every other field of characteristic different from two is equal
to this matroid on the same edge labels.

Source: Zaslavsky, [§§3.1–3.3, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12), the frame matroid of a signed graph. -/
@[expose] public noncomputable def frameMatroid [Finite V] := represented G σ ℚ

/-- **Signed incidence representations over fields of characteristic other than two recover the
rational frame matroid.** There is no choice of field or basis in the resulting independence
relation on graph edges.

Source: Zaslavsky, [§3.1, Theorem 3.1(1), p. 11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11). -/
public theorem represents_frame [Finite V] (ch : (2 : K) ≠ 0) :
    represented G σ K = frameMatroid G σ :=
  same_frame G σ K ℚ ch (by decide)

/-- **Concrete incidence column with ordered ends.** For a link from `u` to `v`, take
the difference of the first coordinate vector and the signed second coordinate vector.
The endpoint order can be chosen directly when constructing a numerical matrix.

Source: Zaslavsky, [§3.1, p. 11, link-vector display](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11). -/
@[expose] public def linkColumn [DecidableEq V] (u v x : V) : K :=
  (if x = u then 1 else 0) - (if x = v then (if σ s(u, v) then -1 else 1) else 0)

/-- **Reordering endpoints does not change column dependence.** A concrete ordered
link column equals the chosen representative or its negative. The positive-edge column
changes sign upon reversal and the negative-edge column is unchanged.

Source: Zaslavsky, [§§2.6–3.1, pp. 10–11](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11), incidence vectors up to sign. -/
public theorem ordered_column [DecidableEq V] (a b : V) :
    linkColumn σ K a b = column σ K s(a, b) ∨ linkColumn σ K a b = -column σ K s(a, b) := by
  classical
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with ⟨h, k⟩ | ⟨h, k⟩
  · left; funext x; simp only [linkColumn, column, h, k, factor]
  · cases z : σ s(a, b)
    · right; funext x; simp [linkColumn, column, h, k, z, factor]
    · left; funext x; simp only [linkColumn, column, h, k, z, factor, ite_true]; split_ifs <;> ring

section Certificate
variable [Fintype V] [LinearOrder V] [DecidableRel G.Adj]

/-- **Finite test for independence of the incidence columns.** Count actual graph
edges and compare with the verified rank. Applying this test to a spanning edge restriction
tests its columns, with no choice of a matrix minor.

Source: Zaslavsky, [§§3.1–3.3, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=12), for the column representation; the checker is derived here. -/
@[expose] public def checkColumns (binary : Bool) :=
  decide (G.edgeFinset.card = rankCode G σ binary)

/-- **Independence checker correctness.** Acceptance asserts linear independence over
the actual field, not just an inequality between two graph statistics. The characteristic
flag is determined from the value of two in the field.

Source: Zaslavsky, [Theorems 3.1 and 3.6, pp. 11–12](https://people.math.binghamton.edu/zaslav/Tpapers/mananthavady-lecture-notes.20110729.pdf#page=11); verification follows here from rank and column independence. -/
public theorem checkColumns_spec [DecidableEq K] : checkColumns G σ (decide ((2 : K) = 0)) = true ↔
    (represented G σ K).Indep G.edgeSet := by
  rw [checkColumns, decide_eq_true_eq, rankCode_spec G σ K, indep_iff,
    and_iff_right (Set.Subset.rfl), indep_full, Nat.card_eq_fintype_card, edgeFinset_card]

end Certificate
end SimpleGraph.SignedFrame
