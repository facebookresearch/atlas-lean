/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Order
import Mathlib.Tactic.Push

/-!
# Joining induced matchings across a tree edge

A binary expression on vertex labels assembles rooted pieces. Joining two disjoint pieces adds
one original edge between their roots. The three boundary conditions record whether the parent
needs the root unrestricted, unused, or at distance at least two from every matched endpoint.
-/

public section

namespace Cslib.Algorithms.Lean.TreeInducedMatching

open Finset

variable {V : Type*} [DecidableEq V]

/-- **The exposed vertex of a rooted assembly.** A single label exposes itself; after
joining two pieces the left root remains exposed.

Source: proved here for the tree case of Kloks, Ung and Wang,
[§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5). -/
@[expose] def root : FreeMagma V → V
  | .of v => v
  | .mul A _ => root A

/-- **Vertices in a piece.** These are the leaves of its binary assembly expression.

Source: the tree case of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
this representation is defined here. -/
@[expose] def verts : FreeMagma V → Finset V
  | .of v => {v}
  | .mul A B => verts A ∪ verts B

/-- **Edges in a piece.** A join adds the unordered edge between the two exposed roots.

Source: the tree case of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
the single-edge assembly is defined here. -/
@[expose] def edges : FreeMagma V → Finset (Sym2 V)
  | .of _ => ∅
  | .mul A B => insert s(root A, root B) (edges A ∪ edges B)

/-- **Disjoint rooted pieces.** At each join both children are valid and their vertex
sets are disjoint, so the bridge has one endpoint in each child.

Source: proved here for the tree case of Kloks et al.,
[§3](https://arxiv.org/pdf/1110.3583v2#page=5). -/
@[expose] def Proper : FreeMagma V → Prop
  | .of _ => True
  | .mul A B => Proper A ∧ Proper B ∧ Disjoint (verts A) (verts B)

/-- **Membership of the exposed root.** It belongs to the vertex set at every join.

Source: proved here for the tree case of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem root_mem (A : FreeMagma V) : root A ∈ verts A := by
  induction A using FreeMagma.rec with
  | of v => exact mem_singleton_self v
  | mul l r hl _ => exact mem_union_left _ hl

/-- **Membership of an edge endpoint.** Every endpoint of an internal edge lies in the
vertex set of the piece containing that edge.

Source: proved here for the tree case of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem endpoint (A : FreeMagma V) {e : Sym2 V} (m : e ∈ edges A) {x} (hx : x ∈ e) :
    x ∈ verts A := by
  induction A using FreeMagma.rec with
  | of => simp [edges] at m
  | mul A B ia ib =>
    rcases mem_insert.mp m with rfl | m
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact mem_union_left _ (root_mem A)
      · exact mem_union_right _ (root_mem B)
    · rcases mem_union.mp m with a | b
      · exact mem_union_left _ (ia a)
      · exact mem_union_right _ (ib b)

/-- **An induced matching on original edges.** Any two selected edges whose endpoints
coincide or are joined by an original edge must be the same selected edge. This forbids
both ordinary endpoint collisions and the extra edges joining two disjoint matched pairs.

Source: Kloks et al., [§3, p. 4](https://arxiv.org/pdf/1110.3583v2#page=5), for the
independent-set interpretation in the square of the line graph. -/
@[expose] def Induced (E M : Finset (Sym2 V)) : Prop := M ⊆ E ∧ ∀ e ∈ M, ∀ f ∈ M,
  ∀ x ∈ e, ∀ y ∈ f, x = y ∨ s(x, y) ∈ E → e = f

/-- **The root is unused.** No selected edge has the root as an endpoint.

Source: the induced-matching objective in Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
this boundary condition is defined here. -/
@[expose] def Avoid (r : V) (M : Finset (Sym2 V)) := ∀ e ∈ M, r ∉ e

/-- **The root and its neighbors are unused.** No selected endpoint is at the root or
joined to it by an original edge. An external edge can therefore use this root without
conflicting with any internal selected edge.

Source: the objective in Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
this boundary condition is defined here. -/
@[expose] def Far (E : Finset (Sym2 V)) (r : V) (M : Finset (Sym2 V)) :=
  ∀ e ∈ M, ∀ x ∈ e, r ≠ x ∧ s(r, x) ∉ E

omit [DecidableEq V] in
private lemma far_avoid {E M : Finset (Sym2 V)} {r : V} (h : Far E r M) : Avoid r M :=
  fun e m hr => (h e m r hr).1 rfl

section Join
variable {A B : FreeMagma V} (d : Disjoint (verts A) (verts B))

include d

private lemma edge_disjoint : Disjoint (edges A) (edges B) := by
  apply disjoint_left.mpr; intro e m n; induction e using Sym2.ind with | _ x y =>
    exact disjoint_left.mp d (endpoint A m (show x ∈ s(x, y) by simp)) (endpoint B n (by simp))

private lemma bridge_new : s(root A, root B) ∉ edges A ∪ edges B := by
  intro h; rcases mem_union.mp h with a | b
  · exact disjoint_left.mp d (endpoint A a (show root B ∈ s(root A, root B) by simp)) (root_mem B)
  · exact disjoint_left.mp d (root_mem A) (endpoint B b (show root A ∈ s(root A, root B) by simp))

private lemma contactL {x y : V} (hx : x ∈ verts A) (hy : y ∈ verts A) :
    s(x, y) ∈ edges (A * B) ↔ s(x, y) ∈ edges A := by
  change s(x, y) ∈ insert s(root A, root B) (edges A ∪ edges B) ↔ _
  simp only [mem_insert,mem_union,Sym2.eq_iff]
  have nx : x ≠ root B := fun h => disjoint_left.mp d hx (h ▸ root_mem B)
  have ny : y ≠ root B := fun h => disjoint_left.mp d hy (h ▸ root_mem B)
  have out : s(x, y) ∉ edges B := fun m => disjoint_left.mp d hx (endpoint B m (by simp))
  tauto

private lemma contactR {x y : V} (hx : x ∈ verts B) (hy : y ∈ verts B) :
    s(x, y) ∈ edges (A * B) ↔ s(x, y) ∈ edges B := by
  change s(x, y) ∈ insert s(root A, root B) (edges A ∪ edges B) ↔ _
  simp only [mem_insert,mem_union,Sym2.eq_iff]
  have nx : x ≠ root A := fun h => disjoint_left.mp d (h ▸ root_mem A) hx
  have ny : y ≠ root A := fun h => disjoint_left.mp d (h ▸ root_mem A) hy
  have out : s(x, y) ∉ edges A := fun m => disjoint_left.mp d (endpoint A m (by simp)) hx
  tauto

private lemma contactLR {x y : V} (hx : x ∈ verts A) (hy : y ∈ verts B) :
    (x = y ∨ s(x, y) ∈ edges (A * B)) ↔ x = root A ∧ y = root B := by
  change (x = y ∨ s(x, y) ∈ insert s(root A, root B) (edges A ∪ edges B)) ↔ _
  simp only [mem_insert,mem_union,Sym2.eq_iff]
  have ne : x ≠ y := fun e => disjoint_left.mp d (e ▸ hx) hy
  have nx : x ≠ root B := fun e => disjoint_left.mp d hx (e ▸ root_mem B)
  have l : s(x, y) ∉ edges A := fun e => disjoint_left.mp d (endpoint A e (by simp)) hy
  have r : s(x, y) ∉ edges B := fun e => disjoint_left.mp d hx (endpoint B e (by simp))
  tauto

private lemma union_ok {X Y : Finset (Sym2 V)} (a : Induced (edges A) X) (b : Induced (edges B) Y)
    (sep : Avoid (root A) X ∨ Avoid (root B) Y) : Induced (edges (A * B)) (X ∪ Y) := by
  have sub : X ∪ Y ⊆ edges (A * B) := (union_subset_union a.1 b.1).trans (subset_insert ..)
  have cross {e f} (m : e ∈ X) (n : f ∈ Y) {x y : V} (u : x ∈ e) (v : y ∈ f)
      (clash : x = y ∨ s(x, y) ∈ edges (A * B)) : False := by
    obtain ⟨rfl,rfl⟩ := (contactLR d (endpoint A (a.1 m) u) (endpoint B (b.1 n) v)).mp clash
    exact sep.elim (fun h => h _ m u) (fun h => h _ n v)
  refine ⟨sub,?_⟩; intro e he f hf x hx y hy c
  rcases mem_union.mp he with l | r <;> rcases mem_union.mp hf with s | t
  · exact a.2 _ l _ s _ hx _ hy (c.imp_right ((contactL d (endpoint A (a.1 l) hx)
      (endpoint A (a.1 s) hy)).mp))
  · exact (cross l t hx hy c).elim
  · exact (cross s r hy hx (c.imp Eq.symm (fun h => (Sym2.eq_swap ▸ h)))).elim
  · exact b.2 _ r _ t _ hx _ hy (c.imp_right ((contactR d (endpoint B (b.1 r) hx)
      (endpoint B (b.1 t) hy)).mp))

private lemma union_avoid {X Y : Finset (Sym2 V)} (b : Y ⊆ edges B) (h : Avoid (root A) X) :
    Avoid (root A) (X ∪ Y) := by
  intro e he heR; rcases mem_union.mp he with l | r
  · exact h _ l heR
  · exact disjoint_left.mp d (root_mem A) (endpoint B (b r) heR)

private lemma union_far {X Y : Finset (Sym2 V)} (a : X ⊆ edges A) (b : Y ⊆ edges B)
    (h : Far (edges A) (root A) X) (k : Avoid (root B) Y) :
    Far (edges (A * B)) (root A) (X ∪ Y) := by
  intro e m x hx; rcases mem_union.mp m with l | r
  · obtain ⟨ne,out⟩ := h _ l _ hx
    exact ⟨ne,fun z => out ((contactL d (root_mem A) (endpoint A (a l) hx)).mp z)⟩
  · have no : ¬ (root A = x ∨ s(root A, x) ∈ edges (A * B)) := by
      intro hit; obtain ⟨_,eq⟩ := (contactLR d (root_mem A) (endpoint B (b r) hx)).mp hit
      exact k _ r (eq ▸ hx)
    tauto

private lemma bridge_ok {X Y : Finset (Sym2 V)} (a : Induced (edges A) X) (b : Induced (edges B) Y)
    (ha : Far (edges A) (root A) X) (hb : Far (edges B) (root B) Y) :
    Induced (edges (A * B)) (insert s(root A, root B) (X ∪ Y)) := by
  let br := s(root A, root B); let U := X ∪ Y
  have base := union_ok d a b (Or.inl (far_avoid ha))
  have l := union_far d a.1 b.1 ha (far_avoid hb)
  have r : Far (edges (A * B)) (root B) U := by
    have flip := union_far d.symm b.1 a.1 hb (far_avoid ha)
    simpa [edges,Sym2.eq_swap,union_comm,U] using flip
  have noCross {e} (m : e ∈ U) {x y} (hx : x ∈ br) (hy : y ∈ e) :
      ¬ (x = y ∨ s(x, y) ∈ edges (A * B)) := by
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact fun c => c.elim (l _ m _ hy).1 (l _ m _ hy).2
    · exact fun c => c.elim (r _ m _ hy).1 (r _ m _ hy).2
  refine ⟨insert_subset (mem_insert_self ..) base.1,?_⟩
  intro e he f hf x hx y hy c
  rcases mem_insert.mp he with rfl | m <;> rcases mem_insert.mp hf with rfl | n
  · rfl
  · exact (noCross n hx hy c).elim
  · exact (noCross m hy hx (c.imp Eq.symm (fun h => (Sym2.eq_swap ▸ h)))).elim
  · exact base.2 _ m _ n _ hx _ hy c

end Join
-- Read off the two restrictions of an arbitrary competitor. A selected bridge forces
-- both entire root neighborhoods to be clear in the restrictions.
omit [DecidableEq V] in
private theorem restrict_induced {F E M N : Finset (Sym2 V)} (h : Induced E M) (orig : F ⊆ E)
    (sub : N ⊆ M) (internal : N ⊆ F) : Induced F N :=
  ⟨internal,fun _ a _ b _ x _ y hit =>
    h.2 _ (sub a) _ (sub b) _ x _ y (hit.imp_right (fun m => orig m))⟩

omit [DecidableEq V] in
private lemma bridge_forces {E M L : Finset (Sym2 V)} {r s : V} (h : Induced E M)
    (br : s(r, s) ∈ M) (sub : L ⊆ M) (out : s(r, s) ∉ L) : Far E r L := by
  intro f m x hx
  have no (hit : r = x ∨ s(r, x) ∈ E) : False := by
    have eq := h.2 _ br _ (sub m) r (by simp) x hx hit; exact out (eq ▸ m)
  tauto

private def weight {W : Type*} [AddCommMonoid W] (w : Sym2 V → W) (M : Finset (Sym2 V)) :=
  ∑ e ∈ M, w e

/-- **Three entries at a rooted boundary.** Each field holds a weight and an edge set.
The table uses them for an unrestricted witness, one avoiding the root, and one avoiding
both the root and its neighbors. The structure itself does not certify these properties.

Source: the induced-matching objective of Kloks et al., [§3](https://arxiv.org/pdf/1110.3583v2#page=5);
the three boundary states for weighted trees are given here. -/
structure States (V W : Type*) where
  /-- Unrestricted matching. -/
  any : W × Finset (Sym2 V)
  /-- No selected edge incident to the root. -/
  avoid : W × Finset (Sym2 V)
  /-- No selected endpoint at the root or any neighbor of it. -/
  far : W × Finset (Sym2 V)

variable {W : Type*} [AddCommMonoid W] [LinearOrder W]

private def best (x y : W × Finset (Sym2 V)) := if x.1 < y.1 then y else x
private def combine (x y : W × Finset (Sym2 V)) : W × Finset (Sym2 V) :=
  (x.1 + y.1,x.2 ∪ y.2)
private def withEdge (e : Sym2 V) (c : W) (x : W × Finset (Sym2 V)) : W × Finset (Sym2 V) :=
  (c + x.1,insert e x.2)

private def step (e : Sym2 V) (w : W) (l r : States V W) : States V W :=
  let a := combine l.avoid r.any
  let b := combine l.any r.avoid
  let c := withEdge e w (combine l.far r.far)
  ⟨best (best a b) c,a,combine l.far r.avoid⟩

/-- **Bottom-up induced matching table.** An unselected bridge permits an unrestricted
matching on one side when the other root is unused. A selected bridge needs both child
root neighborhoods clear. For the clear-neighborhood state the retained root side is
clear and the other root is unused. The leaf values are all zero.

Source: Kloks et al., [§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5), for the
unweighted tree problem. The weighted three-state recurrence and witnesses are proved here. -/
def table (w : Sym2 V → W) : FreeMagma V → States V W
  | .of _ => ⟨(0,∅),(0,∅),(0,∅)⟩
  | .mul A B => let l := table w A
                let r := table w B
                step s(root A, root B) (w s(root A, root B)) l r

private def Feas (E : Finset (Sym2 V)) (w : Sym2 V → W) (z : W × Finset (Sym2 V)) :=
  Induced E z.2 ∧ z.1 = weight w z.2
private def Opt (E : Finset (Sym2 V)) (w : Sym2 V → W) (P : Finset (Sym2 V) → Prop)
    (z : W × Finset (Sym2 V)) := Feas E w z ∧ P z.2 ∧ ∀ M, Induced E M → P M → weight w M ≤ z.1

omit [DecidableEq V] [AddCommMonoid W] in
private lemma best_prop {P : W × Finset (Sym2 V) → Prop} {x y} (hx : P x) (hy : P y) :
    P (best x y) := by unfold best; split <;> assumption
omit [DecidableEq V] [AddCommMonoid W] in
private lemma best_left (x y : W × Finset (Sym2 V)) : x.1 ≤ (best x y).1 := by
  unfold best; split <;> order
omit [DecidableEq V] [AddCommMonoid W] in
private lemma best_right (x y : W × Finset (Sym2 V)) : y.1 ≤ (best x y).1 := by
  unfold best; split <;> order

private lemma table_opt [IsOrderedAddMonoid W] (w : Sym2 V → W) (T : FreeMagma V) (hT : Proper T) :
    let z := table w T
    Opt (edges T) w (fun _ => True) z.any ∧ Opt (edges T) w (Avoid (root T)) z.avoid ∧
      Opt (edges T) w (Far (edges T) (root T)) z.far := by
  induction T using FreeMagma.rec with
  | of v =>
    have alone {M : Finset (Sym2 V)} (h : Induced ∅ M) : M = ∅ := subset_empty.mp h.1
    have opt (P : Finset (Sym2 V) → Prop) (h : P ∅) : Opt ∅ w P (0,∅) := by
      exact ⟨⟨⟨Subset.rfl,by simp⟩,by simp [weight]⟩,h,fun M ok _ => by simp [alone ok,weight]⟩
    exact ⟨opt _ trivial,opt _ (by simp [Avoid]),opt _ (by simp [Far])⟩
  | mul A B ihA ihB =>
    let E := edges (A * B); let br := s(root A, root B)
    let l := table w A; let r := table w B; let u := combine l.avoid r.any
    let v := combine l.any r.avoid; let c := withEdge br (w br) (combine l.far r.far)
    let f := combine l.far r.avoid; let z := best (best u v) c
    obtain ⟨a0,a1,a2⟩ := ihA hT.1; obtain ⟨b0,b1,b2⟩ := ihB hT.2.1
    have dis := hT.2.2; have sep := edge_disjoint dis; have new := bridge_new dis
    have unionCost {x y : W × Finset (Sym2 V)} (hx : Feas (edges A) w x) (hy : Feas (edges B) w y) :
        (combine x y).1 = weight w (combine x y).2 := by
      simp only [combine,weight,sum_union (sep.mono hx.1.1 hy.1.1),hx.2,hy.2]
    have fu : Feas E w u := ⟨union_ok dis a1.1.1 b0.1.1 (.inl a1.2.1),unionCost a1.1 b0.1⟩
    have fv : Feas E w v := ⟨union_ok dis a0.1.1 b1.1.1 (.inr b1.2.1),unionCost a0.1 b1.1⟩
    have fc : Feas E w c := by
      refine ⟨bridge_ok dis a2.1.1 b2.1.1 a2.2.1 b2.2.1,?_⟩
      have fresh : br ∉ l.far.2 ∪ r.far.2 := fun m => new (union_subset_union a2.1.1.1 b2.1.1.1 m)
      change w br + (combine l.far r.far).1 = ∑ e ∈ insert br (l.far.2 ∪ r.far.2), w e
      rw [sum_insert fresh,unionCost a2.1 b2.1]; rfl
    have ff : Feas E w f := ⟨union_ok dis a2.1.1 b1.1.1 (.inr b1.2.1),unionCost a2.1 b1.1⟩
    have pick : Feas E w z := best_prop (best_prop fu fv) fc
    have au := union_avoid dis b0.1.1.1 a1.2.1
    have af := union_far dis a2.1.1.1 b1.1.1.1 a2.2.1 b1.2.1
    have upper (M) (ok : Induced E M) : weight w M ≤ z.1 ∧
        (Avoid (root A) M → weight w M ≤ u.1) ∧ (Far E (root A) M → weight w M ≤ f.1) := by
      let X := M ∩ edges A; let Y := M ∩ edges B
      have ae : edges A ⊆ E :=
        (subset_union_left : edges A ⊆ edges A ∪ edges B).trans (subset_insert ..)
      have be : edges B ⊆ E :=
        (subset_union_right : edges B ⊆ edges A ∪ edges B).trans (subset_insert ..)
      have ax : Induced (edges A) X := restrict_induced ok ae inter_subset_left inter_subset_right
      have by' : Induced (edges B) Y := restrict_induced ok be inter_subset_left inter_subset_right
      have xm : X ⊆ M := inter_subset_left; have ym : Y ⊆ M := inter_subset_left
      have dx : Disjoint X Y := sep.mono ax.1 by'.1
      have costAdd : weight w (X ∪ Y) = weight w X + weight w Y := sum_union dx
      have cover {e} (he : e ∈ M) (ne : e ≠ br) : e ∈ X ∪ Y := by
        have split := (mem_insert.mp (ok.1 he)).resolve_left ne
        exact (mem_union.mp split).elim (fun m => mem_union_left _ (mem_inter.mpr ⟨he,m⟩))
          (fun m => mem_union_right _ (mem_inter.mpr ⟨he,m⟩))
      by_cases hit : br ∈ M
      · have forb : br ∉ X ∪ Y := fun m => new (union_subset_union ax.1 by'.1 m)
        have eq : M = insert br (X ∪ Y) := by
          ext e; constructor
          · intro m; by_cases h : e = br
            · simp [h]
            · exact mem_insert_of_mem (cover m h)
          · intro m; exact (mem_insert.mp m).elim (fun h => h ▸ hit) (fun u => union_subset xm ym u)
        have farX := bridge_forces ok hit xm (fun h => forb (mem_union_left _ h))
        have rev : s(root B, root A) = br := Sym2.eq_swap
        have farY := bridge_forces ok (rev ▸ hit) ym (fun h => forb (mem_union_right _ (rev ▸ h)))
        have fx : Far (edges A) (root A) X := fun e he x hx =>
          ⟨(farX e he x hx).1,fun m => (farX e he x hx).2 (ae m)⟩
        have fy : Far (edges B) (root B) Y := fun e he x hx =>
          ⟨(farY e he x hx).1,fun m => (farY e he x hx).2 (be m)⟩
        have bound := add_le_add (a2.2.2 X ax fx) (b2.2.2 Y by' fy)
        have value : weight w M = w br + (weight w X + weight w Y) := by
          rw [eq,weight,sum_insert forb]; exact congrArg (w br + ·) costAdd
        have impossible (h : Avoid (root A) M) := h _ hit (show root A ∈ br by simp [br])
        refine ⟨?_,fun h => (impossible h).elim,fun h => (impossible (far_avoid h)).elim⟩
        rw [value]; exact (add_le_add_right bound _).trans (best_right (best u v) c)
      · have eq : M = X ∪ Y := Subset.antisymm (fun e m => cover m (fun h => hit (h ▸ m)))
          (union_subset xm ym)
        have one : Avoid (root A) X ∨ Avoid (root B) Y := by
          by_contra! no; unfold Avoid at no; push Not at no
          obtain ⟨⟨e,ex,er⟩,f,fy,fr⟩ := no
          exact disjoint_left.mp dx ex ((ok.2 _ (xm ex) _ (ym fy) _ er _ fr
            (.inr (mem_insert_self ..))) ▸ fy)
        have h1 (left : Avoid (root A) X) : weight w M ≤ u.1 := by
          rw [eq,costAdd]; exact add_le_add (a1.2.2 _ ax left) (b0.2.2 _ by' trivial)
        have h2 (right : Avoid (root B) Y) : weight w M ≤ v.1 := by
          rw [eq,costAdd]; exact add_le_add (a0.2.2 _ ax trivial) (b1.2.2 _ by' right)
        refine ⟨one.elim (fun h => (h1 h).trans ((best_left u v).trans (best_left _ c)))
          (fun h => (h2 h).trans ((best_right u v).trans (best_left _ c))),
          fun h => h1 (fun e he => h e (xm he)),?_⟩
        intro h; rw [eq,costAdd]; apply add_le_add (a2.2.2 _ ax ?_) (b1.2.2 _ by' ?_)
        · intro e m x hx; have z' := h e (xm m) x hx; exact ⟨z'.1,fun p => z'.2 (ae p)⟩
        · intro e m hy; exact (h e (ym m) _ hy).2 (mem_insert_self ..)
    exact ⟨⟨pick,trivial,fun M h _ => (upper M h).1⟩,⟨fu,au,fun M h => (upper M h).2.1⟩,
      ⟨ff,af,fun M h => (upper M h).2.2⟩⟩

/-- **All three boundary states of a proper assembly are attained optima.** Suppose the
children at every join have disjoint vertex labels and addition preserves the weight order.
Each table value is the weight of its returned induced matching and dominates every matching
allowed in that state. Negative edges do not force a nonempty answer.

Source: Kloks et al., [§3, Theorem 5](https://arxiv.org/pdf/1110.3583v2#page=5), for the
cardinality problem on trees. The weighted boundary optima are proved here. -/
theorem table_spec [IsOrderedAddMonoid W] (w : Sym2 V → W) (T : FreeMagma V) (h : Proper T) :
    let z := table w T
    let spec := fun (P : Finset (Sym2 V) → Prop) (a : W × Finset (Sym2 V)) =>
      Induced (edges T) a.2 ∧ a.1 = ∑ e ∈ a.2, w e ∧ P a.2 ∧
        ∀ M, Induced (edges T) M → P M → (∑ e ∈ M, w e) ≤ a.1
    spec (fun _ => True) z.any ∧ spec (Avoid (root T)) z.avoid ∧
      spec (Far (edges T) (root T)) z.far := by
  obtain ⟨a,b,c⟩ := table_opt w T h
  exact ⟨⟨a.1.1,a.1.2,a.2⟩,⟨b.1.1,b.1.2,b.2⟩,c.1.1,c.1.2,c.2⟩

end Cslib.Algorithms.Lean.TreeInducedMatching
