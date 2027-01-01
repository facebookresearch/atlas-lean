/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeOrienteering.Model
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Tauto

/-!
# Lower bound by crossings of rooted edge cuts

In a valid tree an edge separates its descendant labels from the starting root. Reaching a
prescribed terminal in that side costs one crossing; collecting a prize there and ending outside
costs two. Extra crossings cannot lower the cost; crossing a zero-length edge adds nothing.
-/

public section

namespace Cslib.Algorithms.Lean.TreeOrienteering.Tree

open Finset

/-- **Downstream side and length for every tree edge.** Each graft bridge contributes
its entire second subtree as the side away from the root.

Source: cut description proved here for the walk problem of Buchin et al.,
[§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[expose] def cuts : Tree → List (Finset ℕ × ℕ)
  | .tip _ => []
  | .graft A w B => (B.verts,w) :: (A.cuts ++ B.cuts)

private lemma subcut {T : Tree} {S : Finset ℕ} {w} (m : (S, w) ∈ T.cuts) : S ⊆ T.verts := by
  induction T with
  | tip => cases m
  | graft A d B ha hb =>
    rcases List.mem_cons.mp m with eq | old
    · cases eq; exact subset_union_right
    · rcases List.mem_append.mp old with l | r
      · exact (ha l).trans subset_union_left
      · exact (hb r).trans subset_union_right

private lemma outside {T : Tree} (v : T.Valid) {S : Finset ℕ} {w} (m : (S, w) ∈ T.cuts) :
    T.root ∉ S := by
  induction T with
  | tip => cases m
  | graft A d B ha _ =>
    rcases List.mem_cons.mp m with eq | old
    · cases eq; exact disjoint_left.mp v.2.2 A.root_mem
    · rcases List.mem_append.mp old with l | r
      · exact ha v.1 l
      · exact fun hx => disjoint_left.mp v.2.2 A.root_mem (subcut r hx)

private def crossing (S : Finset ℕ) (x y : ℕ) : ℕ :=
  if decide (x ∈ S) = decide (y ∈ S) then 0 else 1

/-- **Sum of separating edge lengths.** On a valid decomposition, for two labels in the tree,
this is their tree distance, including the length of a single original edge. The function
also accepts labels outside the tree. Outside the tree, the value need not certify a route
from the root.

Source: derived here for tree walks in the sense of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def distance (T : Tree) (x y : ℕ) : ℕ := (T.cuts.map fun e => e.2 * crossing e.1 x y).sum

private lemma dist_graft (A B : Tree) (w x y : ℕ) :
    (graft A w B).distance x y = w * crossing B.verts x y + A.distance x y + B.distance x y := by
  simp [distance,cuts,Nat.add_assoc]

private lemma invisible {T : Tree} (v : T.Valid) {x y}
    (hx : x = T.root ∨ x ∉ T.verts) (hy : y = T.root ∨ y ∉ T.verts) : T.distance x y = 0 := by
  have absent {z : ℕ} (h : z = T.root ∨ z ∉ T.verts) {e : Finset ℕ × ℕ} (m : e ∈ T.cuts) :
      z ∉ e.1 := by
    rcases h with rfl | n
    · exact outside v m
    · exact fun a => n (subcut m a)
  apply List.sum_eq_zero (fun n h => ?_); obtain ⟨e,m,rfl⟩ := List.mem_map.mp h
  simp [crossing,absent hx m,absent hy m]

/-- **A genuine edge pays its own length, in either direction.** Its endpoints are on
opposite sides of exactly its own cut and on the same side of all other cuts.

Source: proved here for original graph travel as in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem Step.distance_eq {T : Tree} {x y c} (h : T.Step x c y) (v : T.Valid) :
    T.distance x y = c := by
  induction T with
  | tip => cases h
  | graft A w B ha hb =>
    obtain ⟨va,vb,dis⟩ := v; rw [dist_graft]
    rcases h with e | e | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · have u := disjoint_left.mp dis e.mem.1; have z := disjoint_left.mp dis e.mem.2
      simp [crossing,u,z,ha e va,invisible vb (.inr u) (.inr z)]
    · have u := disjoint_left.mp dis.symm e.mem.1; have z := disjoint_left.mp dis.symm e.mem.2
      simp [crossing,e.mem.1,e.mem.2,hb e vb,invisible va (.inr u) (.inr z)]
    · have a := disjoint_left.mp dis A.root_mem; have b := disjoint_left.mp dis.symm B.root_mem
      simp [crossing,a,B.root_mem,invisible va (.inl rfl) (.inr b),invisible vb (.inr a) (.inl rfl)]
    · have a := disjoint_left.mp dis A.root_mem; have b := disjoint_left.mp dis.symm B.root_mem
      simp [crossing,a,B.root_mem,invisible va (.inr b) (.inl rfl),invisible vb (.inl rfl) (.inr a)]

private def times (S : Finset ℕ) (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::l => crossing S x y + times S y l

private def finish (x : ℕ) : List ℕ → ℕ
  | [] => x
  | y::l => finish y l

private lemma change_le (S : Finset ℕ) (x : ℕ) (l : List ℕ) :
    crossing S x (finish x l) ≤ times S x l := by
  induction l generalizing x with
  | nil => simp [finish,crossing,times]; rfl
  | cons y l ih =>
    have h := ih y; simp only [finish,times]; unfold crossing at h ⊢
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> by_cases c : finish y l ∈ S <;> simp_all

private lemma round_le {S : Finset ℕ} {x} {l : List ℕ} (start : x ∉ S)
    (stop : finish x l ∉ S) (touch : ¬ Disjoint (seen x l) S) : 2 ≤ times S x l := by
  induction l generalizing x with
  | nil => simp [seen,start] at touch
  | cons y l ih =>
    change finish y l ∉ S at stop; change crossing S x y + times S y l ≥ 2
    by_cases b : y ∈ S
    · have h := change_le S y l; simp [crossing,start,b,stop] at h ⊢; omega
    · have used : ¬ Disjoint (seen y l) S := by simpa [seen,start] using touch
      simpa [crossing,start,b] using ih b stop used

private def rate (S Y : Finset ℕ) (t : ℕ) : ℕ := if t ∈ S then 1 else if Disjoint Y S then 0 else 2

/-- **Necessary travel for chosen vertices and a fixed end.** Sum each edge length once
on the root-to-terminal path and twice for any other downstream side containing a chosen
vertex. Edges meeting neither condition contribute nothing. In a valid tree a walk from the root
cannot cost less (`Route.need_le`).

Source: proved here for fixed-end tree orienteering, starting from the walk/prize objective
of Buchin et al., [§1, p. 2](https://arxiv.org/pdf/2410.12401v1#page=2). -/
def need (T : Tree) (Y : Finset ℕ) (t : ℕ) : ℕ := (T.cuts.map fun e => e.2 * rate e.1 Y t).sum

/-- **No travel on a singleton.** Its only vertex can collect its prize without moving.

Source: immediate for the walk model in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[simp] theorem need_tip (x) (Y : Finset ℕ) (t) : (tip x).need Y t = 0 := by simp [need,cuts]

/-- **Bridge term in the subtree knapsack.** The terminal may be outside a child: all
hits in that child then require return excursions.

Source: proved here for the walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem need_graft (A B : Tree) (w) (Y : Finset ℕ) (t) :
    (graft A w B).need Y t = A.need Y t + B.need Y t +
      (if t ∈ B.verts then w else if Disjoint Y B.verts then 0 else 2*w) := by
  by_cases m : t ∈ B.verts <;> by_cases d : Disjoint Y B.verts <;>
    simp [need,cuts,rate,m,d,Nat.mul_comm,Nat.add_comm]

/-- **Additional requested vertices cannot reduce the cut sum.**

Source: proved here for the distinct-prize walk model of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem need_mono (T : Tree) {X Y : Finset ℕ} (sub : X ⊆ Y) (t) : T.need X t ≤ T.need Y t := by
  induction T with
  | tip => simp
  | graft A w B ha hb =>
    rw [need_graft,need_graft]; apply Nat.add_le_add (Nat.add_le_add ha hb)
    by_cases endIn : t ∈ B.verts
    · simp [endIn]
    · by_cases avoid : Disjoint Y B.verts
      · simp [endIn,avoid,avoid.mono_left sub]
      · simp [endIn,avoid]; split <;> omega

/-- **With no required side visits the cut sum of a valid tree is the root-to-terminal distance.**
Spine edges are charged once even when no prize is requested.

Source: proved here for fixed-end tree travel in the walk model of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem need_empty (T : Tree) (v : T.Valid) (t : ℕ) : T.need ∅ t = T.distance T.root t := by
  unfold need distance; congr 1; apply List.map_congr_left; intro e m
  have out := outside v m; by_cases inside : t ∈ e.1 <;> simp [rate,crossing,out,inside]

private def account (T : Tree) (x : ℕ) (l : List ℕ) :=
  (T.cuts.map fun e => e.2 * times e.1 x l).sum

private lemma account_cons (T : Tree) (a b : ℕ) (l : List ℕ) :
    account T a (b::l) = T.distance a b + account T b l := by
  simp only [account,distance,times,Nat.mul_add]; induction T.cuts with
  | nil => simp
  | cons _ _ hh => simp only [List.map_cons,List.sum_cons] at hh ⊢; omega

private lemma accounting {T : Tree} (v : T.Valid) {s l t c} (r : T.Route s l t c) :
    account T s l = c ∧ finish s l = t := by
  induction r with
  | stay => simp [account,times,finish]
  | @move a b z d k l edge _ ih =>
    exact ⟨by rw [account_cons,edge.distance_eq v,ih.1],ih.2⟩

private lemma bound_account (T : Tree) (v : T.Valid) (l : List ℕ) (t : ℕ)
    (last : finish T.root l = t) : T.need (seen T.root l) t ≤ account T T.root l := by
  unfold need account
  have each (e : Finset ℕ × ℕ) (m : e ∈ T.cuts) :
      e.2 * rate e.1 (seen T.root l) t ≤ e.2 * times e.1 T.root l := by
    apply Nat.mul_le_mul_left; have out := outside v m
    unfold rate; split
    next inside =>
      have crossingLe := change_le e.1 T.root l; simpa [crossing,out,last,inside] using crossingLe
    next beyond => split
                   · exact Nat.zero_le _
                   · exact round_le out (last ▸ beyond) (by assumption)
  have add (es : List (Finset ℕ × ℕ)) (sub : es ⊆ T.cuts) :
      (es.map fun e => e.2 * rate e.1 (seen T.root l) t).sum ≤
        (es.map fun e => e.2 * times e.1 T.root l).sum := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      exact Nat.add_le_add (each e (sub (.head _))) (ih (fun _ m => sub (.tail _ m)))
  exact add _ (fun _ h => h)

/-- **Lower bound against every original-edge route from the root of a valid tree.** Repeated visits
cannot evade an edge charge. The bound concerns the entire set actually visited by an arbitrary
route, not just a family of tours generated by the algorithm.

Source: cut argument proved here for the repeated-visit objective in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem Route.need_le {T : Tree} (v : T.Valid) {l t c} (r : T.Route T.root l t c) :
    T.need (seen T.root l) t ≤ c := by
  obtain ⟨cost,last⟩ := accounting v r; rw [← cost]; exact bound_account T v l t last

/-- **Tree-matrix symmetry.** The separating cuts are unchanged by swapping endpoints.

Source: proved here for undirected travel costs as in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem distance_comm (T : Tree) (x y : ℕ) : T.distance x y = T.distance y x := by
  simp only [distance]; congr 1; apply List.map_congr_left; intro e _; simp [crossing,eq_comm]

/-- **Triangle inequality for tree travel.** A shortcut cannot cost more than going via
any intermediate label. No strict positivity is assumed for lengths.

Source: verified here for the edge-length walk objective in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem distance_triangle (T : Tree) (x y z : ℕ) :
    T.distance x z ≤ T.distance x y + T.distance y z := by
  unfold distance; induction T.cuts with
  | nil => simp
  | cons e es ih =>
    have tri : crossing e.1 x z ≤ crossing e.1 x y + crossing e.1 y z := by
      unfold crossing
      by_cases a : x ∈ e.1 <;> by_cases b : y ∈ e.1 <;> by_cases c : z ∈ e.1 <;> simp [a,b,c]
    have h := Nat.mul_le_mul_left e.2 tri; rw [Nat.mul_add] at h
    simp only [List.map_cons,List.sum_cons]; omega

/-- **Travel from a label to itself costs nothing.** This does not assert that distinct
labels must be a positive distance apart.

Source: proved here for nonnegative edge costs in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[simp] theorem distance_self (T : Tree) (x : ℕ) : T.distance x x = 0 := by
  unfold distance; apply List.sum_eq_zero; intro n h; obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  simp only [crossing,ite_true,Nat.mul_zero]

/-- **Metric travel through listed waypoints to a fixed endpoint.** These consecutive
waypoints need not themselves be joined by original tree edges.

Source: metric-closure interpretation given here for the walk objective in Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
@[expose] def via (T : Tree) (x : ℕ) (l : List ℕ) (t : ℕ) : ℕ := match l with
  | [] => T.distance x t
  | y::ys => T.distance x y + via T y ys t

private lemma via_triangle (T : Tree) (x y t : ℕ) (l : List ℕ) :
    via T x l t ≤ T.distance x y + via T y l t := by
  cases l with
  | nil => exact distance_triangle ..
  | cons z zs => simp only [via]; have := distance_triangle T x y z; omega

/-- **Shortcutting waypoints never increases travel.** Endpoints are kept fixed; in
particular one may keep only one occurrence of each intermediate reward label.

Source: proved here for the walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem via_sublist (T : Tree) {l r : List ℕ} (h : l.Sublist r) (x t : ℕ) :
    T.via x l t ≤ T.via x r t := by
  induction h generalizing x with
  | slnil => exact le_rfl
  | @cons l r a _ ih => exact (ih x).trans (via_triangle T x a t r)
  | @cons_cons l r a _ ih => exact Nat.add_le_add_left (ih a) _

/-- **Cost of following all the stops of an original walk in the metric closure.**
The extra final hop from the terminal to itself costs zero. Earlier traversals are
charged their edge lengths, which may also be zero.

Source: proved here for the original walk cost of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem Route.via_eq {T : Tree} (v : T.Valid) {x l t c} (r : T.Route x l t c) :
    T.via x l t = c := by
  induction r with
  | stay => simp [via]
  | move e _ ih => simp [via,e.distance_eq v,ih]

/-- **Cut lower bound for arbitrary waypoints.** Even a complete-matrix itinerary must
pay for each separating edge. Unlike an original-edge route, it need not list the
intermediate vertices on each hop.

Source: derived here from the walk objective of Buchin et al.,
[§1](https://arxiv.org/pdf/2410.12401v1#page=2). -/
theorem need_le_via (T : Tree) (v : T.Valid) (l : List ℕ) (t : ℕ) :
    T.need (insert t (seen T.root l)) t ≤ T.via T.root l t := by
  have stop (x : ℕ) : finish x (l ++ [t]) = t := by
    induction l generalizing x with
    | nil => rfl
    | cons y ys ih => exact ih y
  have cost (x : ℕ) : account T x (l ++ [t]) = T.via x l t := by
    clear stop
    induction l generalizing x with
    | nil => simp [account,times,via,distance]
    | cons y ys ih =>
      change account T x (y::(ys ++ [t])) = T.distance x y + T.via y ys t
      rw [← ih y,account_cons]
  have eq : insert t (seen T.root l) = seen T.root (l ++ [t]) := by ext i; simp [seen]; tauto
  rw [eq,← cost]; exact bound_account T v _ _ (stop _)

end Cslib.Algorithms.Lean.TreeOrienteering.Tree
