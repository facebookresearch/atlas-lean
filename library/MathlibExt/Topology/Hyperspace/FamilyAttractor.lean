/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.CylinderBounds
public import MathlibExt.Dynamics.MoranDimension
import Mathlib.Tactic

/-! # Hausdorff estimates for compact families of self-maps -/

public noncomputable section

open Set Filter Metric TopologicalSpace Topology Function

namespace CompactCylinders

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
local notation "Maps" => NonemptyCompacts C(X, X)
local notation "W(" w ")" => (fun i ↦ ContinuousMap.toFun (Subtype.val (w i)))

/-- **One iteration of a compact map family on a compact seed.**

Send a nonempty compact set $S$ to the union of its images under the maps in $F$. For a
nonempty compact family of continuous maps on a nonempty compact metric space, this again
is a nonempty compact set. The hyperspace carries its Hausdorff metric.

Source: Classical Hutchinson operator, formalized here by compact evaluation. See
A. Arbieto and A. Trilles, [*On the space of iterated function systems and their topological
stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §1, p. 1 and §2, pp. 2–3. -/
@[expose]
def step (F : Maps) (S : NonemptyCompacts X) : NonemptyCompacts X :=
  (F ×ˢ S).map (fun p : C(X, X) × X ↦ p.1 p.2) (by fun_prop)

omit [Nonempty X] in
private lemma mem_step {F : Maps} {S : NonemptyCompacts X} {z : X} :
    z ∈ step F S ↔ ∃ (f : F) (x : X), x ∈ S ∧ f.val x = z := by
  constructor
  · rintro ⟨⟨f,x⟩,⟨hf,hx⟩,rfl⟩; exact ⟨⟨f,hf⟩,x,hx,rfl⟩
  · rintro ⟨f,x,hx,rfl⟩; exact ⟨(f.val,x),⟨f.prop,hx⟩,rfl⟩

private def front {A : Type*} (a : A) (w : ℕ → A) : ℕ → A
  | 0 => a
  | n+1 => w n

omit [Nonempty X] in
private lemma mem_iter {F : Maps} {S : NonemptyCompacts X} (k : ℕ) (z : X) :
    z ∈ (step F)^[k] S ↔ ∃ (w : ℕ → F) (x : X), x ∈ S ∧ word W(w) k x = z := by
  induction k generalizing z with
  | zero => exact ⟨fun hz ↦ ⟨fun _ ↦ Classical.ofNonempty,z,hz,rfl⟩,fun ⟨_,_,hx,he⟩ ↦ he ▸ hx⟩
  | succ k ih =>
    rw [iterate_succ_apply', mem_step]; constructor
    · rintro ⟨f,y,hy,rfl⟩; obtain ⟨w,x,hx,rfl⟩ := (ih _).mp hy
      exact ⟨front f w,x,hx,rfl⟩
    · rintro ⟨w,x,hx,rfl⟩; exact ⟨w 0,_,(ih _).mpr ⟨fun i ↦ w (i+1),x,hx,rfl⟩,rfl⟩

private lemma iter_bound (F : Maps) (S T : NonemptyCompacts X) (k : ℕ) :
    dist ((step F)^[k] S) ((step F)^[k] T) ≤ width F k := by
  have one (S T : NonemptyCompacts X) : ∀ z ∈ (step F)^[k] S,
      ∃ y ∈ (step F)^[k] T, dist z y ≤ width F k := by
    intro z hz; obtain ⟨w,x,hx,rfl⟩ := (mem_iter k z).mp hz
    obtain ⟨t,ht⟩ := T.nonempty
    exact ⟨_,(mem_iter k _).mpr ⟨w,t,ht,rfl⟩,(prefix_bound F k).1 w x t⟩
  obtain ⟨z,hz⟩ := ((step F)^[k] S).nonempty
  obtain ⟨_,_,hb⟩ := one S T z hz
  exact hausdorffDist_le_of_mem_dist (dist_nonneg.trans hb) (one S T) (one T S)

/-- **Continuous coding and uniform Hausdorff attraction.**

A nonempty compact family $F$ of maps strictly decreasing every nonzero distance on a nonempty
compact metric space has a unique nonempty compact invariant set $A$. There is a continuous
address map from $F^{\mathbb N}$ onto $A$ as a subset of the phase space, intertwining the first
letter and the tail. For every nonempty compact seed $S$ and $k\ge0$, the Hausdorff distance
from the $k$th iterate of the union-of-images operator on $S$ to $A$ is at most $D_k$.

Source: Classical weakly hyperbolic attractor context: A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, p. 3, attribute the extension of invariant-attractor existence to
[2]. The uniform finite-depth bound from every compact seed is derived here. -/
theorem attraction (F : Maps) (h : ∀ f ∈ F, ∀ x y : X, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ (A : NonemptyCompacts X) (a : C(ℕ → F, X)), range a = (A : Set X) ∧
      (∀ w : ℕ → F, a w = (w 0).val (a (fun i ↦ w (i+1)))) ∧ step F A = A ∧
      (∀ B : NonemptyCompacts X, step F B = B → B = A) ∧
      ∀ (S : NonemptyCompacts X) k, dist ((step F)^[k] S) A ≤ width F k := by
  obtain ⟨a,_,shift,_⟩ := coding F h
  let A : NonemptyCompacts X := ⟨⟨range a,isCompact_range a.continuous⟩,range_nonempty _⟩
  have fixed : step F A = A := by
    apply NonemptyCompacts.ext; ext z; change z ∈ step F A ↔ z ∈ range a
    rw [mem_step]; constructor
    · rintro ⟨f,_,⟨w,rfl⟩,rfl⟩; exact ⟨front f w,shift (front f w)⟩
    · rintro ⟨w,rfl⟩; exact ⟨w 0,_,mem_range_self (fun i ↦ w (i+1)),(shift w).symm⟩
  have hb (S : NonemptyCompacts X) (k : ℕ) : dist ((step F)^[k] S) A ≤ width F k := by
    simpa only [(show IsFixedPt (step F) A from fixed).iterate k |>.eq] using iter_bound F S A k
  refine ⟨A,a,rfl,shift,fixed,?_,hb⟩
  intro B hf; apply dist_le_zero.mp
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds (shrinking F h)
  intro k; simpa only [(show IsFixedPt (step F) B from hf).iterate k |>.eq] using hb B k

/-- **Existence and uniqueness in the finite-family attractor predicate.**

Let $n>0$ and let $f_0,\ldots,f_{n-1}$ strictly decrease distances between distinct points of
a nonempty compact metric space. There is exactly one nonempty compact subset equal to the
union of its images under these maps. No similarities or separation of their images is needed.

Source: Uses the finite-family attractor predicate in ATLAS's Moran dimension theorem. For
classical existence context see A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, pp. 2–3, which attributes the weakly hyperbolic extension to [2]. -/
theorem finite_family {n : ℕ} [NeZero n] (f : Fin n → C(X, X))
    (h : ∀ i x y, x ≠ y → dist (f i x) (f i y) < dist x y) :
    ∃! S, MathlibExt.Dynamics.MoranDimensionWanted.Dynamics.IsAttractor
      (fun i ↦ (f i).toFun) S := by
  let F : Maps := ⟨⟨range f, (finite_range _).isCompact⟩,range_nonempty _⟩
  have conv (S : NonemptyCompacts X) : (step F S : Set X) = ⋃ i, f i '' (S : Set X) := by
    ext z; change z ∈ step F S ↔ _; rw [mem_step,mem_iUnion]; constructor
    · rintro ⟨⟨_,⟨i,rfl⟩⟩,x,hx,rfl⟩; exact ⟨i,x,hx,rfl⟩
    · rintro ⟨i,x,hx,rfl⟩; exact ⟨⟨f i,mem_range_self i⟩,x,hx,rfl⟩
  obtain ⟨A,_,_,_,ha,hu,_⟩ := attraction F (by rintro _ ⟨i,rfl⟩; exact h i)
  refine ⟨A,⟨A.isCompact,A.nonempty,?ens⟩,?_⟩
  case ens => exact (congrArg SetLike.coe ha).symm.trans (conv A)
  rintro T ⟨hc,hn,ht⟩; let B : NonemptyCompacts X := ⟨⟨T,hc⟩,hn⟩
  exact congrArg SetLike.coe (hu B (NonemptyCompacts.ext ((conv B).trans ht.symm)))

private lemma match_point {Y : Type*} [MetricSpace Y] (S T : NonemptyCompacts Y) {x : Y}
    (hx : x ∈ S) : ∃ y ∈ T, dist x y ≤ dist S T := by
  obtain ⟨y,hy,he⟩ := T.isCompact.exists_infDist_eq_dist T.nonempty x
  refine ⟨y,hy,?_⟩; rw [← he]
  have hb := infDist_le_infDist_add_hausdorffDist (x := x) (s := (S : Set Y)) (t := (T : Set Y))
    (hausdorffEDist_ne_top_of_nonempty_of_bounded S.nonempty T.nonempty S.isCompact.isBounded
      T.isCompact.isBounded)
  simpa only [TopologicalSpace.NonemptyCompacts.dist_eq, infDist_zero_of_mem hx, zero_add] using hb

/-- **Hausdorff perturbation bounds at finite depth.**

Let $F,G$ be nonempty compact families of continuous self-maps of a nonempty compact metric
space, with all the maps in $F$ nonexpansive. Write $\delta$ for the Hausdorff distance between
the two families in the uniform metric. Starting from any two nonempty compact seeds, the
Hausdorff distance between the respective $k$th union-of-images iterates is at most
$D_k(F)+k\delta$. In particular the same bound holds between any invariant sets $A$ for $F$
and $B$ for $G$. No nonexpansiveness or distance decrease is required of $G$.

Source: Finite-depth estimate derived here. A. Arbieto and A. Trilles,
[*On the space of iterated function systems and their topological stability*](https://arxiv.org/pdf/2009.14317v1),
arXiv:2009.14317v1 (2020), §2, p. 3, use the Hausdorff metric on compact sets of self-maps with the
uniform metric. Their structural-stability results are not this estimate. -/
theorem perturbation (F G : Maps) (h : ∀ f ∈ F, ∀ x y : X, dist (f x) (f y) ≤ dist x y)
    (k : ℕ) : (∀ S T : NonemptyCompacts X, dist ((step F)^[k] S) ((step G)^[k] T) ≤
      width F k + k * dist F G) ∧ ∀ A B, step F A = A → step G B = B →
      dist A B ≤ width F k + k * dist F G := by
  have one (S T : NonemptyCompacts X) : dist (step F S) (step G T) ≤ dist S T + dist F G := by
    have compare {f : C(X, X)} (hf : f ∈ F) (g : C(X, X)) (x y : X) :
        dist (f x) (g y) ≤ dist x y + dist f g := by
      apply (dist_triangle (f x) (f y) (g y)).trans
      apply add_le_add _ (ContinuousMap.dist_apply_le_dist y)
      exact h f hf x y
    apply hausdorffDist_le_of_mem_dist (add_nonneg dist_nonneg dist_nonneg)
    · intro z hz; obtain ⟨f,x,hx,rfl⟩ := mem_step.mp hz
      obtain ⟨g,hg,he⟩ := match_point F G f.prop; obtain ⟨y,hy,hxy⟩ := match_point S T hx
      exact ⟨_,mem_step.mpr ⟨⟨g,hg⟩,y,hy,rfl⟩,(compare f.prop g x y).trans (add_le_add hxy he)⟩
    · intro z hz; obtain ⟨g,y,hy,rfl⟩ := mem_step.mp hz
      obtain ⟨f,hf,he⟩ := match_point G F g.prop; obtain ⟨x,hx,hxy⟩ := match_point T S hy
      refine ⟨_,mem_step.mpr ⟨⟨f,hf⟩,x,hx,rfl⟩,?_⟩; rw [dist_comm]
      exact (compare hf g.val x y).trans (add_le_add (by simpa [dist_comm] using hxy)
        (by simpa [dist_comm] using he))
  have err (T : NonemptyCompacts X) (n : ℕ) :
      dist ((step F)^[n] T) ((step G)^[n] T) ≤ n * dist F G := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']; apply (one _ _).trans; push_cast; linarith
  have estimate (S T : NonemptyCompacts X) := (dist_triangle ((step F)^[k] S) ((step F)^[k] T)
    ((step G)^[k] T)).trans (add_le_add (iter_bound F S T k) (err T k))
  refine ⟨estimate,fun A B ha hb ↦ ?_⟩
  simpa only [((show IsFixedPt (step F) A from ha).iterate k).eq,
    ((show IsFixedPt (step G) B from hb).iterate k).eq] using estimate A B

end CompactCylinders
