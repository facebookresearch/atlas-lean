/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenKernel
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.VanKampenSurjectivity
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.DiscreteSubset
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.SimplyConnectedProd
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! # Deleting isolated points without changing the fundamental group

A punctured ball in dimension at least three is simply connected. Van Kampen
then detects which loops survive adding its center back. Compact families of
paths meet only finitely many of a closed discrete set of deleted points.
-/

public noncomputable section

open CategoryTheory Set Function Metric TopologicalSpace
open FundamentalGroup MathlibExt.Topology.Homotopy.VanKampenWanted

namespace DiscretePunctures

variable {X : Type*} [TopologicalSpace X]

private lemma changeBase {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) {a b : X}
    (p : Path a b) (h : Bijective (map f a)) : Bijective (map f b) := by
  let e := fundamentalGroupMulEquivOfPath p
  let e' := fundamentalGroupMulEquivOfPath (p.map f.continuous)
  have eq : (map f b : _ → _) = e' ∘ (map f a) ∘ e.symm := by
    funext g; simpa [e, e'] using map_fundamentalGroupMulEquivOfPath f p (e.symm g)
  rw [eq]; exact e'.bijective.comp (h.comp e.symm.bijective)

private lemma twoAtOverlap (U V : Set X) (ou : IsOpen U) (ov : IsOpen V) (cover : U ∪ V = univ)
    (pu : IsPathConnected U) (sv : IsSimplyConnected V) (sw : IsSimplyConnected (U ∩ V))
    (b : ↥(U ∩ V)) : Bijective (map (ContinuousMap.subtypeVal U) (inclusionInterLeft U V b)) := by
  let l := map (inclusionSub U) (inclusionInterLeft U V b)
  let r := map (inclusionSub V) (inclusionInterRight U V b)
  let φ := Monoid.Coprod.lift l r
  have := sv.simplyConnectedSpace
  have := sw.simplyConnectedSpace
  have inj : Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    unfold φ l r
    rw [ker_vanKampen_two U V ou ov cover]
    · apply bot_unique; apply Subgroup.normalClosure_le_normal
      rintro _ ⟨w, rfl⟩; rw [Subsingleton.elim w 1]; simp
    solve_by_elim* [sv.isPathConnected, sw.isPathConnected]
  constructor
  · have e : φ.comp Monoid.Coprod.inl = l := Monoid.Coprod.lift_comp_inl ..
    change Injective l; rw [← e]; exact inj.comp Monoid.Coprod.inl_injective
  · let D : Bool → Opens X := fun i ↦ if i then ⟨U, ou⟩ else ⟨V, ov⟩
    have hc : IsOpenCover D := by
      apply IsOpenCover.mk; apply top_unique; intro y _
      rcases (show y ∈ U ∪ V from cover ▸ mem_univ y) with h | h
      · exact Opens.mem_iSup.mpr ⟨true, h⟩
      · exact Opens.mem_iSup.mpr ⟨false, h⟩
    have hb (i : Bool) : b.val ∈ D i := by
      cases i
      · exact b.property.2
      · exact b.property.1
    have pc (i j : Bool) : IsPathConnected ((D i : Set X) ∩ D j) := by
      cases i <;> cases j
      · simpa [D] using sv.isPathConnected
      · simpa [D, inter_comm V U] using sw.isPathConnected
      · exact sw.isPathConnected
      · simpa [D] using pu
    intro g; obtain ⟨w, rfl⟩ := vanKampen_surjective D hb hc (fun i j _ => pc i j) g
    let j : (i : Bool) → FundamentalGroup (D i) ⟨b.val, hb i⟩ →* FundamentalGroup X b.val :=
      fun i ↦ map (ContinuousMap.subtypeVal _) _
    change ∃ q, l q = Monoid.CoprodI.lift j w
    induction w using Monoid.CoprodI.induction_left with
    | one => exact ⟨1, (map_one _).trans (map_one _).symm⟩
    | @mul i c w ih =>
      obtain ⟨q, eq⟩ := ih
      rw [map_mul, Monoid.CoprodI.lift_of, ← eq]
      cases i
      · have : Subsingleton (FundamentalGroup (D false) ⟨b.val, hb false⟩) :=
          inferInstanceAs (Subsingleton (FundamentalGroup V _))
        rw [Subsingleton.elim c 1, map_one]; exact ⟨q, (one_mul _).symm⟩
      · let a : FundamentalGroup U (inclusionInterLeft U V b) := c
        exact ⟨a * q, map_mul l a q⟩

/-- **Adjoining a simply connected open set without changing the fundamental group.**
Suppose two open sets $U,V$ cover a space. If $U$ is path-connected and both $V$ and
$U\cap V$ are simply connected, inclusion induces an isomorphism on fundamental
groups at every point of $U$, whether or not that point belongs to $V$.

Source: Derived here from A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Theorem 1.20, pp. 43–44, for the puncture questions posed as an
exercise in §1.2, Exercises 3 and 6, p. 53. -/
theorem two_open (U V : Set X) (ou : IsOpen U) (ov : IsOpen V) (cover : U ∪ V = univ)
    (pu : IsPathConnected U) (sv : IsSimplyConnected V) (sw : IsSimplyConnected (U ∩ V))
    (x : U) : Bijective (map (ContinuousMap.subtypeVal U) x) := by
  obtain ⟨b, hb⟩ := sw.nonempty
  have := isPathConnected_iff_pathConnectedSpace.mp pu
  exact changeBase _ (PathConnectedSpace.somePath _ x)
    (twoAtOverlap U V ou ov cover pu sv sw ⟨b, hb⟩)

private lemma sc_preimage {S A : Set X} (h : A ⊆ S) (sc : IsSimplyConnected A) :
    IsSimplyConnected ((Subtype.val : S → X) ⁻¹' A) := by
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  rwa [Subtype.image_preimage_val, inter_eq_right.mpr h]

private lemma remove (A B : Set X) (oa : IsOpen A) (ob : IsOpen B) (pa : IsPathConnected A)
    (sb : IsSimplyConnected B) (si : IsSimplyConnected (A ∩ B)) (su : IsSimplyConnected (A ∪ B)) :
    IsSimplyConnected A := by
  let Y := ↥(A ∪ B)
  let P : Set Y := Subtype.val ⁻¹' A
  let Q : Set Y := Subtype.val ⁻¹' B
  have pc := pa.preimage_coe (subset_union_left : A ⊆ A ∪ B)
  have cv : P ∪ Q = univ := eq_univ_of_forall fun x ↦ x.property
  have z := two_open P Q (oa.preimage continuous_subtype_val) (ob.preimage continuous_subtype_val)
    cv pc (sc_preimage subset_union_right sb)
    (sc_preimage (inter_subset_left.trans subset_union_left) si)
  have : SimplyConnectedSpace Y := su
  have sp : IsSimplyConnected P := by
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨isPathConnected_iff_pathConnectedSpace.mp pc, fun x p ↦ ?_⟩
    let f := map (ContinuousMap.subtypeVal P) x
    have h := (z x).injective (Subsingleton.elim (f (fromPath (.mk p))) (f 1))
    exact Path.Homotopic.Quotient.eq.mp (congrArg toPath h)
  have h := Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr sp
  change IsSimplyConnected ((Subtype.val : ↥(A ∪ B) → X) '' (Subtype.val ⁻¹' A)) at h
  rwa [Subtype.image_preimage_val, inter_eq_right.mpr subset_union_left] at h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def chart (c : E) (r : ℝ) : E → E := OpenPartialHomeomorph.univBall c r
private lemma chart_embed (c : E) (r : ℝ) : Topology.IsEmbedding (chart c r) := by
  let e := OpenPartialHomeomorph.univBall (E := E) c r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source c r
  let f := (Homeomorph.Set.univ E).symm.trans ((Homeomorph.setCongr hs.symm).trans
    e.toHomeomorphSourceTarget)
  exact Topology.IsEmbedding.subtypeVal.comp f.isEmbedding
private lemma chart_range (c : E) {r : ℝ} (hr : 0 < r) : range (chart c r) = ball c r := by
  let e := OpenPartialHomeomorph.univBall (E := E) c r
  have eq := e.image_source_eq_target
  simpa [e, OpenPartialHomeomorph.univBall_target c hr, chart] using eq

private lemma single_ball (dim : 2 < Module.rank ℝ E) (x : E) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (ball x r \ {x}) := by
  have := simplyConnectedSpace_sphere dim
  have := (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  have sc : IsSimplyConnected ({0}ᶜ : Set E) :=
    (homeomorphUnitSphereProd E).toHomotopyEquiv.simplyConnectedSpace
  have h := (chart_embed x r).isSimplyConnected_image.mpr sc
  rwa [image_compl_eq_range_sdiff_image (chart_embed x r).injective, image_singleton,
    chart_range x hr,
    show chart x r 0 = x from OpenPartialHomeomorph.univBall_apply_zero x r] at h

/-- **Finite punctures in Euclidean space preserve simple connectivity.** Removing a finite
set from a real inner product space of dimension at least three leaves a simply connected
space. The points may be anywhere; the finite set may be empty.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 3, p. 53, for Euclidean space. The arbitrary-rank inner product
space version is derived here using Theorem 1.20, pp. 43–44. -/
theorem finite_complement (dim : 2 < Module.rank ℝ E) {S : Set E} (hS : S.Finite) :
    IsSimplyConnected Sᶜ := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    rw [compl_empty]; exact (Homeomorph.Set.univ E).toHomotopyEquiv.simplyConnectedSpace
  | @insert x S hx hS ih =>
    obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl x hx
    let A := (insert x S)ᶜ
    have pc : IsPathConnected A := (hS.insert x).countable.isPathConnected_compl_of_one_lt_rank
      (Cardinal.one_lt_two.trans dim)
    have cv : A ∪ ball x r = Sᶜ := by
      ext y; constructor
      · rintro (ha | hb)
        · exact fun hy ↦ ha (Or.inr hy)
        · exact sub hb
      · intro hy; by_cases h : y = x
        · exact Or.inr (h ▸ mem_ball_self hr)
        · exact Or.inl (fun hi ↦ hi.elim h hy)
    have e : A ∩ ball x r = ball x r \ {x} := by
      ext y; constructor
      · rintro ⟨ha, hb⟩; exact ⟨hb, fun hy ↦ ha (Or.inl hy)⟩
      · rintro ⟨hb, ne⟩; exact ⟨fun hi ↦ hi.elim ne (sub hb), hb⟩
    have := Metric.contractibleSpace_ball (x := x) hr
    exact remove A (ball x r) (hS.insert x).isClosed.isOpen_compl isOpen_ball pc
      (inferInstanceAs (SimplyConnectedSpace (ball x r))) (e ▸ single_ball dim x hr) (cv ▸ ih)

/-- **A ball punctured at finitely many points is simply connected.** In a real inner
product space of dimension at least three, a positive-radius open ball remains simply
connected when the deleted set meets that ball in finitely many points. No restriction
is imposed on points outside it.

Source: Derived here from the Euclidean finite complement problem posed as an exercise
in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.2, Exercise 3, p. 53. -/
theorem ball_finite (dim : 2 < Module.rank ℝ E) (S : Set E) (x : E) {r : ℝ} (hr : 0 < r)
    (finite : (S ∩ ball x r).Finite) : IsSimplyConnected (ball x r \ S) := by
  let f := chart x r
  have eq : f ⁻¹' (S ∩ ball x r) = f ⁻¹' S := by
    ext y; exact and_iff_left ((chart_range x hr) ▸ mem_range_self y)
  have hf : (f ⁻¹' S).Finite := eq ▸ finite.preimage (chart_embed x r).injective.injOn
  have sc := (chart_embed x r).isSimplyConnected_image.mpr (finite_complement dim hf)
  rwa [image_compl_preimage, chart_range x hr] at sc

omit [InnerProductSpace ℝ E] in
private lemma on_compact {S : Set E} (closed : IsClosed S) (disc : IsDiscrete S) {K : Set E}
    (h : IsCompact K) : (S ∩ K).Finite :=
  (h.inter_left closed).finite (disc.mono inter_subset_left)

/-- **Loops avoiding closed discrete punctures fill in the same ball.** Let a loop in
finite-dimensional real Euclidean space of dimension at least three avoid a closed
discrete set. If it lies in a positive-radius open ball, it contracts relative to its
basepoint inside that very ball while still avoiding the deleted set.

Source: Derived here for the closed discrete complement problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.2, Exercise 6, p. 53. -/
theorem filling_in_ball [ProperSpace E] (dim : 2 < Module.rank ℝ E) {S : Set E}
    (closed : IsClosed S) (disc : IsDiscrete S) (c : E) {r : ℝ} (hr : 0 < r) {x : E}
    (p : Path x x) (hp : ∀ t, p t ∈ ball c r \ S) :
    ∃ H : p.Homotopy (.refl x), ∀ z, H z ∈ ball c r \ S := by
  have fin := (on_compact closed disc (isCompact_closedBall c r)).subset
    (inter_subset_inter_right S ball_subset_closedBall)
  exact (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (ball_finite dim S c hr fin)).2 x p hp

/-- **The complement of a closed discrete subset of Euclidean space is simply connected.**
In dimension at least three the complement is path-connected and every loop contracts
with its basepoint fixed. The deleted set need not be finite, bounded or uniformly separated.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 6, p. 53; Exercise 3 on the same page treats finite sets. -/
theorem closed_discrete_complement [FiniteDimensional ℝ E] (dim : 2 < Module.rank ℝ E)
    {S : Set E} (closed : IsClosed S) (disc : IsDiscrete S) : IsSimplyConnected Sᶜ := by
  have count : S.Countable := IsLindelof.of_coe.countable_of_isDiscrete disc
  refine isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr
    ⟨count.isPathConnected_compl_of_one_lt_rank (Cardinal.one_lt_two.trans dim), ?_⟩
  intro x p hp
  obtain ⟨r, hr, sub⟩ := (isCompact_range p.continuous).isBounded.subset_ball_lt 0 x
  obtain ⟨F, hF⟩ := filling_in_ball dim closed disc x hr p (fun t ↦ ⟨sub (mem_range_self t), hp t⟩)
  exact ⟨F, fun z ↦ (hF z).2⟩

/-- **Punctures that accumulate only at the boundary of an open ball.** Let $B$ be a
positive-radius open ball in Euclidean space of dimension at least three. If the points
to be removed form a closed discrete subset of $B$ in its subspace topology, their
complement in $B$ is simply connected. Infinitely many of them may approach a boundary point.

Source: Derived here by changing coordinates in the problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.2, Exercise 6, p. 53. -/
theorem ball_relative [FiniteDimensional ℝ E] (dim : 2 < Module.rank ℝ E) (S : Set E)
    (c : E) {r : ℝ} (hr : 0 < r)
    (closed : IsClosed ((Subtype.val : ball c r → E) ⁻¹' S))
    (disc : IsDiscrete ((Subtype.val : ball c r → E) ⁻¹' S)) :
    IsSimplyConnected (ball c r \ S) := by
  let f := chart c r
  let g (y : E) : ball c r := ⟨f y, (chart_range c hr) ▸ mem_range_self y⟩
  have cg : Continuous g := (chart_embed c r).continuous.subtype_mk _
  have ig : Injective g := fun _ _ e ↦ (chart_embed c r).injective (congrArg Subtype.val e)
  have sc := closed_discrete_complement dim (closed.preimage cg) (disc.preimage cg.continuousOn ig)
  have h := (chart_embed c r).isSimplyConnected_image.mpr sc
  change IsSimplyConnected (f '' (f ⁻¹' S)ᶜ) at h
  rwa [image_compl_preimage, chart_range c hr] at h

end DiscretePunctures
