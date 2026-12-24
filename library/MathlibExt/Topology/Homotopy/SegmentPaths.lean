/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Subpath
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Finite concatenations of straight segments in a subspace

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §1.1, Exercise 4, printed p. 38.
-/

public noncomputable section

open Set
open scoped unitInterval

namespace Path

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E}

/-- **Paths built from finitely many affinely parametrized segments in a subspace.**
For a subset $S$ of a real topological vector space, take the paths in $S$ given by
straight affine interpolation and close under finite concatenation. Concatenation uses
one half of the parameter interval for each input; degenerate segments are allowed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, asks for representatives consisting of
finitely many constant-speed segments. This binary parametrization is specified here. -/
inductive SegmentGenerated : {a b : S} → Path a b → Prop
  | straight {a b : S} {p : Path a b}
      (h : ∀ t, (p t).val = Path.segment a.val b.val t) : SegmentGenerated p
  | join {a b c : S} {p : Path a b} {q : Path b c}
      (hp : SegmentGenerated p) (hq : SegmentGenerated q) : SegmentGenerated (p.trans q)

/-- **The straight path between two points of a subspace containing their segment.**
Let $a,b\in S$. If the closed segment from $a$ to $b$ is contained in $S$, affine
interpolation gives a path from $a$ to $b$ in the subspace topology on $S$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, uses constant-speed straight segments in
a subspace of Euclidean space. Here the segment is taken in a real topological vector space. -/
def segmentIn (a b : S) (h : segment ℝ a.val b.val ⊆ S) : Path a b where
  toFun t := ⟨Path.segment a.val b.val t, h (Path.range_segment a.val b.val ▸ mem_range_self t)⟩
  continuous_toFun := (Path.segment a.val b.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment a.val b.val).source
  target' := Subtype.ext (Path.segment a.val b.val).target

lemma segmentIn_apply (a b : S) (h) (t : I) :
    (segmentIn a b h t).val = Path.segment a.val b.val t := by rfl

lemma SegmentGenerated.segmentIn (a b : S) (h) : SegmentGenerated (Path.segmentIn a b h) :=
  .straight (fun _ => rfl)

lemma SegmentGenerated.refl (a : S) : SegmentGenerated (Path.refl a) :=
  .straight (fun t => by rw [Path.segment_same]; rfl)

lemma SegmentGenerated.pathCast {a b a' b' : S} {p : Path a b} (h : SegmentGenerated p)
    (ha : a' = a) (hb : b' = b) : SegmentGenerated (p.cast ha hb) := by
  subst a' b'; exact h

lemma SegmentGenerated.symm {a b : S} {p : Path a b} (h : SegmentGenerated p) :
    SegmentGenerated p.symm := by
  induction h with
  | straight h =>
    apply SegmentGenerated.straight; intro t
    rw [← Path.segment_symm]; exact h _
  | join _ _ hp hq => rw [Path.trans_symm]; exact hq.join hp

lemma SegmentGenerated.concat {n : ℕ} (v : Fin (n + 1) → S)
    (P : (i : Fin n) → Path (v i.castSucc) (v i.succ)) (h : ∀ i, SegmentGenerated (P i)) :
    SegmentGenerated (Path.concat v P) := by
  induction n with
  | zero => rw [Path.concat_zero]; exact .refl _
  | succ n ih =>
    rw [Path.concat_succ]; exact (ih _ _ (fun i => h i.castSucc)).join (h _)

/-- **Replacing a path in a star-shaped set by two straight segments through the center.**
Let $T\subseteq S$ be star-shaped about $c$ and let a path in $S$ have image contained in
$T$. It is homotopic with endpoints fixed in $S$ to the concatenation of the segment to
$c$ and the segment from $c$ to the endpoint. Both segments lie in $T$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, poses polygonal replacement under a local
star-shapedness hypothesis. The specified two-segment replacement is derived here. -/
theorem homotopic_via_starCenter {T : Set E} {c : E} (hT : StarConvex ℝ c T) (hTS : T ⊆ S)
    {a b : S} (p : Path a b) (hp : ∀ t, (p t).val ∈ T) :
    ∃ (hc : c ∈ S) (h₁ : segment ℝ a.val c ⊆ T) (h₂ : segment ℝ c b.val ⊆ T),
      p.Homotopic ((segmentIn a ⟨c, hc⟩ (h₁.trans hTS)).trans
        (segmentIn ⟨c, hc⟩ b (h₂.trans hTS))) := by
  have ha : a.val ∈ T := p.source ▸ hp 0
  have hb : b.val ∈ T := p.target ▸ hp 1
  have hc := hT.mem (show T.Nonempty from ⟨a, ha⟩)
  have h₁ : segment ℝ a.val c ⊆ T := segment_symm ℝ c a.val ▸ hT.segment_subset ha
  have h₂ := hT.segment_subset hb
  let u : Path (⟨a.val, ha⟩ : T) ⟨b.val, hb⟩ :=
    ⟨⟨fun t => ⟨(p t).val, hp t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : S => z.val) p.source),
      Subtype.ext (congrArg (fun z : S => z.val) p.target)⟩
  let v := (segmentIn (⟨a.val, ha⟩ : T) ⟨c, hc⟩ h₁).trans (segmentIn ⟨c, hc⟩ ⟨b.val, hb⟩ h₂)
  have := hT.contractibleSpace (show T.Nonempty from ⟨a, ha⟩)
  let incl : C(T, S) := ⟨Set.inclusion hTS, continuous_inclusion hTS⟩
  have h := (SimplyConnectedSpace.paths_homotopic u v).map incl
  refine ⟨hTS hc, h₁, h₂, ?_⟩
  change p.Homotopic (v.map incl.continuous) at h
  have mapSeg (x y : T) (hxy : segment ℝ x.val y.val ⊆ T) :
      (segmentIn x y hxy).map incl.continuous = segmentIn (incl x) (incl y) (hxy.trans hTS) := by
    ext t; rfl
  simpa only [v, Path.map_trans, mapSeg, incl, ContinuousMap.coe_mk, Set.inclusion] using h

/-- **Straightening a path inside a convex carrier to its endpoint chord.**
If a path in $S$ lies in a convex subset $T$ of $S$, its endpoints span a segment in $T$,
and the path is homotopic in $S$, relative to its endpoints, to that straight segment.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 4, p. 38, poses polygonal replacement. The
single-chord conclusion with a specified convex carrier is derived here. -/
theorem homotopic_chord_of_convex {T : Set E} (hc : Convex ℝ T) (hTS : T ⊆ S)
    {a b : S} (p : Path a b) (hp : ∀ t, (p t).val ∈ T) :
    ∃ h : segment ℝ a.val b.val ⊆ T, p.Homotopic (segmentIn a b (h.trans hTS)) := by
  have ha : a.val ∈ T := p.source ▸ hp 0
  obtain ⟨h, h₁, h₂, hom⟩ := homotopic_via_starCenter (hc.starConvex ha) hTS p hp
  have eq : segmentIn a ⟨a.val, h⟩ (h₁.trans hTS) = Path.refl a := by
    ext t; rw [segmentIn_apply, Path.segment_same]; rfl
  rw [eq] at hom; exact ⟨h₂, hom.trans ⟨Path.Homotopy.reflTrans _⟩⟩

end Path
