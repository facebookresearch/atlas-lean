/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

/-!
# Normalized chords on the unit sphere of a real normed space

Two continuously varying, nowhere-antipodal endpoints determine a homotopy on the sphere.
It is stationary wherever the endpoints agree. The one-point source gives the ordinary chord
path, without an inner product or a dimension hypothesis.

## References

* A. Hatcher, *Algebraic Topology*, author’s online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.2, property (g), printed pp. 134–135.
-/

open NormedSpace
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology.SphereCoincidence

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]

local notation "S" => Metric.sphere (0 : E) 1

/-- **Normalizing a nowhere-zero continuous vector map.**
A nowhere-zero continuous map into a real normed space determines a continuous map into its
unit sphere by division by the norm.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of property (g), pp. 134–135, uses normalization of a
nonvanishing Euclidean chord. The construction for general real normed spaces is derived here. -/
@[expose] public def unitMap (v : C(X, E)) (h : ∀ x, v x ≠ 0) : C(X, S) where
  toFun x := ⟨NormedSpace.normalize (v x), mem_sphere_zero_iff_norm.mpr (norm_normalize (h x))⟩
  continuous_toFun := Continuous.subtype_mk
    ((v.continuous.norm.inv₀ fun x ↦ norm_ne_zero_iff.mpr (h x)).smul v.continuous) _

private def chord (f g : C(X, S)) : C(I × X, E) where
  toFun z := AffineMap.lineMap (f z.2 : E) (g z.2 : E) (z.1 : ℝ)
  continuous_toFun := by simp only [AffineMap.lineMap_apply_module]; fun_prop

private lemma chord_ne_zero (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) (z : I × X) :
    chord f g z ≠ 0 := by
  intro hz
  have hs := lineMap_mem_segment ℝ (f z.2 : E) (g z.2 : E) z.1.prop
  change chord f g z ∈ _ at hs
  rw [hz, mem_segment_iff_sameRay, zero_sub, sub_zero] at hs
  apply h z.2; apply Subtype.ext
  exact ((sameRay_iff_of_norm_eq (by rw [norm_neg, norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere])).mp hs).symm

/-- **A chord between nonantipodal unit vectors misses the origin.**
In a real normed space, no point of the straight segment between two unit vectors lies at the
origin unless the two vectors are negatives of one another.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of property (g), pp. 134–135, for Euclidean chords. The
same assertion without an inner product is derived here. -/
public theorem segment_ne_zero {p q : S} (h : (q : E) ≠ -(p : E)) (t : I) :
    (1 - (t : ℝ)) • (p : E) + (t : ℝ) • (q : E) ≠ 0 := by
  simpa only [chord, ContinuousMap.coe_mk, ContinuousMap.const_apply,
    AffineMap.lineMap_apply_module] using
    chord_ne_zero (ContinuousMap.const PUnit.{1} p) (ContinuousMap.const PUnit.{1} q)
      (fun _ he ↦ h (congrArg Subtype.val he)) (t, PUnit.unit)

/-- **A homotopy between sphere-valued maps that are nowhere antipodal.**
Let $f,g:X\to S(E)$ be continuous maps to the unit sphere in a real normed vector space. If
$g(x)\ne-f(x)$ for every $x$, normalizing the segments from $f(x)$ to $g(x)$ gives a continuous
homotopy from $f$ to $g$, stationary wherever the two maps agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of degree property (g), pp. 134–135, for the normalized
segment homotopy to the antipodal map. The two-map relative version for normed spaces is derived
here. -/
public def chordHomotopyRel (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) :
    f.HomotopyRel g {x | f x = g x} where
  toContinuousMap := unitMap (chord f g) (chord_ne_zero f g h)
  map_zero_left x := by
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (0 : ℝ)) = _
    simp [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (f x))]
  map_one_left x := by
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (1 : ℝ)) = _
    simp [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere (g x))]
  prop' t x hx := by
    change f x = g x at hx
    apply Subtype.ext
    change NormedSpace.normalize (AffineMap.lineMap (f x : E) (g x : E) (t : ℝ)) = (f x : E)
    rw [← hx, AffineMap.lineMap_same_apply,
      normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere _)]

/-- **Coordinates along the relative sphere homotopy.**
At time $t$ and point $x$, the sphere homotopy for nowhere-antipodal $f,g$ has ambient value
$((1-t)f(x)+tg(x))/\lVert(1-t)f(x)+tg(x)\rVert$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=143),
author's online edition, §2.2, proof of property (g), pp. 134–135. The formula there has the
antipodal map as its second endpoint; the two-map formula is derived here. -/
public theorem chordHomotopyRel_apply (f g : C(X, S)) (h : ∀ x, g x ≠ -f x) (t : I) (x : X) :
    ((chordHomotopyRel f g h (t, x) : S) : E) =
      NormedSpace.normalize ((1 - (t : ℝ)) • (f x : E) + (t : ℝ) • (g x : E)) := by
  change NormedSpace.normalize (AffineMap.lineMap _ _ _) = _
  rw [AffineMap.lineMap_apply_module]

end AlgebraicTopology.SphereCoincidence

end
