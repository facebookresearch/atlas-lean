/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import MathlibExt.Analysis.LocallyConvex.SchauderTychonoff

/-!
# Schauder's fixed-point theorem for maps with relatively compact image

A continuous self-map of a nonempty closed convex subset of a Banach space has a
fixed point as soon as the closure of its image is compact. Only the image needs
to be relatively compact: the image need not be closed, and the domain need be
neither compact nor bounded.

## Main results

* `exists_fixedPoint`: Schauder's fixed-point theorem for maps with compact image closure.

## Proof strategy

Let `K` be the compact closure of the image and `D` its closed convex hull. The convex
hull of a totally bounded set is totally bounded (`TotallyBounded.convexHull`), so `D`
is compact in the complete ambient space; `D` is nonempty, convex and contained in `C`,
and `f` restricts to a continuous self-map of `D`. The Schauder–Tychonoff theorem
(`MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint`) gives a fixed point in `D`,
hence in `C`.

## References

* F. Paulin, *Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.27
and Exercise E.54, p. 136 (ENS 2008–09)
* S. Cobzaș, "Fixed point theorems in locally convex spaces—the Schauder mapping method",
*Fixed Point Theory and Applications* (2006), Article 57950, Theorem 2.3.
-/

namespace MathlibExt.Analysis.SchauderCompactImage

/-- **Schauder's fixed-point theorem for maps with compact image closure.** Let `C` be a
nonempty closed convex subset of a Banach space `E` over a field `𝕜` with `RCLike 𝕜`
(in particular, `ℝ` or `ℂ`), with convexity over `ℝ`. Let `f : E → E` map
`C` into itself and be continuous on `C`. If the closure `K = closure (f '' C)` of the
whole image in `E` is compact, then `f x = x` for some `x ∈ C`. The domain need be
neither compact nor bounded, and the image need not be closed.

Sources: F. Paulin, *Topologie, analyse et calcul différentiel*, §4.6, Theorem 4.27
and Exercise E.54, p. 136 (ENS 2008–09); S. Cobzaș, "Fixed point theorems in locally
convex spaces—the Schauder mapping method", *Fixed Point Theory and Applications*
(2006), Article 57950, Theorem 2.3. -/
public theorem exists_fixedPoint
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
    {C : Set E} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {f : E → E} (hmaps : Set.MapsTo f C C) (hcont : ContinuousOn f C)
    (hcompact : IsCompact (closure (f '' C))) :
    ∃ x ∈ C, f x = x := by
  obtain ⟨x0, hx0⟩ := hne
  have hmem0 : f x0 ∈ f '' C := ⟨x0, hx0, rfl⟩
  have himg_sub : f '' C ⊆ C := by
    rintro y ⟨x, hx, rfl⟩
    exact hmaps hx
  have hKC : closure (f '' C) ⊆ C := closure_minimal himg_sub hclosed
  have htb : TotallyBounded (convexHull ℝ (closure (f '' C))) :=
    hcompact.totallyBounded.convexHull
  have hD_compact : IsCompact (closure (convexHull ℝ (closure (f '' C)))) :=
    htb.closure.isCompact_of_isClosed isClosed_closure
  have hD_conv : Convex ℝ (closure (convexHull ℝ (closure (f '' C)))) :=
    (convex_convexHull ℝ (closure (f '' C))).closure
  have hD_ne : (closure (convexHull ℝ (closure (f '' C)))).Nonempty :=
    ⟨f x0, subset_closure (subset_convexHull ℝ (closure (f '' C)) (subset_closure hmem0))⟩
  have hDC : closure (convexHull ℝ (closure (f '' C))) ⊆ C :=
    closure_minimal (convexHull_min hKC hconv) hclosed
  have hcontD : ContinuousOn f (closure (convexHull ℝ (closure (f '' C)))) :=
    hcont.mono hDC
  have hmapsD : Set.MapsTo f (closure (convexHull ℝ (closure (f '' C))))
      (closure (convexHull ℝ (closure (f '' C)))) := by
    intro x hx
    exact subset_closure
      (subset_convexHull ℝ (closure (f '' C)) (subset_closure ⟨x, hDC hx, rfl⟩))
  have _hcompactSpace : CompactSpace (closure (convexHull ℝ (closure (f '' C)))) :=
    isCompact_iff_compactSpace.mp hD_compact
  have hcomp : ContinuousOn (f ∘ Subtype.val)
      (Set.univ : Set (closure (convexHull ℝ (closure (f '' C))))) :=
    hcontD.comp continuous_subtype_val.continuousOn (fun x _ => x.2)
  have hfc : Continuous (f ∘ (Subtype.val : closure (convexHull ℝ (closure (f '' C))) → E)) :=
    continuousOn_univ.mp hcomp
  have hf'_cont : Continuous (fun x : closure (convexHull ℝ (closure (f '' C))) =>
      (⟨f x, hmapsD x.2⟩ : closure (convexHull ℝ (closure (f '' C))))) :=
    Continuous.subtype_mk hfc (fun x => hmapsD x.2)
  obtain ⟨v, hv⟩ := MathlibExt.Analysis.SchauderTychonoff.exists_fixedPoint hD_ne hD_conv
    (fun x : closure (convexHull ℝ (closure (f '' C))) =>
      (⟨f x, hmapsD x.2⟩ : closure (convexHull ℝ (closure (f '' C))))) hf'_cont
  exact ⟨v, hDC v.2, congrArg Subtype.val hv⟩

end MathlibExt.Analysis.SchauderCompactImage
