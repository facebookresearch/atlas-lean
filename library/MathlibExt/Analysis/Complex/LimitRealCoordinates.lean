/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# A complex function limit in real coordinates

A limit of a complex function at a point of `ℂ` is the same as the two limits of its real and
imaginary parts, viewed as functions of the real coordinates `(x, y)` on the Euclidean plane,
with punctured neighbourhoods on both sides.

## Main results

* `Complex.tendsto_nhdsNE_iff_tendsto_re_im`: `f(z) → U + iV` as `z → a + ib`, `z ≠ a + ib`, if
  and only if `u(x, y) = Re f(x + iy) → U` and `v(x, y) = Im f(x + iy) → V` as
  `(x, y) → (a, b)`, `(x, y) ≠ (a, b)`, in main's Euclidean plane `Rn 2`.

## Implementation notes

The map `(x, y) ↦ x + iy` from `Rn 2 = EuclideanSpace ℝ (Fin 2)` to `ℂ` is the inverse of Mathlib's
`Complex.orthonormalBasisOneI.repr`, a linear isometry; as a homeomorphism it carries punctured
neighbourhoods to punctured neighbourhoods (`Homeomorph.map_punctured_nhds_eq`). A limit in `ℂ` is
the pair of limits of the real and imaginary parts, by continuity of `re`, `im` and `ofReal`.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (chapter 2) (not read;
  unverified)][poncecampuzano2019complex]
-/

open Filter Topology
open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

public section

namespace Complex

/-- **A complex function limit in real coordinates.** Let $a, b, U, V$ be real numbers and
$f : \mathbb{C} \to \mathbb{C}$, and write $f(x + iy) = u(x, y) + i v(x, y)$ with $u, v$
real-valued functions on the Euclidean plane. Then
$$\lim_{z \to a + ib} f(z) = U + iV \iff \lim_{(x, y) \to (a, b)} u(x, y) = U \text{ and }
\lim_{(x, y) \to (a, b)} v(x, y) = V,$$
where all three limits are taken over punctured neighbourhoods: of $a + ib$ in $\mathbb{C}$, and of
$(a, b)$ in the full Euclidean plane, not along the coordinate axes. Only the values of $f$ near
$a + ib$ matter, so $f$ may be any function defined on a punctured disc about $a + ib$, extended
arbitrarily.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 2, Limits, Theorem 2) (not read;
unverified)][poncecampuzano2019complex]. The proof is derived here. -/
theorem tendsto_nhdsNE_iff_tendsto_re_im {f : ℂ → ℂ} {a b U V : ℝ} :
    Tendsto f (𝓝[≠] ((a : ℂ) + b * I)) (𝓝 ((U : ℂ) + V * I)) ↔
      Tendsto (fun p : Rn 2 => (f ((p 0 : ℂ) + (p 1 : ℂ) * I)).re) (𝓝[≠] !₂[a, b]) (𝓝 U) ∧
      Tendsto (fun p : Rn 2 => (f ((p 0 : ℂ) + (p 1 : ℂ) * I)).im) (𝓝[≠] !₂[a, b]) (𝓝 V) := by
  -- The map `(x, y) ↦ x + iy` as a homeomorphism `Rn 2 ≃ₜ ℂ`.
  set φ : Rn 2 ≃ₜ ℂ := orthonormalBasisOneI.repr.symm.toHomeomorph with hφ
  have hφapp (p : Rn 2) : φ p = (p 0 : ℂ) + (p 1 : ℂ) * I :=
    orthonormalBasisOneI_repr_symm_apply p
  have hφ0 : φ !₂[a, b] = (a : ℂ) + b * I := by
    rw [hφapp]
    simp
  -- Transport the punctured limit at `a + ib` to `(a, b)`.
  have hmap : Tendsto f (𝓝[≠] ((a : ℂ) + b * I)) (𝓝 ((U : ℂ) + V * I)) ↔
      Tendsto (fun p : Rn 2 => f ((p 0 : ℂ) + (p 1 : ℂ) * I)) (𝓝[≠] !₂[a, b])
        (𝓝 ((U : ℂ) + V * I)) := by
    rw [← hφ0, ← φ.map_punctured_nhds_eq, tendsto_map'_iff]
    exact Iff.of_eq (congrArg (fun g => Tendsto g _ _) (funext fun p => congrArg f (hφapp p)))
  rw [hmap]
  set g : Rn 2 → ℂ := fun p => f ((p 0 : ℂ) + (p 1 : ℂ) * I) with hg
  constructor
  · intro h
    exact ⟨by simpa [Function.comp_def, g] using (continuous_re.tendsto _).comp h,
      by simpa [Function.comp_def, g] using (continuous_im.tendsto _).comp h⟩
  · rintro ⟨hu, hv⟩
    have h := ((continuous_ofReal.tendsto U).comp hu).add
      (((continuous_ofReal.tendsto V).comp hv).mul_const I)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply]
    exact re_add_im (g p)

end Complex
