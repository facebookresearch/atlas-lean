/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# An affine polarity graph

The two incidence equations are symmetric in a pair of triples. An endomorphism whose square is
squaring rules out triangles and hexagons; quadrilaterals are excluded without this hypothesis.
-/

@[expose] public section
open SimpleGraph

namespace MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity

variable {K : Type*} [Field K] (θ : K →+* K)

/-- **Affine point coordinates.** A point over the field $K$ is an ordered triple of elements of
$K$. -/
abbrev Point (K : Type*) := K × K × K

-- Coordinate equations are symmetric after interchanging the points.
/-- **Affine polarity graph.** For a field endomorphism $t$, distinct triples $(a,b,c)$ and
$(d,e,f)$ are adjacent exactly when $b+f=a t(d)$ and $e+c=d t(a)$. -/
def graph : SimpleGraph (Point K) where
  Adj p q := p ≠ q ∧ p.2.1 + q.2.2 = p.1 * θ q.1 ∧ q.2.1 + p.2.2 = q.1 * θ p.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem first_ne {x y z : Point K} (hx : (graph θ).Adj x z) (hy : (graph θ).Adj y z)
    (hxy : x ≠ y) : x.1 ≠ y.1 := by
  intro he
  apply hxy
  exact Prod.ext he (Prod.ext
    (add_right_cancel (hx.2.1.trans ((congrArg (· * θ z.1) he).trans hy.2.1.symm)))
    (add_left_cancel (hx.2.2.trans ((congrArg (fun t => z.1 * θ t) he).trans hy.2.2.symm))))

private theorem differences (sq : ∀ u, θ (θ u) = u ^ 2) {x y z : Point K}
    (hx : (graph θ).Adj x z) (hy : (graph θ).Adj y z) :
    (x.2.1 - y.2.1 = (x.1 - y.1) * θ z.1) ∧
      (θ x.2.2 - θ y.2.2 = (x.1 ^ 2 - y.1 ^ 2) * θ z.1) := by
  constructor
  · linear_combination hx.2.1 - hy.2.1
  · have h₁ := congrArg θ hx.2.2
    have h₂ := congrArg θ hy.2.2
    simp only [map_add, map_mul, sq] at h₁ h₂
    linear_combination h₁ - h₂

private theorem no_alternating_six (sq : ∀ u, θ (θ u) = u ^ 2) {x y z r s t : Point K}
    (hxr : (graph θ).Adj x r) (hyr : (graph θ).Adj y r) (hys : (graph θ).Adj y s)
    (hzs : (graph θ).Adj z s) (hzt : (graph θ).Adj z t) (hxt : (graph θ).Adj x t)
    (hxy : x ≠ y) (hyz : y ≠ z) (hrs : r ≠ s) : False := by
  obtain ⟨l₁, q₁⟩ := differences θ sq hxr hyr
  obtain ⟨l₂, q₂⟩ := differences θ sq hys hzs
  obtain ⟨l₃, q₃⟩ := differences θ sq hzt hxt
  have hp : (x.1 - y.1) * (y.1 - z.1) * (θ r.1 - θ s.1) = 0 := by
    linear_combination (x.1 + z.1) * (l₁ + l₂ + l₃) - (q₁ + q₂ + q₃)
  refine mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (first_ne θ hxr hyr hxy))
    (sub_ne_zero.mpr (first_ne θ hys hzs hyz))) (sub_ne_zero.mpr ?_) hp
  exact fun he => first_ne θ hyr.symm hys.symm hrs (θ.injective he)

/-- **Hexagon exclusion.** If the square of the field endomorphism sends each $x$ to $x^2$, the
affine polarity graph contains no six-cycle. -/
theorem free_six (sq : ∀ u, θ (θ u) = u ^ 2) : (cycleGraph 6).Free (graph θ) := by
  rintro ⟨f⟩
  apply no_alternating_six θ sq (x := f 0) (y := f 2) (z := f 4)
    (r := f 1) (s := f 3) (t := f 5)
  all_goals first | exact f.toHom.map_rel' (by decide) | exact f.injective.ne (by decide)

/-- **Triangle exclusion.** If the square of the field endomorphism sends each $x$ to $x^2$, the
affine polarity graph contains no triangle. -/
theorem free_three (sq : ∀ u, θ (θ u) = u ^ 2) : (cycleGraph 3).Free (graph θ) := by
  rintro ⟨f⟩
  apply no_alternating_six θ sq (x := f 0) (y := f 1) (z := f 2)
    (r := f 2) (s := f 0) (t := f 1)
  all_goals first | exact f.toHom.map_rel' (by decide) | exact f.injective.ne (by decide)

/-- **Quadrilateral exclusion.** The affine polarity graph of any field endomorphism contains no
four-cycle. -/
theorem free_four : (cycleGraph 4).Free (graph θ) := by
  rintro ⟨f⟩
  have adj {i j : Fin 4} (h : (cycleGraph 4).Adj i j) : (graph θ).Adj (f i) (f j) :=
    f.toHom.map_rel' h
  have h₀₁ := adj (by decide : (cycleGraph 4).Adj 0 1)
  have h₂₁ := adj (by decide : (cycleGraph 4).Adj 2 1)
  have h₂₃ := adj (by decide : (cycleGraph 4).Adj 2 3)
  have h₀₃ := adj (by decide : (cycleGraph 4).Adj 0 3)
  have he : ((f 0).1 - (f 2).1) * (θ (f 1).1 - θ (f 3).1) = 0 := by
    linear_combination -h₀₁.2.1 + h₂₁.2.1 + h₀₃.2.1 - h₂₃.2.1
  exact mul_ne_zero (sub_ne_zero.mpr (first_ne θ h₀₁ h₂₁ (f.injective.ne (by decide))))
    (sub_ne_zero.mpr (θ.injective.ne
      (first_ne θ h₀₁.symm h₀₃.symm (f.injective.ne (by decide))))) he

end MathlibExt.GraphTheory.HexagonFreeCount.AffinePolarity
