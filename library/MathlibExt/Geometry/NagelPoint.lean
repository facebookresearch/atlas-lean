/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Incenter.Touchpoint
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import MathlibExt.Geometry.Affine.CevaConverse
import MathlibExt.Geometry.Euclidean.IncircleTangentLengths
import MathlibExt.Geometry.ExcircleTangentLengths
import MathlibExt.Geometry.IncircleTouchChordMedian

/-!
# The Nagel point and the Nagel line

The three lines from the vertices of a nondegenerate triangle in a two-dimensional real
Euclidean affine space to the points where the excircles touch the opposite sides meet at a
common point `N`, the Nagel point, in the strict interior of the triangle.

With side lengths `a`, `b`, `c` and semiperimeter `s`, the excircle tangent lengths place each
touchpoint on its side line, and the affine combination of the vertices with weights
`(s - a) / s`, `(s - b) / s`, `(s - c) / s` lies on all three lines. The incenter `I` has
weights `a / (2 s)`, `b / (2 s)`, `c / (2 s)` and the centroid `G` has equal weights, so
`N - G = 2 (G - I)`: the three points lie on one line, the Nagel line.

## Main results

- `Affine.Triangle.nagel_point_exists`: the three lines from the vertices to the excircle
  touchpoints on the opposite sides pass through one point in the interior of the triangle.
- `Affine.Triangle.nagel_line`: the lines `AE_A` and `BE_B` meet exactly at the point `N`
  with weights `(s - a) / s`, `(s - b) / s`, `(s - c) / s`, which also lies on `CE_C`; with the
  incenter `I` and the centroid `G`, `N - G = 2 (G - I)`, and the three points coincide
  exactly for an equilateral triangle.

## References

* [K. S. Kedlaya, *Geometry Unbound* (Fact 7.4.2, p. 60)][kedlaya2006geometry]
  (not read; unverified).
* R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and the
  Circle* (1929), §291 b and §361, pp. 184 and 225 (not read; unverified).
* P. Yiu, *Introduction to the Geometry of the Triangle* (2013), §3.1.1, Example 2, and §3.2.2,
  pp. 25 and 30 (not read; unverified).
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators

namespace Affine.Triangle

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The touchpoint of the excircle opposite `t.points i` on the opposite side line, as the
point of that line with the parameter given by the side lengths. -/
private theorem touchpoint_singleton_eq_lineMap [Fact (Module.finrank ℝ V = 2)]
    (t : Triangle ℝ P) (i : Fin 3) :
    t.touchpoint {i} i = AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2))
      ((dist (t.points (i + 1)) (t.points (i + 2)) + dist (t.points (i + 2)) (t.points i) -
        dist (t.points i) (t.points (i + 1))) /
          (2 * dist (t.points (i + 1)) (t.points (i + 2)))) := by
  obtain ⟨hE, hBE, -⟩ := t.excircle_tangent_lengths i
  obtain ⟨r, hr, he⟩ := hE.mem_image_Ioo
  have hn : dist (t.points (i + 1)) (t.points (i + 2)) ≠ 0 :=
    dist_ne_zero.mpr (t.independent.injective.ne ((by decide : ∀ j : Fin 3, j + 1 ≠ j + 2) i))
  rw [← he, dist_left_lineMap, Real.norm_eq_abs, abs_of_pos hr.1] at hBE
  rw [← he]
  congr 1
  field_simp
  linarith

/-- With side lengths `a`, `b`, `c` and semiperimeter `s`, the weights `(s - a) / s`,
`(s - b) / s`, `(s - c) / s` have sum `1`. -/
private theorem sum_nagel_weights (t : Triangle ℝ P) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let s := (a + b + c) / 2
    ∑ j, ![(s - a) / s, (s - b) / s, (s - c) / s] j = 1 := by
  intro a b c s
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hs : s ≠ 0 := by positivity
  rw [Fin.sum_univ_three]
  change (s - a) / s + (s - b) / s + (s - c) / s = 1
  field_simp
  simp only [s]
  ring

/-- With side lengths `a`, `b`, `c` and semiperimeter `s`, the affine combination of the
vertices with weights `(s - a) / s`, `(s - b) / s`, `(s - c) / s` lies on the line from each
vertex to the touchpoint of the excircle opposite it. -/
private theorem nagel_mem_line [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) (i : Fin 3) :
    let a := dist (t.points 1) (t.points 2)
    let b := dist (t.points 2) (t.points 0)
    let c := dist (t.points 0) (t.points 1)
    let s := (a + b + c) / 2
    Finset.univ.affineCombination ℝ t.points ![(s - a) / s, (s - b) / s, (s - c) / s] ∈
      line[ℝ, t.points i, t.touchpoint {i} i] := by
  intro a b c s
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hs : s ≠ 0 := by positivity
  rw [touchpoint_singleton_eq_lineMap t i]
  apply affineCombination_mem_line_lineMap t _ _ i (sum_nagel_weights t)
  fin_cases i
  · change ((s - b) / s + (s - c) / s) * ((a + b - c) / (2 * a)) = (s - c) / s
    field_simp
    simp only [s]
    ring
  · change ((s - c) / s + (s - a) / s) * ((b + c - a) / (2 * b)) = (s - a) / s
    field_simp
    simp only [s]
    ring
  · change ((s - a) / s + (s - b) / s) * ((c + a - b) / (2 * c)) = (s - b) / s
    field_simp
    simp only [s]
    ring

/-- **The Nagel point.** Let $A$, $B$, $C$ be the vertices `t.points 0`, `t.points 1`,
`t.points 2` of a nondegenerate triangle in a two-dimensional real Euclidean affine space. The
excircle opposite $A$ is the circle tangent to the three side lines whose center lies on the
internal bisector of the angle at $A$ and on the other side of the line $BC$ from $A$; let it
touch the line $BC$ at $E_A$, and define the excircles opposite $B$ and $C$ and their touch
points $E_B$ on the line $CA$ and $E_C$ on the line $AB$ in the same way. Then the three lines
$AE_A$, $BE_B$ and $CE_C$ pass through one common point $N$, the Nagel point, and $N$ lies in
the interior of the triangle.

Here the singleton sign set `{i}` selects the exsphere opposite vertex `i`, the excircle
opposite `t.points i`, and `t.touchpoint {i} i` is its touchpoint on the side line opposite
`t.points i`. The interior `t.interior` is the set of affine combinations of the vertices with
all weights strictly between $0$ and $1$.

Source: [K. S. Kedlaya, *Geometry Unbound* (Fact 7.4.2, p. 60)][kedlaya2006geometry]
(not read; unverified).

Source: R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and
the Circle* (1929), §291 b and §361, pp. 184 and 225 (not read; unverified).

Source: P. Yiu, *Introduction to the Geometry of the Triangle* (2013), §3.2.2, p. 30
(not read; unverified).

Source: [Wikipedia, *Nagel point* (revision 1338623414)][wikipedia-nagel-point-1338623414]
(not read; unverified).

Source: [Wikipedia, *Incircle and excircles* (revision 1373073045, section on the Nagel triangle
and point)][wikipedia-incircle-and-excircles-1373073045] (not read; unverified). -/
public theorem nagel_point_exists [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) :
    ∃ N : P, (∀ i : Fin 3, N ∈ line[ℝ, t.points i, t.touchpoint {i} i]) ∧ N ∈ t.interior := by
  refine ⟨_, nagel_mem_line t, ?_⟩
  rw [Simplex.affineCombination_mem_interior_iff (sum_nagel_weights t)]
  obtain ⟨-, -, -, -, -, -, -, -, -, hsa, hsb, hsc⟩ := t.incircle_tangent_lengths
  set a := dist (t.points 1) (t.points 2)
  set b := dist (t.points 2) (t.points 0)
  set c := dist (t.points 0) (t.points 1)
  set s := (a + b + c) / 2
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hs : 0 < s := by positivity
  have hw (x : ℝ) (hsx : 0 < s - x) (hx : 0 < x) : (s - x) / s ∈ Set.Ioo 0 1 :=
    ⟨div_pos hsx hs, (div_lt_one hs).mpr (by linarith)⟩
  intro i
  fin_cases i
  · exact hw a hsa ha
  · exact hw b hsb hb
  · exact hw c hsc hc

/-- **The Nagel line.** Let $A$, $B$, $C$ be the vertices `t.points 0`, `t.points 1`,
`t.points 2` of a nondegenerate triangle in a two-dimensional real Euclidean affine space, with
side lengths $a = |BC|$, $b = |CA|$, $c = |AB|$ and semiperimeter $s = (a + b + c)/2$. For
each vertex, let the excircle opposite it touch the opposite side at $E_A$, $E_B$, $E_C$
respectively; the excircle opposite $A$ is the circle tangent to the three side lines whose
center lies on the internal bisector of the angle at $A$ and on the other side of the line $BC$
from $A$, and similarly for $B$ and $C$. Let $I$ be the incenter, the center of the circle
tangent to the three side lines that lies in the interior of the triangle, and let
$G = (A + B + C)/3$ be the centroid. Then the lines $AE_A$ and $BE_B$ meet in exactly one
point $N$, and
$$N = \frac{(s - a) A + (s - b) B + (s - c) C}{s}, \qquad I = \frac{a A + b B + c C}{2 s},$$
so $N$ also lies on the line $CE_C$, and $N - G = 2 (G - I)$. So $I$, $G$ and $N$ lie on one
line, the Nagel line, with $G$ on the segment $IN$ and $|GN| = 2 |IG|$. The three points
coincide exactly when $I = G$, which happens exactly for an equilateral triangle, $a = b = c$;
otherwise they are pairwise distinct.

Here the combinations of points are affine combinations of the vertices, and $N - G$ and
$G - I$ are vectors. The singleton sign set `{i}` selects the exsphere opposite vertex `i`,
the excircle opposite `t.points i`, and `t.touchpoint {i} i` is its touchpoint on the side
line opposite `t.points i`; `t.incenter` is the center of the insphere, the incircle.

Source: R. A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle and
the Circle* (1929), §361, p. 225 (not read; unverified).

Source: P. Yiu, *Introduction to the Geometry of the Triangle* (2013), §3.1.1, Example 2, and
§3.2.2, pp. 25 and 30 (not read; unverified).

Source: [Wikipedia, *Nagel point* (revision 1338623414, sections on the relation to other
triangle centers and on barycentric coordinates)][wikipedia-nagel-point-1338623414]
(not read; unverified).

Source: [Wikipedia, *Incircle and excircles* (revision 1373073045, section on barycentric
coordinates of the incenter)][wikipedia-incircle-and-excircles-1373073045]
(not read; unverified). -/
public theorem nagel_line [Fact (Module.finrank ℝ V = 2)] (t : Triangle ℝ P) :
    let A := t.points 0
    let B := t.points 1
    let C := t.points 2
    let E_A := t.touchpoint {0} 0
    let E_B := t.touchpoint {1} 1
    let E_C := t.touchpoint {2} 2
    let a := dist B C
    let b := dist C A
    let c := dist A B
    let s := (a + b + c) / 2
    let N := Finset.univ.affineCombination ℝ t.points ![(s - a) / s, (s - b) / s, (s - c) / s]
    let I := t.incenter
    let G := Finset.univ.centroid ℝ t.points
    (line[ℝ, A, E_A] : Set P) ∩ line[ℝ, B, E_B] = {N} ∧
      I = Finset.univ.affineCombination ℝ t.points ![a / (2 * s), b / (2 * s), c / (2 * s)] ∧
      N ∈ line[ℝ, C, E_C] ∧
      N -ᵥ G = (2 : ℝ) • (G -ᵥ I) ∧
      Collinear ℝ {I, G, N} ∧
      Wbtw ℝ I G N ∧
      dist G N = 2 * dist I G ∧
      (I = G ∧ G = N ↔ I = G) ∧
      (I = G ↔ a = b ∧ b = c) ∧
      (I ≠ G → I ≠ N ∧ G ≠ N) := by
  intro A B C E_A E_B E_C a b c s N I G
  obtain ⟨-, -, -, -, -, -, -, -, -, hsa, hsb, hsc⟩ := t.incircle_tangent_lengths
  change 0 < s - a at hsa
  change 0 < s - b at hsb
  change 0 < s - c at hsc
  have ha : 0 < a := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < b := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < c := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hs : 0 < s := by positivity
  have habc : a + b + c ≠ 0 := by positivity
  have hsumN : ∑ j, ![(s - a) / s, (s - b) / s, (s - c) / s] j = 1 := sum_nagel_weights t
  have hNA : N ∈ line[ℝ, A, E_A] := nagel_mem_line t 0
  have hNB : N ∈ line[ℝ, B, E_B] := nagel_mem_line t 1
  have hNC : N ∈ line[ℝ, C, E_C] := nagel_mem_line t 2
  -- The incenter and the centroid as affine combinations of the vertices.
  have hs0 : s ≠ 0 := hs.ne'
  have hI : I = Finset.univ.affineCombination ℝ t.points
      ![a / (2 * s), b / (2 * s), c / (2 * s)] := by
    have h2s : 2 * s = a + b + c := by
      simp only [s]
      ring
    change t.incenter = _
    rw [t.incenter_eq_affineCombination, excenterWeights_empty_eq t, h2s]
  have hsumI : ∑ j, ![a / (2 * s), b / (2 * s), c / (2 * s)] j = 1 := by
    rw [Fin.sum_univ_three]
    change a / (2 * s) + b / (2 * s) + c / (2 * s) = 1
    field_simp
    simp only [s]
    ring
  have hG : G = Finset.univ.affineCombination ℝ t.points ![1 / 3, 1 / 3, 1 / 3] := by
    change Finset.univ.centroid ℝ t.points = _
    rw [Finset.centroid_def]
    congr 1
    funext j
    fin_cases j <;> simp [Finset.centroidWeights_apply]
  have hsumG : ∑ j, ![(1 : ℝ) / 3, 1 / 3, 1 / 3] j = 1 := by
    rw [Fin.sum_univ_three]
    change (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1
    norm_num
  have hNG : N -ᵥ G = (2 : ℝ) • (G -ᵥ I) := by
    rw [hG, hI]
    change Finset.univ.affineCombination ℝ t.points ![(s - a) / s, (s - b) / s, (s - c) / s] -ᵥ
      _ = _
    rw [Finset.affineCombination_vsub, Finset.affineCombination_vsub, ← map_smul]
    congr 1
    funext j
    fin_cases j <;> simp <;> field_simp <;> ring
  -- The lines `AE_A` and `BE_B` meet only at `N`.
  have hEA : E_A = AffineMap.lineMap B C ((a + b - c) / (2 * a)) :=
    touchpoint_singleton_eq_lineMap t 0
  have hEB : E_B = AffineMap.lineMap C A ((b + c - a) / (2 * b)) :=
    touchpoint_singleton_eq_lineMap t 1
  have huniq (X : P) (hXA : X ∈ line[ℝ, A, E_A]) (hXB : X ∈ line[ℝ, B, E_B]) : X = N := by
    obtain ⟨α, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hXA
    obtain ⟨β, hβ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hXB
    set r₀ := (a + b - c) / (2 * a) with hr₀
    set r₁ := (b + c - a) / (2 * b) with hr₁
    have hsum₁ : ∑ j, ![1 - α, α * (1 - r₀), α * r₀] j = 1 := by
      rw [Fin.sum_univ_three]
      change 1 - α + α * (1 - r₀) + α * r₀ = 1
      ring
    have hsum₂ : ∑ j, ![β * r₁, 1 - β, β * (1 - r₁)] j = 1 := by
      rw [Fin.sum_univ_three]
      change β * r₁ + (1 - β) + β * (1 - r₁) = 1
      ring
    have h₁ : AffineMap.lineMap A E_A α =
        Finset.univ.affineCombination ℝ t.points ![1 - α, α * (1 - r₀), α * r₀] := by
      apply vsub_left_injective A
      dsimp only
      rw [← Finset.sum_smul_vsub_const_eq_affineCombination_vsub Finset.univ _ t.points A hsum₁,
        Fin.sum_univ_three, AffineMap.lineMap_vsub_left, hEA, AffineMap.lineMap_vsub,
        AffineMap.lineMap_apply_module]
      change _ = (1 - α) • (A -ᵥ A) + (α * (1 - r₀)) • (B -ᵥ A) + (α * r₀) • (C -ᵥ A)
      rw [vsub_self]
      module
    have h₂ : AffineMap.lineMap B E_B β =
        Finset.univ.affineCombination ℝ t.points ![β * r₁, 1 - β, β * (1 - r₁)] := by
      apply vsub_left_injective A
      dsimp only
      rw [← Finset.sum_smul_vsub_const_eq_affineCombination_vsub Finset.univ _ t.points A hsum₂,
        Fin.sum_univ_three, AffineMap.lineMap_vsub, hEB, AffineMap.lineMap_vsub, vsub_self,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      change (1 - β) • (B -ᵥ A) + β • ((1 - r₁) • (C -ᵥ A) + r₁ • 0) =
        (β * r₁) • 0 + (1 - β) • (B -ᵥ A) + (β * (1 - r₁)) • (C -ᵥ A)
      module
    have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ t.points).mp
      t.independent _ _ hsum₁ hsum₂ (h₁.symm.trans (hβ.symm.trans h₂))
    have e₁ : α * (1 - r₀) = 1 - β := by simpa using congrFun hw 1
    have e₂ : α * r₀ = β * (1 - r₁) := by simpa using congrFun hw 2
    have hr₀' : r₀ * (2 * a) = a + b - c := by
      rw [hr₀]
      field_simp
    have hr₁' : r₁ * (2 * b) = b + c - a := by
      rw [hr₁]
      field_simp
    have hab : a + b - c ≠ 0 := by
      simp only [s] at hsc
      linarith
    have h₃ : (a + b - c) * (α * b - β * a) = 0 := by
      linear_combination (-(α * b)) * hr₀' + (2 * a * b) * e₂ + (-(β * a)) * hr₁'
    have h₄ : α * b - β * a = 0 := (mul_eq_zero.mp h₃).resolve_left hab
    have h₅ : b * (α * (a + b + c) - 2 * a) = 0 := by
      linear_combination (2 * a * b) * e₁ + (α * b) * hr₀' + (2 * b) * h₄
    have hα : α = 2 * a / (a + b + c) := by
      have h₆ := (mul_eq_zero.mp h₅).resolve_left hb.ne'
      field_simp
      linarith
    rw [h₁]
    change _ = Finset.univ.affineCombination ℝ t.points
      ![(s - a) / s, (s - b) / s, (s - c) / s]
    congr 1
    funext j
    fin_cases j <;> simp [hα, hr₀, s] <;> field_simp <;> ring
  -- The centroid divides the segment from the incenter to the Nagel point.
  have hNI : N -ᵥ I = (3 : ℝ) • (G -ᵥ I) := by
    rw [← vsub_add_vsub_cancel N G I, hNG]
    module
  have hW : Wbtw ℝ I G N := by
    refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [AffineMap.lineMap_apply, hNI, smul_smul]
    norm_num
  have hd : dist G N = 2 * dist I G := by
    rw [dist_comm G N, dist_eq_norm_vsub V N G, hNG, norm_smul, dist_comm I G,
      dist_eq_norm_vsub V G I, Real.norm_two]
  have hcoin (h : I = G) : G = N := by
    have h0 : N -ᵥ G = 0 := by rw [hNG, h, vsub_self, smul_zero]
    exact (vsub_eq_zero_iff_eq.mp h0).symm
  have hIG : I = G ↔ a = b ∧ b = c := by
    rw [hI, hG]
    constructor
    · intro h
      have hw := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ t.points).mp
        t.independent _ _ hsumI hsumG h
      have h0 : a / (2 * s) = 1 / 3 := by simpa using congrFun hw 0
      have h1 : b / (2 * s) = 1 / 3 := by simpa using congrFun hw 1
      have h2 : c / (2 * s) = 1 / 3 := by simpa using congrFun hw 2
      field_simp at h0 h1 h2
      constructor <;> linarith
    · rintro ⟨hab, hbc⟩
      congr 1
      funext j
      fin_cases j <;> simp [s, hab, hbc] <;> field_simp <;> ring
  have hdist (hne : I ≠ G) : I ≠ N ∧ G ≠ N := by
    refine ⟨fun hIN => hne ?_, fun hGN => hne ?_⟩
    · have hv : G -ᵥ I = -(N -ᵥ G) := by rw [hIN, neg_vsub_eq_vsub_rev]
      have h3 : (3 : ℝ) • (N -ᵥ G) = 0 := by
        have h := hNG
        rw [hv] at h
        calc (3 : ℝ) • (N -ᵥ G) = (N -ᵥ G) - (2 : ℝ) • -(N -ᵥ G) := by module
          _ = 0 := by rw [← h, sub_self]
      have hNG0 : N -ᵥ G = 0 := (smul_eq_zero.mp h3).resolve_left (by norm_num)
      rw [hIN]
      exact vsub_eq_zero_iff_eq.mp hNG0
    · have h0 : (2 : ℝ) • (G -ᵥ I) = 0 := by rw [← hNG, hGN, vsub_self]
      have h1 : G -ᵥ I = 0 := (smul_eq_zero.mp h0).resolve_left (by norm_num)
      exact (vsub_eq_zero_iff_eq.mp h1).symm
  exact ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hNA, hNB⟩, fun X hX => huniq X hX.1 hX.2⟩, hI,
    hNC, hNG, hW.collinear, hW, hd, ⟨fun h => h.1, fun h => ⟨h, hcoin h⟩⟩, hIG, hdist⟩

end Affine.Triangle
