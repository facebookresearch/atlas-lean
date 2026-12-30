/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.PointLineIncidences
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A grid attaining the Szemerédi–Trotter exponent
-/

namespace MathlibExt.Geometry

open GallaiTriangleLineArrangementErdosProblem209Wanted (IsLine)
open SzemerediTrotter.IncidenceAlgebra (Plane)
open Finset

namespace SharpIncidenceGrid

/-- The real affine line through $(0,b)$ and $(1,a+b)$, with its one-dimensional direction. -/
@[expose] public noncomputable def slopeInterceptLine (a b : ℝ) :
    {ℓ : AffineSubspace ℝ Plane // IsLine ℓ} :=
  ⟨line[ℝ, !₂[0, b], !₂[1, a + b]], by
    rw [IsLine, direction_affineSpan, vectorSpan_pair]
    apply finrank_span_singleton
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this⟩

/-- Membership in the affine line with slope $a$ and intercept $b$ is the equation
$y = ax + b$ in the two coordinates of the point. -/
public theorem mem_slopeInterceptLine {p : Plane} {a b : ℝ} :
    p ∈ (slopeInterceptLine a b).val ↔ p 1 = a * p 0 + b := by
  have eval (x : ℝ) :
      AffineMap.lineMap (!₂[0, b] : Plane) !₂[1, a + b] x = !₂[x, a * x + b] := by
    ext i
    fin_cases i <;> simp [AffineMap.lineMap_apply_module]
    ring
  rw [slopeInterceptLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rw [eval]
    simp
  · intro h
    refine ⟨p 0, ?_⟩
    rw [eval]
    ext i
    fin_cases i <;> simp [h]

private theorem line_injective :
    Function.Injective (fun u : ℕ × ℕ => slopeInterceptLine u.1 u.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ e
  change slopeInterceptLine a b = slopeInterceptLine c d at e
  have h (x : ℝ) : (a : ℝ) * x + b = c * x + d := by
    have hmem : (!₂[x, a * x + b] : Plane) ∈ (slopeInterceptLine c d).val := by
      rw [← e, mem_slopeInterceptLine]
      simp
    simpa using mem_slopeInterceptLine.mp hmem
  have hb : b = d := by simpa using h 0
  exact Prod.ext (by simpa [hb] using h 1) hb

open Classical in
/-- The points of the integer rectangle $[s] × [2s^2]$ in the real plane,
where $[k]$ consists of the integers from $1$ through $k$.

Source: [Zeev Dvir, *Incidence Theorems and Their Applications* (v2, §2.1, grid construction
following Theorem 2.1.1, p. 9)][dvir2012incidence] (not read; unverified) -/
@[expose] public noncomputable def points (s : ℕ) : Finset Plane :=
  (Icc 1 s ×ˢ Icc 1 (2 * s ^ 2)).image fun p : ℕ × ℕ => !₂[(p.1 : ℝ), (p.2 : ℝ)]

open Classical in
/-- The affine lines $y = ax + b$ with integer slope $1 ≤ a ≤ s$ and integer
intercept $1 ≤ b ≤ s^2$.

Source: [Zeev Dvir, *Incidence Theorems and Their Applications* (v2, §2.1, grid construction
following Theorem 2.1.1, p. 9)][dvir2012incidence] (not read; unverified) -/
@[expose] public noncomputable def lines (s : ℕ) :
    Finset {ℓ : AffineSubspace ℝ Plane // IsLine ℓ} :=
  (Icc 1 s ×ˢ Icc 1 (s ^ 2)).image fun u : ℕ × ℕ => slopeInterceptLine u.1 u.2

private theorem point_injective :
    Function.Injective (fun p : ℕ × ℕ => (!₂[(p.1 : ℝ), (p.2 : ℝ)] : Plane)) := by
  intro p q h
  exact Prod.ext (Nat.cast_injective (R := ℝ) (congrArg (fun v : Plane => v 0) h))
    (Nat.cast_injective (R := ℝ) (congrArg (fun v : Plane => v 1) h))

-- The abscissa and the two line parameters determine an incident pair.
private theorem incidence_count (s : ℕ) :
    (pointLineIncidences (points s) (lines s)).card = s ^ 4 := by
  classical
  let triples := Icc 1 s ×ˢ (Icc 1 s ×ˢ Icc 1 (s ^ 2))
  let pair (t : ℕ × ℕ × ℕ) :=
    ((!₂[(t.1 : ℝ), ((t.2.1 * t.1 + t.2.2 : ℕ) : ℝ)] : Plane),
      slopeInterceptLine t.2.1 t.2.2)
  have hinj : Function.Injective pair := by
    intro t u h
    obtain ⟨hp, hl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.cast_injective (R := ℝ) (congrArg (fun v : Plane => v 0) hp))
      (line_injective hl)
  have pairs : pointLineIncidences (points s) (lines s) = triples.image pair := by
    ext ⟨p, ℓ⟩
    rw [pointLineIncidences, mem_filter, mem_product, points, lines, mem_image, mem_image,
      mem_image]
    constructor
    · rintro ⟨⟨⟨⟨x, y⟩, hxy, rfl⟩, ⟨⟨a, b⟩, hab, rfl⟩⟩, h⟩
      have he : y = a * x + b := by
        have e : (y : ℝ) = a * (x : ℝ) + b := mem_slopeInterceptLine.mp h
        exact_mod_cast e
      subst y
      exact ⟨(x, a, b), mem_product.mpr ⟨(mem_product.mp hxy).1, hab⟩, rfl⟩
    · rintro ⟨⟨x, a, b⟩, ht, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hx, hab⟩ := mem_product.mp ht
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      have hy : a * x + b ∈ Icc 1 (2 * s ^ 2) := by
        have hax : a * x ≤ s ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul (mem_Icc.mp ha).2 (mem_Icc.mp hx).2
        change b ∈ Icc 1 (s ^ 2) at hb
        rw [mem_Icc] at hb ⊢
        omega
      refine ⟨⟨⟨(x, a * x + b), mem_product.mpr ⟨hx, hy⟩, rfl⟩, ⟨(a, b), hab, rfl⟩⟩, ?_⟩
      apply mem_slopeInterceptLine.mpr
      simp
  rw [pairs, card_image_of_injective _ hinj]
  simp [triples, card_product]
  ring

/-- For each positive integer $s$, the grid $[s] × [2s^2]$ has $2s^3$ points, and the
family $y = ax + b$ with $a ∈ [s]$ and $b ∈ [s^2]$ has $s^3$ distinct lines.
The number of incident pairs is positive and equals $s^4$. In terms of the number
of points, the exact formula derived here is $(|P|/2)^{4/3}$.

Source: [Zeev Dvir, *Incidence Theorems and Their Applications* (v2, §2.1, grid construction
following Theorem 2.1.1, p. 9)][dvir2012incidence] (not read; unverified) -/
public theorem card_points_lines_incidences (s : ℕ) (hs : 0 < s) :
    (points s).card = 2 * s ^ 3 ∧ (lines s).card = s ^ 3 ∧
      (pointLineIncidences (points s) (lines s)).card = s ^ 4 ∧
      0 < (pointLineIncidences (points s) (lines s)).card ∧
      ((pointLineIncidences (points s) (lines s)).card : ℝ) =
        ((points s).card / (2 : ℝ)) ^ (4 / 3 : ℝ) := by
  classical
  have hp : (points s).card = 2 * s ^ 3 := by
    rw [points, card_image_of_injective _ point_injective, card_product]
    simp
    ring
  have hl : (lines s).card = s ^ 3 := by
    rw [lines, card_image_of_injective _ line_injective, card_product]
    simp
    ring
  rw [incidence_count]
  refine ⟨hp, hl, rfl, pow_pos hs _, ?_⟩
  rw [hp]
  push_cast
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg s)]
  norm_num

open Filter Asymptotics

/-- As the integer parameter $s$ tends to infinity, the numbers of grid points and
lines both have order $s^3$. Their incidence count has order $|P|^{4/3}$, where
$P$ is the point set of the grid.

Source: [Zeev Dvir, *Incidence Theorems and Their Applications* (v2, §2.1, grid construction
following Theorem 2.1.1, p. 9)][dvir2012incidence] (not read; unverified) -/
public theorem isTheta_card :
    (fun s : ℕ => ((points s).card : ℝ)) =Θ[atTop] (fun s => (s : ℝ) ^ 3) ∧
    (fun s : ℕ => ((lines s).card : ℝ)) =Θ[atTop] (fun s => (s : ℝ) ^ 3) ∧
    (fun s : ℕ => ((pointLineIncidences (points s) (lines s)).card : ℝ)) =Θ[atTop]
      (fun s => ((points s).card : ℝ) ^ (4 / 3 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Filter.EventuallyEq.trans_isTheta _ (isTheta_rfl.const_mul_left
      (by norm_num : (2 : ℝ) ≠ 0))
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact_mod_cast (card_points_lines_incidences s hs).1
  · apply Filter.EventuallyEq.isTheta
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact_mod_cast (card_points_lines_incidences s hs).2.1
  · have h : ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ ≠ 0 := by positivity
    apply Filter.EventuallyEq.trans_isTheta _ (isTheta_rfl.const_mul_left h)
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [(card_points_lines_incidences s hs).2.2.2.2, Real.div_rpow (by positivity) (by norm_num),
      div_eq_inv_mul]

end SharpIncidenceGrid

end MathlibExt.Geometry
