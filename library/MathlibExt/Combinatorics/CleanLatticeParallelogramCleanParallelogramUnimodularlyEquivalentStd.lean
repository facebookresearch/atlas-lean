/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Determinant
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.InteriorPoints
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Lame
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.PairedColumns
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.Reflection
public import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentTriangle
public import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecMemQuarters
public import MathlibExt.Combinatorics.CleanLatticeParallelogramConvergentVecDistStrictAnti
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Standard forms for clean lattice parallelograms

`cleanParallelogram_unimodularlyEquivalent_std` puts a clean lattice parallelogram of
area at least two into standard form by an integer change of coordinates.
-/

open MeasureTheory

namespace MetaMathlibExt

@[expose] public section

section Helpers

private noncomputable def sideMap (u v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![u.1, v.1; u.2, v.2]

private theorem sideMap_apply (u v z : ℝ × ℝ) :
    sideMap u v z = z.1 • u + z.2 • v := by
  ext <;> simp [sideMap, Matrix.toLin_finTwoProd_apply, smul_eq_mul, mul_comm]

private theorem sideMap_det (u v : ℝ × ℝ) :
    LinearMap.det (sideMap u v) = u.1 * v.2 - u.2 * v.1 := by
  rw [sideMap, LinearMap.det_toLin, Matrix.det_fin_two_of, mul_comm v.1]

private def unitBox : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

private theorem sideMap_image_unitBox (u v : ℝ × ℝ) :
    sideMap u v '' unitBox = latticeParallelogram u v := by
  ext z
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨s, t, hs.1, hs.2, ht.1, ht.2, sideMap_apply u v (s, t)⟩
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩
    exact ⟨(s, t), ⟨⟨hs₀, hs₁⟩, ⟨ht₀, ht₁⟩⟩, sideMap_apply u v (s, t)⟩

private theorem volume_latticeParallelogram (u v : ℝ × ℝ) :
    volume (latticeParallelogram u v) = ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| := by
  have hbox : volume unitBox = 1 := by
    rw [unitBox, Measure.volume_eq_prod, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [← sideMap_image_unitBox, Measure.addHaar_image_linearMap, sideMap_det, hbox, mul_one]

private theorem latticeParallelogram_swap (u v : ℝ × ℝ) :
    latticeParallelogram u v = latticeParallelogram v u := by
  ext z
  constructor <;> rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩ <;>
    exact ⟨t, s, ht₀, ht₁, hs₀, hs₁, add_comm _ _⟩

-- Dividing a nonprimitive edge by its coordinate gcd gives a lattice point between its endpoints.
private theorem gcd_eq_one_of_clean {x y : ℤ} {v : ℝ × ℝ}
    (hclean : IsCleanParallelogram ((x : ℝ), (y : ℝ)) v)
    (hdet : (x : ℝ) * v.2 - (y : ℝ) * v.1 ≠ 0) : x.gcd y = 1 := by
  let u : ℝ × ℝ := (x, y)
  let L := sideMap u v
  let e := (L.equivOfDetNeZero (by simpa only [L, sideMap_det] using hdet)).toContinuousLinearEquiv
    |>.toHomeomorph
  let g := x.gcd y
  have hg : 0 < g := by
    by_contra! hz
    obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hz)
    simp at hdet
  by_contra h
  have hgR : (1 : ℝ) < g := by exact_mod_cast (show 1 < g by omega)
  obtain ⟨x', hx⟩ := Int.gcd_dvd_left x y
  obtain ⟨y', hy⟩ := Int.gcd_dvd_right x y
  let t : ℝ := 1 / (g : ℝ)
  have ht₀ : 0 < t := by dsimp [t]; positivity
  have ht₁ : t < 1 := (div_lt_one (by positivity)).mpr hgR
  have hcoord : (t, 0) ∈ frontier unitBox := by
    rw [unitBox, frontier, closure_prod_eq, isClosed_Icc.closure_eq, interior_prod_eq,
      interior_Icc]
    simp [ht₀.le, ht₁.le]
  have hfront : L (t, 0) ∈ frontier (latticeParallelogram u v) := by
    rw [← sideMap_image_unitBox, show (⇑L) = ⇑e from rfl, ← e.image_frontier]
    exact ⟨(t, 0), hcoord, rfl⟩
  have hpoint : L (t, 0) = ((x' : ℝ), (y' : ℝ)) := by
    rw [show L (t, 0) = t • u by simp [L, sideMap_apply]]
    have hxR : (x : ℝ) = (g : ℝ) * x' := by exact_mod_cast hx
    have hyR : (y : ℝ) = (g : ℝ) * y' := by exact_mod_cast hy
    ext <;> simp [u, t, smul_eq_mul, hxR, hyR, ← mul_assoc,
      inv_mul_cancel₀ (show (g : ℝ) ≠ 0 by positivity)]
  have hcorner : L (t, 0) ∈ ({0, u, v, u + v} : Set (ℝ × ℝ)) :=
    hclean.2.2 ▸ ⟨hfront, ⟨(x', y'), hpoint.symm⟩⟩
  have hcorners :
      L '' ({(0, 0), (1, 0), (0, 1), (1, 1)} : Set (ℝ × ℝ)) = {0, u, v, u + v} := by
    simp [L, sideMap_apply]
  rw [← hcorners, show (⇑L) = ⇑e from rfl, e.injective.mem_set_image] at hcorner
  simp [ht₀.ne', ht₁.ne] at hcorner

private theorem linear_image_parallelogram (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (u v : ℝ × ℝ) :
    L '' latticeParallelogram u v = latticeParallelogram (L u) (L v) := by
  ext z
  constructor
  · rintro ⟨_, ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩, rfl⟩
    exact ⟨s, t, hs₀, hs₁, ht₀, ht₁, by simp⟩
  · rintro ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩
    exact ⟨s • u + t • v, ⟨s, t, hs₀, hs₁, ht₀, ht₁, rfl⟩, by simp⟩

private theorem reduce_to_standard {x y p q : ℤ} {n : ℕ}
    (hu : x.gcd y = 1) (hv : p.gcd q = 1) (hn : 2 ≤ n)
    (hD : |x * q - y * p| = (n : ℤ)) :
    ∃ a : ℕ, 1 ≤ a ∧ a < n ∧ Nat.Coprime a n ∧
      UnimodularlyEquivalent (latticeParallelogram ((x : ℝ), (y : ℝ)) (p, q))
        (stdCleanParallelogram a n) := by
  obtain ⟨r, s, hbez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hu
  let D := x * q - y * p
  obtain ⟨e, he, heD, heN⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e * D = n ∧ e * n = D := by
    by_cases h : 0 ≤ D
    · have hpos : D = n := (abs_of_nonneg h) ▸ hD
      exact ⟨1, Or.inl rfl, by simp [hpos], by simp [hpos]⟩
    · have hneg : -D = n := (abs_of_neg (lt_of_not_ge h)) ▸ hD
      exact ⟨-1, Or.inr rfl, by simpa using hneg, by simp [← hneg]⟩
  let w := r * p + s * q
  let k := w / (n : ℤ)
  let a := (w % (n : ℤ)).toNat
  have hnZ : (0 : ℤ) < n := by omega
  have haZ : (a : ℤ) = w % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hnZ.ne')
  have han : a < n := by exact_mod_cast (haZ ▸ Int.emod_lt_of_pos w hnZ)
  have ha : (a : ℤ) = w - k * n := by
    rw [haZ]
    have h := Int.emod_add_mul_ediv w (n : ℤ)
    rw [mul_comm (n : ℤ)] at h
    dsimp [k]
    omega
  -- The original second edge is an integer combination of the reduced coordinates.
  have hp : x * (a : ℤ) + (x * k - s * e) * n = p := calc
    _ = x * w - s * (e * n) := by rw [ha]; ring
    _ = p * (r * x + s * y) := by rw [heN]; dsimp [w, D]; ring
    _ = p := by rw [hbez, mul_one]
  have hq : y * (a : ℤ) + (y * k + r * e) * n = q := calc
    _ = y * w + r * (e * n) := by rw [ha]; ring
    _ = q * (r * x + s * y) := by rw [heN]; dsimp [w, D]; ring
    _ = q := by rw [hbez, mul_one]
  have hcop : Nat.Coprime a n := by
    rw [Nat.Coprime, ← Int.gcd_natCast_natCast]
    apply Int.isCoprime_iff_gcd_eq_one.mp
    obtain ⟨i, j, hij⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hv
    refine ⟨i * x + j * y, i * (x * k - s * e) + j * (y * k + r * e), ?_⟩
    linear_combination hij + i * hp + j * hq
  have ha₁ : 1 ≤ a := by
    by_contra! h
    have hz : a = 0 := by omega
    simp [hz] at hcop
    omega
  -- Subtracting k times the second row reduces the first coordinate modulo n.
  let A := r + k * e * y
  let B := s - k * e * x
  let C := -(e * y)
  let E := e * x
  have hxu : A * x + B * y = 1 := by
    dsimp [A, B]
    linear_combination hbez
  have hyu : C * x + E * y = 0 := by dsimp [C, E]; ring
  have hxv : A * p + B * q = a := calc
    _ = w - k * (e * D) := by dsimp [A, B, w, D]; ring
    _ = a := by rw [heD, ha]
  have hyv : C * p + E * q = n := calc
    _ = e * D := by dsimp [C, E, D]; ring
    _ = n := heD
  refine ⟨a, ha₁, han, hcop, !![A, B; C, E], 0, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, show A * E - B * C = e * (A * x + B * y) by
      dsimp [C, E]; ring, hxu, mul_one]
    exact he
  · let L := sideMap ((A : ℝ), (C : ℝ)) ((B : ℝ), (E : ℝ))
    have hL : unimodularMap !![A, B; C, E] 0 = ⇑L := by
      funext z
      simp [L, unimodularMap, sideMap, Matrix.toLin_finTwoProd_apply]
    have hLu : L ((x : ℝ), (y : ℝ)) = (1, 0) := by
      have h₁ : (A : ℝ) * x + (B : ℝ) * y = 1 := by exact_mod_cast hxu
      have h₂ : (C : ℝ) * x + (E : ℝ) * y = 0 := by exact_mod_cast hyu
      simp [L, sideMap, Matrix.toLin_finTwoProd_apply, h₁, h₂]
    have hLv : L ((p : ℝ), (q : ℝ)) = ((a : ℝ), (n : ℝ)) := by
      have h₁ : (A : ℝ) * p + (B : ℝ) * q = a := by exact_mod_cast hxv
      have h₂ : (C : ℝ) * p + (E : ℝ) * q = n := by exact_mod_cast hyv
      simp [L, sideMap, Matrix.toLin_finTwoProd_apply, h₁, h₂]
    rw [hL, linear_image_parallelogram, hLu, hLv, stdCleanParallelogram]

end Helpers

/-- **Clean parallelograms are unimodularly equivalent to standard ones.** Let $u$ and $v$ be
lattice points spanning a clean lattice parallelogram $P$ whose area is an integer $n \ge 2$. Then
there is an integer $a$ with $1 \le a < n$ and $\gcd(a, n) = 1$ such that $P$ is unimodularly
equivalent to the standard clean parallelogram $P_{a,n}$.

For area $1$ (the unit square) there is no such $a$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Theorem 3 (`integers-2026-A10-thm-3`). -/
public theorem cleanParallelogram_unimodularlyEquivalent_std {u v : ℝ × ℝ} {n : ℕ}
    (hclean : IsCleanParallelogram u v) (hn : 2 ≤ n)
    (harea : volume (latticeParallelogram u v) = n) :
    ∃ a : ℕ, 1 ≤ a ∧ a < n ∧ Nat.Coprime a n ∧
      UnimodularlyEquivalent (latticeParallelogram u v) (stdCleanParallelogram a n)
    := by
  obtain ⟨⟨⟨x, y⟩, rfl⟩, ⟨⟨p, q⟩, rfl⟩, hboundary⟩ := hclean
  rw [volume_latticeParallelogram] at harea
  have hDReal : |(x : ℝ) * q - (y : ℝ) * p| = (n : ℝ) := by
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using congrArg ENNReal.toReal harea
  have hD : |x * q - y * p| = (n : ℤ) := by exact_mod_cast hDReal
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hne : (x : ℝ) * q - (y : ℝ) * p ≠ 0 := by
    intro h
    rw [h, abs_zero] at hDReal
    exact hnR.ne hDReal
  have hu := gcd_eq_one_of_clean ⟨⟨(x, y), rfl⟩, ⟨(p, q), rfl⟩, hboundary⟩ hne
  have hswap : IsCleanParallelogram ((p : ℝ), (q : ℝ)) ((x : ℝ), (y : ℝ)) := by
    refine ⟨⟨(p, q), rfl⟩, ⟨(x, y), rfl⟩, ?_⟩
    rw [latticeParallelogram_swap ((p : ℝ), (q : ℝ)), add_comm ((p : ℝ), (q : ℝ)),
      Set.insert_comm ((p : ℝ), (q : ℝ)) ((x : ℝ), (y : ℝ))]
    exact hboundary
  have hv := gcd_eq_one_of_clean hswap (by
    rw [show (p : ℝ) * y - (q : ℝ) * x = -((x : ℝ) * q - (y : ℝ) * p) by ring]
    exact neg_ne_zero.mpr hne)
  exact reduce_to_standard hu hv hn hD

end

end MetaMathlibExt
