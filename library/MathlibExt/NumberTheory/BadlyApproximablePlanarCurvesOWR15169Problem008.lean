/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.NumberTheory.DiophantineApproximation.DistToNearestInt
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Badly approximable points on planar curves

`davenportProblemPlanarCurves_holds` proves that the graph of a twice continuously differentiable
function on an open interval meets `badSet i j` in uncountably many points if the second derivative
is nonzero somewhere and the positive weights sum to one.

On a subinterval of uniform curvature, associate a bounded integer line to each rational point.
Group the approximation rectangles by line height and denominator. Within each surviving interval,
incidence forces the graph points excluded by a group into a single line's sublevel set.
A Taylor estimate bounds the number of separated points there. Counting the remaining intervals
and using compactness gives a badly approximable graph point outside any prescribed sequence.

The line and height argument follows J. An, V. Beresnevich and S. Velani,
*Badly approximable points on planar curves and winning*, Adv. Math. 324 (2018), §§3–4.

Statement source: H. Husakova, Davenport's problem: an overview, in Arbeitsgemeinschaft:
Diophantine Approximation, Fractal Geometry and Dynamics, Oberwolfach Reports 13 (2016),
no. 48, pp. 2779-2780, Problem 1 and Definition 1.
UnsolvedMath record UM-30003234 (`OWR-15169-008`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008Wanted

open MetaMathlibExt (distToNearestInt)

/-- The `(i, j)`-badly approximable points of the plane (Oberwolfach Report 48/2016, p. 2757,
Definition 2, for `0 < i, j < 1`, `i + j = 1`): the `(x, y)` for which some `c > 0` satisfies
`max (‖q x‖^{1/i}, ‖q y‖^{1/j}) > c / q` for every integer `q ≥ 1`, where `‖·‖` is the distance to
the nearest integer. -/
def badSet (i j : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 0 < q →
    c / q < max (distToNearestInt (q * p.1) ^ (1 / i)) (distToNearestInt (q * p.2) ^ (1 / j))}

/-- Davenport's problem for non-degenerate planar curves (Oberwolfach Report 48/2016,
pp. 2779-2780): for every `C^(2)` non-degenerate planar curve `C_f = {(x, f x) : x ∈ I}` (`f` twice
continuously differentiable on the interval `I`, with `f'' (x₀) ≠ 0` at some `x₀ ∈ I`) and all
weights `i, j > 0` with `i + j = 1`, the set `C_f ∩ Bad(i, j)` is uncountable. -/
def davenportProblemPlanarCurves : Prop :=
  ∀ (f : ℝ → ℝ) (a b : ℝ), a < b → ContDiffOn ℝ 2 f (Set.Ioo a b) →
    (∃ x₀ ∈ Set.Ioo a b, iteratedDeriv 2 f x₀ ≠ 0) →
    ∀ i j : ℝ, 0 < i → 0 < j → i + j = 1 →
      ¬ Set.Countable {p ∈ badSet i j | ∃ x ∈ Set.Ioo a b, p = (x, f x)}

private theorem lt_rational_error_iff {c w x : ℝ} {q : ℕ} {m : ℤ}
    (hc : 0 ≤ c) (hw : 0 < w) (hq : 0 < q) :
    c / q < |(q : ℝ) * x - m| ^ (1 / w) ↔
      c ^ w / (q : ℝ) ^ (1 + w) < |x - (m : ℝ) / q| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hrescale : x - (m : ℝ) / q = ((q : ℝ) * x - m) / q := by
    field_simp
  have hthreshold : (c / (q : ℝ)) ^ w / q = c ^ w / (q : ℝ) ^ (1 + w) := by
    rw [Real.div_rpow hc hq'.le, Real.rpow_add hq', Real.rpow_one, div_div, mul_comm]
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (div_nonneg hc hq'.le) (abs_nonneg _) hw,
    ← hthreshold, hrescale, abs_div, abs_of_pos hq', div_lt_div_iff_of_pos_right hq']

private theorem mem_badSet_iff_avoids_rectangles {i j : ℝ} (hi : 0 < i) (hj : 0 < j)
    (z : ℝ × ℝ) :
    z ∈ badSet i j ↔ ∃ d : ℝ, 0 < d ∧ ∀ (q : ℕ), 0 < q → ∀ p r : ℤ,
      d / (q : ℝ) ^ (1 + i) < |z.1 - (p : ℝ) / q| ∨
      d / (q : ℝ) ^ (1 + j) < |z.2 - (r : ℝ) / q| := by
  constructor
  · rintro ⟨c, hc, hcq⟩
    refine ⟨min (c ^ i) (c ^ j), lt_min (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos hc _),
      ?_⟩
    intro q hq p r
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rcases lt_max_iff.mp (hcq q hq) with hx | hy
    · have hx' : c / q < |(q : ℝ) * z.1 - p| ^ (1 / i) :=
        hx.trans_le (Real.rpow_le_rpow (abs_nonneg _) (round_le _ _) (by positivity))
      exact Or.inl <| (div_le_div_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg hq'.le _)).trans_lt ((lt_rational_error_iff hc.le hi hq).mp hx')
    · have hy' : c / q < |(q : ℝ) * z.2 - r| ^ (1 / j) :=
        hy.trans_le (Real.rpow_le_rpow (abs_nonneg _) (round_le _ _) (by positivity))
      exact Or.inr <| (div_le_div_of_nonneg_right (min_le_right _ _)
        (Real.rpow_nonneg hq'.le _)).trans_lt ((lt_rational_error_iff hc.le hj hq).mp hy')
  · rintro ⟨d, hd, hdq⟩
    let c : ℝ := min (d ^ i⁻¹) (d ^ j⁻¹)
    have hc : 0 < c := lt_min (Real.rpow_pos_of_pos hd _) (Real.rpow_pos_of_pos hd _)
    have hci : c ^ i ≤ d := (Real.le_rpow_inv_iff_of_pos hc.le hd.le hi).mp (min_le_left _ _)
    have hcj : c ^ j ≤ d := (Real.le_rpow_inv_iff_of_pos hc.le hd.le hj).mp (min_le_right _ _)
    refine ⟨c, hc, fun q hq ↦ lt_max_iff.mpr ?_⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rcases hdq q hq (round ((q : ℝ) * z.1)) (round ((q : ℝ) * z.2)) with hx | hy
    · exact Or.inl ((lt_rational_error_iff hc.le hi hq).mpr <|
        (div_le_div_of_nonneg_right hci (Real.rpow_nonneg hq'.le _)).trans_lt hx)
    · exact Or.inr ((lt_rational_error_iff hc.le hj hq).mpr <|
        (div_le_div_of_nonneg_right hcj (Real.rpow_nonneg hq'.le _)).trans_lt hy)

/- A pigeonhole argument attaches a line with bounded integer coefficients to any rational point. -/
private theorem exists_bounded_line {i j : ℝ} (hsum : i + j = 1)
    {q : ℕ} (hq : 0 < q) (p r : ℤ) :
    ∃ A B C : ℤ, (A ≠ 0 ∨ B ≠ 0) ∧ A * p + B * r + C * q = 0 ∧
      |(A : ℝ)| ≤ (q : ℝ) ^ i ∧ |(B : ℝ)| ≤ (q : ℝ) ^ j := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let M := ⌊(q : ℝ) ^ i⌋₊
  let N := ⌊(q : ℝ) ^ j⌋₊
  have hM := Nat.lt_floor_add_one ((q : ℝ) ^ i)
  have hN := Nat.lt_floor_add_one ((q : ℝ) ^ j)
  have hcard : q < (M + 1) * (N + 1) := by
    have hprod : (q : ℝ) ^ i * (q : ℝ) ^ j < ((M : ℝ) + 1) * ((N : ℝ) + 1) := calc
      _ ≤ ((M : ℝ) + 1) * (q : ℝ) ^ j := mul_le_mul_of_nonneg_right hM.le (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hN (by positivity)
    rw [← Real.rpow_add hq', hsum, Real.rpow_one] at hprod
    exact_mod_cast hprod
  let value (u : Fin (M + 1) × Fin (N + 1)) : ℤ := (u.1.val : ℤ) * p + (u.2.val : ℤ) * r
  have hnonneg (u : Fin (M + 1) × Fin (N + 1)) : 0 ≤ value u % (q : ℤ) :=
    Int.emod_nonneg _ (by exact_mod_cast hq.ne')
  let residue (u : Fin (M + 1) × Fin (N + 1)) : Fin q :=
    ⟨(value u % (q : ℤ)).toNat, by
      have h : ((value u % (q : ℤ)).toNat : ℤ) < (q : ℤ) := by
        rw [Int.toNat_of_nonneg (hnonneg u)]
        exact Int.emod_lt_of_pos _ (by exact_mod_cast hq)
      exact_mod_cast h⟩
  obtain ⟨u, v, huv, hres⟩ := Fintype.exists_ne_map_eq_of_card_lt residue (by simpa using hcard)
  have hmod : value u % (q : ℤ) = value v % (q : ℤ) := by
    have h := congrArg (fun t : Fin q ↦ (t.val : ℤ)) hres
    simpa [residue, Int.toNat_of_nonneg (hnonneg u), Int.toNat_of_nonneg (hnonneg v)] using h
  obtain ⟨C, hC⟩ := Int.modEq_iff_dvd.mp (show value u ≡ value v [ZMOD (q : ℤ)] from hmod)
  let A : ℤ := (u.1.val : ℤ) - v.1.val
  let B : ℤ := (u.2.val : ℤ) - v.2.val
  refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    apply huv
    exact Prod.ext (Fin.ext (by dsimp [A] at h; omega)) (Fin.ext (by dsimp [B] at h; omega))
  · dsimp [A, B, value] at *
    linear_combination -hC
  · have h : |A| ≤ (M : ℤ) := by
      have hu := u.1.isLt
      have hv := v.1.isLt
      dsimp [A]
      rw [abs_le]
      omega
    exact (by exact_mod_cast h : |(A : ℝ)| ≤ (M : ℝ)).trans (Nat.floor_le (by positivity))
  · have h : |B| ≤ (N : ℤ) := by
      have hu := u.2.isLt
      have hv := v.2.isLt
      dsimp [B]
      rw [abs_le]
      omega
    exact (by exact_mod_cast h : |(B : ℝ)| ≤ (N : ℝ)).trans (Nat.floor_le (by positivity))

private theorem rational_intersection (A₁ B₁ C₁ A₂ B₂ C₂ : ℤ)
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0) :
    ∃ (q : ℕ) (p r : ℤ), 0 < q ∧ (q : ℝ) = |(A₁ : ℝ) * B₂ - (A₂ : ℝ) * B₁| ∧
      ∀ x y : ℝ,
        let F₁ := (A₁ : ℝ) * x + (B₁ : ℝ) * y + C₁
        let F₂ := (A₂ : ℝ) * x + (B₂ : ℝ) * y + C₂
        |(q : ℝ) * x - p| = |(B₂ : ℝ) * F₁ - (B₁ : ℝ) * F₂| ∧
          |(q : ℝ) * y - r| = |(A₁ : ℝ) * F₂ - (A₂ : ℝ) * F₁| := by
  let D := A₁ * B₂ - A₂ * B₁
  let P := B₁ * C₂ - B₂ * C₁
  let R := A₂ * C₁ - A₁ * C₂
  have hq : 0 < D.natAbs := Nat.pos_of_ne_zero (fun h ↦ hdet (Int.natAbs_eq_zero.mp h))
  have hcast : (D.natAbs : ℝ) = |(D : ℝ)| := calc
    _ = ((D.natAbs : ℤ) : ℝ) := by simp
    _ = ((|D| : ℤ) : ℝ) := congrArg (fun t : ℤ ↦ (t : ℝ)) (Int.natCast_natAbs D)
    _ = _ := by push_cast; rfl
  have hx (x y : ℝ) :
      (D : ℝ) * x - P = (B₂ : ℝ) * ((A₁ : ℝ) * x + (B₁ : ℝ) * y + C₁) -
        (B₁ : ℝ) * ((A₂ : ℝ) * x + (B₂ : ℝ) * y + C₂) := by
    dsimp only [D, P]
    push_cast
    ring
  have hy (x y : ℝ) :
      (D : ℝ) * y - R = (A₁ : ℝ) * ((A₂ : ℝ) * x + (B₂ : ℝ) * y + C₂) -
        (A₂ : ℝ) * ((A₁ : ℝ) * x + (B₁ : ℝ) * y + C₁) := by
    dsimp only [D, R]
    push_cast
    ring
  have hd : (D : ℝ) = (A₁ : ℝ) * B₂ - (A₂ : ℝ) * B₁ := by
    dsimp only [D]
    push_cast
    rfl
  by_cases hD : 0 ≤ (D : ℝ)
  · refine ⟨D.natAbs, P, R, hq, hcast.trans (congrArg abs hd), fun x y ↦ ?_⟩
    have hc := hcast.trans (abs_of_nonneg hD)
    dsimp only
    exact ⟨by rw [hc, hx x y], by rw [hc, hy x y]⟩
  · refine ⟨D.natAbs, -P, -R, hq, hcast.trans (congrArg abs hd), fun x y ↦ ?_⟩
    have hc := hcast.trans (abs_of_nonpos (le_of_not_ge hD))
    have hsign (z : ℝ) (t : ℤ) : -(D : ℝ) * z - (-(t : ℝ)) = -((D : ℝ) * z - t) := by
      ring
    dsimp only
    exact ⟨by rw [hc, Int.cast_neg, hsign, abs_neg, hx x y],
      by rw [hc, Int.cast_neg, hsign, abs_neg, hy x y]⟩

/- Three separated points in a sublevel set bound both its curvature and its slope at any
other point in the same set. Applying the estimate to a signed function handles either curvature. -/
private theorem three_sublevel_points {J : Set ℝ} {g g' : ℝ → ℝ} {m M δ ℓ : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hℓ : 0 < ℓ)
    (htaylor : ∀ x ∈ J, ∀ y ∈ J, m / 2 * (y - x) ^ 2 ≤ g y - g x - g' x * (y - x))
    (hlip : ∀ x ∈ J, ∀ y ∈ J, |g' x - g' y| ≤ M * |x - y|)
    {u v w p : ℝ} (hu : u ∈ J) (hv : v ∈ J) (hw : w ∈ J) (hp : p ∈ J)
    (huv : ℓ ≤ v - u) (hvw : ℓ ≤ w - v)
    (hgu : |g u| ≤ δ) (hgv : |g v| ≤ δ) (hgw : |g w| ≤ δ) (hgp : |g p| ≤ δ) :
    m * ℓ ^ 2 ≤ 4 * δ ∧ |g' p| * ℓ ≤ (2 + 8 * (M / m)) * δ := by
  have scaled {d e : ℝ} (hd : ℓ ≤ d) (he : (e + m / 2 * d) * d ≤ 2 * δ) :
      (e + m / 2 * ℓ) * ℓ ≤ 2 * δ := by
    by_cases hs : 0 ≤ e + m / 2 * ℓ
    · refine (mul_le_mul_of_nonneg_left hd hs).trans
        ((mul_le_mul_of_nonneg_right ?_ (hℓ.le.trans hd)).trans he)
      exact add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hd (by positivity))
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) hℓ.le).trans (by positivity)
  have hleft : (-g' v + m / 2 * ℓ) * ℓ ≤ 2 * δ := by
    refine scaled huv ?_
    nlinarith [htaylor v hv u hu, (abs_le.mp hgu).2, (abs_le.mp hgv).1]
  have hright : (g' v + m / 2 * ℓ) * ℓ ≤ 2 * δ := by
    refine scaled hvw ?_
    nlinarith [htaylor v hv w hw, (abs_le.mp hgw).2, (abs_le.mp hgv).1]
  have hcurv : m * ℓ ^ 2 ≤ 4 * δ := by nlinarith only [hleft, hright]
  have hslope : |g' v| * ℓ ≤ 2 * δ := by
    have heq : |g' v| * ℓ = |g' v * ℓ| := by rw [abs_mul, abs_of_pos hℓ]
    rw [heq, abs_le]
    constructor <;> nlinarith only [hleft, hright, mul_nonneg hm.le (sq_nonneg ℓ)]
  let D := |p - v|
  have hD : 0 ≤ D := abs_nonneg _
  have hquad : m / 2 * D ^ 2 ≤ 2 * δ + |g' v| * D := by
    have hs := le_abs_self (-(g' v * (p - v)))
    rw [abs_neg, abs_mul] at hs
    have ht := htaylor v hv p hp
    rw [← sq_abs (p - v)] at ht
    dsimp only [D]
    nlinarith only [ht, hs, (abs_le.mp hgp).2, (abs_le.mp hgv).1]
  have hdist : m * D * ℓ ≤ 8 * δ := by
    by_contra! hlarge
    have hℓD : ℓ ≤ D := by
      by_contra! h
      have hsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.le hm.le) hℓ.le
      nlinarith only [hsmall, hlarge, hcurv, hδ]
    have hq := mul_le_mul_of_nonneg_right hquad hℓ.le
    have hs := mul_le_mul_of_nonneg_right hslope hD
    have hl := mul_le_mul_of_nonneg_left hℓD (by positivity : 0 ≤ 4 * δ)
    have hstrict := mul_lt_mul_of_pos_right hlarge (hℓ.trans_le hℓD)
    nlinarith only [hq, hs, hl, hstrict]
  refine ⟨hcurv, ?_⟩
  have hdiff : |g' p - g' v| * ℓ ≤ M * D * ℓ :=
    mul_le_mul_of_nonneg_right (hlip p hp v hv) hℓ.le
  have hdistance := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ M / m)
  have hmul : M / m * m = M := div_mul_cancel₀ M hm.ne'
  have htriangle : |g' p| ≤ |g' p - g' v| + |g' v| := by
    simpa only [sub_add_cancel] using abs_add_le (g' p - g' v) (g' v)
  calc
    |g' p| * ℓ ≤ (|g' p - g' v| + |g' v|) * ℓ :=
      mul_le_mul_of_nonneg_right htriangle hℓ.le
    _ ≤ 2 * δ + M / m * (8 * δ) := by
      rw [← mul_assoc, ← mul_assoc, hmul] at hdistance
      nlinarith only [hdiff, hslope, hdistance]
    _ = (2 + 8 * (M / m)) * δ := by ring

/- Each interval has 32 children. Keeping alternate cells in a subdivision into 64 equal parts
separates the children by at least their width, including children of different parents. -/
private def gridCell (u w : ℝ) (k : ℕ) : Set ℝ :=
  Set.Icc (u + k * w) (u + (k + 1 : ℝ) * w)

private def children (s : Finset ℕ) : Finset ℕ :=
  (s ×ˢ Finset.range 32).image fun t ↦ 64 * t.1 + 2 * t.2

private theorem card_children (s : Finset ℕ) : (children s).card = 32 * s.card := by
  rw [children, Finset.card_image_of_injOn]
  · simp [Nat.mul_comm]
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    obtain ⟨-, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨-, hd⟩ := Finset.mem_product.mp hcd
    rw [Finset.mem_range] at hb hd
    dsimp at heq
    exact Prod.ext (by omega) (by omega)

private theorem child_subset {s : Finset ℕ} {k : ℕ} (hk : k ∈ children s)
    {u w : ℝ} (hw : 0 ≤ w) : ∃ t ∈ s, gridCell u w k ⊆ gridCell u (64 * w) t := by
  obtain ⟨⟨a, b⟩, ht, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp ht
  have hb₀ : b < 32 := Finset.mem_range.mp hb
  have hb' : (b : ℝ) ≤ 31 := by exact_mod_cast (by omega : b ≤ 31)
  refine ⟨a, ha, fun x hx ↦ ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hx
  dsimp only at hx₁ hx₂
  push_cast at hx₁ hx₂
  constructor <;> nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hw,
    mul_le_mul_of_nonneg_right hb' hw]

private theorem children_separated {s : Finset ℕ} {k l : ℕ} (hk : k ∈ children s)
    (hl : l ∈ children s) (hkl : k < l) {u w x y : ℝ} (hw : 0 ≤ w)
    (hx : x ∈ gridCell u w k) (hy : y ∈ gridCell u w l) : w ≤ y - x := by
  obtain ⟨⟨a, b⟩, -, ha⟩ := Finset.mem_image.mp hk
  obtain ⟨⟨c, d⟩, -, hc⟩ := Finset.mem_image.mp hl
  dsimp at ha hc
  have h : (k : ℝ) + 2 ≤ l := by exact_mod_cast (by omega : k + 2 ≤ l)
  nlinarith [hx.2, hy.1, mul_le_mul_of_nonneg_right h hw]

private def NoThreeSeparated (w : ℝ) (E : Set ℝ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, w ≤ y - x → w ≤ z - y → False

private noncomputable def hittingChildren (s : Finset ℕ) (u w : ℝ) (E : Set ℝ) : Finset ℕ := by
  classical
  exact (children s).filter fun k ↦ (gridCell u w k ∩ E).Nonempty

private theorem mem_hittingChildren {s : Finset ℕ} {u w : ℝ} {E : Set ℝ} {k : ℕ} :
    k ∈ hittingChildren s u w E ↔ k ∈ children s ∧ (gridCell u w k ∩ E).Nonempty := by
  classical
  exact Finset.mem_filter

private theorem card_hittingChildren {s : Finset ℕ} {u w : ℝ} {E : Set ℝ}
    (hw : 0 ≤ w) (h : NoThreeSeparated w E) : (hittingChildren s u w E).card ≤ 2 := by
  let T := hittingChildren s u w E
  have ruledOut {a b c : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (hab : a < b) (hbc : b < c) : False := by
    obtain ⟨ha, x, hx, hxE⟩ := mem_hittingChildren.mp ha
    obtain ⟨hb, y, hy, hyE⟩ := mem_hittingChildren.mp hb
    obtain ⟨hc, z, hz, hzE⟩ := mem_hittingChildren.mp hc
    exact h x hxE y hyE z hzE (children_separated ha hb hab hw hx hy)
      (children_separated hb hc hbc hw hy hz)
  by_contra! hlarge
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlarge
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hac with hac | hac <;>
    rcases lt_or_gt_of_ne hbc with hbc | hbc <;> first
      | exact ruledOut ha hb hc hab hbc
      | exact ruledOut ha hc hb hac hbc
      | exact ruledOut hb ha hc hab hac
      | exact ruledOut hb hc ha hbc hac
      | exact ruledOut hc ha hb hac hab
      | exact ruledOut hc hb ha hbc hab

private noncomputable def survivingCells (u : ℝ) (w : ℕ → ℝ) (D : ℕ → ℕ → Set ℝ)
    (e : ℕ → ℝ) : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => by
    classical
    exact (children (survivingCells u w D e n)).filter fun k ↦
      e n ∉ gridCell u (w (n + 1)) k ∧
        ∀ m ≤ n, Disjoint (gridCell u (w (n + 1)) k) (D n m)

private def cellUnion (u w : ℝ) (s : Finset ℕ) : Set ℝ := ⋃ k ∈ s, gridCell u w k

private theorem mem_cellUnion {u w x : ℝ} {s : Finset ℕ} :
    x ∈ cellUnion u w s ↔ ∃ k ∈ s, x ∈ gridCell u w k := by
  simp [cellUnion]

private theorem isCompact_cellUnion (u w : ℝ) (s : Finset ℕ) : IsCompact (cellUnion u w s) :=
  s.finite_toSet.isCompact_biUnion (fun _ _ ↦ isCompact_Icc)

private theorem cell_growth {s : ℕ → ℕ}
    (hstep : ∀ n, 32 * s n ≤ s (n + 1) + 2 + 2 * ∑ m ∈ Finset.range (n + 1), s m)
    (h₀ : s 0 = 1) :
    ∀ n, 0 < s n ∧ ∑ m ∈ Finset.range (n + 1), s m ≤ 2 * s n := by
  intro n
  induction n with
  | zero => simp [h₀]
  | succ n ih =>
    have h := hstep n
    rw [Finset.sum_range_succ]
    omega

/- At stage `n + 1`, charge the loss from `D n m` to the surviving cells at level `m`. Also
remove cells containing the next point of the prescribed sequence. The cardinality recurrence
leaves nonempty compact sets at every stage. -/
private theorem exists_avoiding_point {u : ℝ} {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hscale : ∀ n, w n = 64 * w (n + 1)) (D : ℕ → ℕ → Set ℝ)
    (hthin : ∀ (m n t : ℕ), m ≤ n →
      gridCell u (w m) t ⊆ gridCell u (w 0) 0 →
      (∀ v < m, ∀ z ≤ v, Disjoint (gridCell u (w m) t) (D v z)) →
      NoThreeSeparated (w (n + 1)) (gridCell u (w m) t ∩ D n m))
    (e : ℕ → ℝ) :
    ∃ x ∈ gridCell u (w 0) 0, (∀ n, x ≠ e n) ∧ ∀ n m, m ≤ n → x ∉ D n m := by
  classical
  let S := survivingCells u w D e
  let T (n : ℕ) := cellUnion u (w n) (S n)
  have hmem (n k : ℕ) : k ∈ S (n + 1) ↔ k ∈ children (S n) ∧
      e n ∉ gridCell u (w (n + 1)) k ∧
        ∀ m ≤ n, Disjoint (gridCell u (w (n + 1)) k) (D n m) :=
    Finset.mem_filter
  have intoParent {n k : ℕ} (hk : k ∈ children (S n)) :
      gridCell u (w (n + 1)) k ⊆ T n := by
    obtain ⟨t, ht, hsub⟩ := child_subset (u := u) hk (hw (n + 1)).le
    rw [← hscale] at hsub
    exact fun x hx ↦ mem_cellUnion.mpr ⟨t, ht, hsub hx⟩
  have nested : Antitone T := antitone_nat_of_succ_le fun n x hx ↦ by
    obtain ⟨k, hk, hx⟩ := mem_cellUnion.mp hx
    exact intoParent ((hmem n k).mp hk).1 hx
  have root : T 0 = gridCell u (w 0) 0 := by simp [T, S, survivingCells, cellUnion]
  have avoids (v z : ℕ) (hz : z ≤ v) : Disjoint (T (v + 1)) (D v z) := by
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨k, hk, hx⟩ := mem_cellUnion.mp hx
    exact Set.disjoint_left.mp (((hmem v k).mp hk).2.2 z hz) hx
  have thin (n m t : ℕ) (hm : m ≤ n) (ht : t ∈ S m) :
      NoThreeSeparated (w (n + 1)) (gridCell u (w m) t ∩ D n m) := by
    have incl : gridCell u (w m) t ⊆ T m := fun x hx ↦ mem_cellUnion.mpr ⟨t, ht, hx⟩
    apply hthin m n t hm
    · rw [← root]
      exact incl.trans (nested (Nat.zero_le m))
    · intro v hv z hz
      exact (avoids v z hz).mono_left (incl.trans (nested hv))
  have counts (n : ℕ) :
      32 * (S n).card ≤ (S (n + 1)).card + 2 +
        2 * ∑ m ∈ Finset.range (n + 1), (S m).card := by
    let hit := hittingChildren (S n) u (w (n + 1))
    let A (m t : ℕ) := hit (gridCell u (w m) t ∩ D n m)
    let B (m : ℕ) := (S m).biUnion (A m)
    let lost := (Finset.range (n + 1)).biUnion B
    have hB {m : ℕ} (hm : m ≤ n) : (B m).card ≤ (S m).card * 2 := calc
      _ ≤ ∑ t ∈ S m, (A m t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ S m, 2 := Finset.sum_le_sum fun t ht ↦
        card_hittingChildren (hw _).le (thin n m t hm ht)
      _ = _ := by simp
    have hlost : lost.card ≤ 2 * ∑ m ∈ Finset.range (n + 1), (S m).card := calc
      _ ≤ ∑ m ∈ Finset.range (n + 1), (B m).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.range (n + 1), (S m).card * 2 :=
        Finset.sum_le_sum fun m hm ↦ hB (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
      _ = _ := by rw [← Finset.sum_mul, Nat.mul_comm]
    have he : (hit {e n}).card ≤ 2 := by
      apply card_hittingChildren (hw _).le
      intro x hx y hy z hz hxy
      rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, sub_self] at hxy
      exact False.elim ((hw _).not_ge hxy)
    have hsub : children (S n) ⊆ S (n + 1) ∪ hit {e n} ∪ lost := by
      intro k hk
      apply Finset.mem_union.mpr
      by_cases he' : e n ∈ gridCell u (w (n + 1)) k
      · exact Or.inl (Finset.mem_union_right _ (mem_hittingChildren.mpr ⟨hk, e n, he', rfl⟩))
      by_cases havoid : ∀ m ≤ n, Disjoint (gridCell u (w (n + 1)) k) (D n m)
      · exact Or.inl (Finset.mem_union_left _ ((hmem n k).mpr ⟨hk, he', havoid⟩))
      push Not at havoid
      obtain ⟨m, hm, hn⟩ := havoid
      obtain ⟨x, hx, hxD⟩ := Set.not_disjoint_iff.mp hn
      obtain ⟨t, ht, hxt⟩ := mem_cellUnion.mp (nested hm (intoParent hk hx))
      exact Or.inr (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
        Finset.mem_biUnion.mpr ⟨t, ht, mem_hittingChildren.mpr ⟨hk, x, hx, hxt, hxD⟩⟩⟩)
    rw [← card_children]
    exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left he _)) hlost)
  have sizes := cell_growth (s := fun n ↦ (S n).card) counts (by simp [S, survivingCells])
  have nonempty (n : ℕ) : (T n).Nonempty := by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (sizes n).1
    refine ⟨_, mem_cellUnion.mpr ⟨k, hk, (Set.left_mem_Icc.mpr ?_)⟩⟩
    nlinarith [hw n]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun n ↦ nested (Nat.le_succ n)) nonempty (isCompact_cellUnion ..)
    (fun n ↦ (isCompact_cellUnion ..).isClosed)
  have hxt := Set.mem_iInter.mp hx
  refine ⟨x, root ▸ hxt 0, fun n h ↦ ?_, fun n m hm ↦
    Set.disjoint_left.mp (avoids n m hm) (hxt _)⟩
  obtain ⟨k, hk, hxk⟩ := mem_cellUnion.mp (hxt (n + 1))
  exact ((hmem n k).mp hk).2.1 (h ▸ hxk)

private def nearRational (f : ℝ → ℝ) (i j d : ℝ) (q : ℕ) (p r : ℤ) : Set ℝ :=
  {x | |x - (p : ℝ) / q| ≤ d / (q : ℝ) ^ (1 + i) ∧
    |f x - (r : ℝ) / q| ≤ d / (q : ℝ) ^ (1 + j)}

private theorem uncountable_graph_of_local_cover {f : ℝ → ℝ} {a b i j u d : ℝ}
    {w : ℕ → ℝ} (hi : 0 < i) (hj : 0 < j) (hd : 0 < d) (hw : ∀ n, 0 < w n)
    (hscale : ∀ n, w n = 64 * w (n + 1)) (hroot : gridCell u (w 0) 0 ⊆ Set.Ioo a b)
    (D : ℕ → ℕ → Set ℝ)
    (hcover : ∀ (q : ℕ), 0 < q → ∀ (p r : ℤ) (x : ℝ), x ∈ gridCell u (w 0) 0 →
      x ∈ nearRational f i j d q p r → ∃ n m, m ≤ n ∧ x ∈ D n m)
    (hthin : ∀ (m n t : ℕ), m ≤ n →
      gridCell u (w m) t ⊆ gridCell u (w 0) 0 →
      (∀ v < m, ∀ z ≤ v, Disjoint (gridCell u (w m) t) (D v z)) →
      NoThreeSeparated (w (n + 1)) (gridCell u (w m) t ∩ D n m)) :
    ¬ Set.Countable {p ∈ badSet i j | ∃ x ∈ Set.Ioo a b, p = (x, f x)} := by
  intro hcount
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.mp (hcount.image Prod.fst)
  obtain ⟨x, hx, heq, hD⟩ := exists_avoiding_point hw hscale D hthin e
  have hbad : (x, f x) ∈ badSet i j := by
    refine (mem_badSet_iff_avoids_rectangles hi hj _).mpr ⟨d, hd, fun q hq p r ↦ ?_⟩
    by_contra! h
    obtain ⟨n, m, hm, hm'⟩ := hcover q hq p r x hx h
    exact hD n m hm hm'
  have hgraph : (x, f x) ∈ {p ∈ badSet i j | ∃ x ∈ Set.Ioo a b, p = (x, f x)} :=
    ⟨hbad, x, hroot hx, rfl⟩
  obtain ⟨n, hn⟩ := he ⟨(x, f x), hgraph, rfl⟩
  exact heq n hn.symm

/- At a graph point, the height measures both the first-order change of the line equation and
the quadratic error coming from the curvature of the graph. -/
private structure RationalLine (i j : ℝ) where
  q : ℕ
  p : ℤ
  r : ℤ
  A : ℤ
  B : ℤ
  C : ℤ
  q_pos : 0 < q
  nonzero : A ≠ 0 ∨ B ≠ 0
  incident : A * p + B * r + C * q = 0
  boundA : |(A : ℝ)| ≤ (q : ℝ) ^ i
  boundB : |(B : ℝ)| ≤ (q : ℝ) ^ j

private abbrev RationalLine.Q {i j : ℝ} (L : RationalLine i j) : ℝ := L.q

private theorem RationalLine.Q_pos {i j : ℝ} (L : RationalLine i j) : 0 < L.Q := by
  exact_mod_cast L.q_pos

private noncomputable def RationalLine.eval {i j : ℝ} (L : RationalLine i j)
    (f : ℝ → ℝ) (x : ℝ) : ℝ := L.A * x + L.B * f x + L.C

private noncomputable def RationalLine.slope {i j : ℝ} (L : RationalLine i j)
    (f : ℝ → ℝ) (x : ℝ) : ℝ := L.A + L.B * deriv f x

private noncomputable def RationalLine.height {i j : ℝ} (L : RationalLine i j)
    (f : ℝ → ℝ) (d x : ℝ) : ℝ :=
  max (L.Q * |L.slope f x|) (Real.sqrt (d * L.Q * |(L.B : ℝ)|))

private theorem scaled_error {x d s : ℝ} {p : ℤ} {q : ℕ} (hq : 0 < q)
    (h : |x - (p : ℝ) / q| ≤ d / (q : ℝ) ^ (1 + s)) :
    |(q : ℝ) * x - p| ≤ d / (q : ℝ) ^ s := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  rw [Real.rpow_add hq', Real.rpow_one, ← div_div, div_right_comm] at h
  have heq : (q : ℝ) * x - p = (x - (p : ℝ) / q) * q := by field_simp
  rwa [heq, abs_mul, abs_of_pos hq', ← le_div_iff₀ hq']

private theorem incidence_error {i j d x : ℝ} {f : ℝ → ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (L P : RationalLine i j) (hq : L.q ≤ P.q)
    (hx : x ∈ nearRational f i j d P.q P.p P.r) :
    |P.Q * L.eval f x - ((L.A * P.p + L.B * P.r + L.C * P.q : ℤ) : ℝ)| ≤ 2 * d := by
  have coord {s a z : ℝ} {p : ℤ} (hs : 0 ≤ s) (ha : |a| ≤ L.Q ^ s)
      (hz : |z - (p : ℝ) / P.q| ≤ d / P.Q ^ (1 + s)) : |a * (P.Q * z - p)| ≤ d := by
    rw [abs_mul]
    have hp := Real.rpow_pos_of_pos P.Q_pos s
    calc
      _ ≤ P.Q ^ s * (d / P.Q ^ s) := mul_le_mul
        (ha.trans (Real.rpow_le_rpow L.Q_pos.le (by exact_mod_cast hq) hs))
        (scaled_error P.q_pos hz) (abs_nonneg _) hp.le
      _ = d := by field_simp
  have heq : P.Q * L.eval f x - ((L.A * P.p + L.B * P.r + L.C * P.q : ℤ) : ℝ) =
      L.A * (P.Q * x - P.p) + L.B * (P.Q * f x - P.r) := by
    dsimp only [RationalLine.Q, RationalLine.eval]
    push_cast
    ring
  rw [heq]
  linarith only [abs_add_le ((L.A : ℝ) * (P.Q * x - P.p)) ((L.B : ℝ) * (P.Q * f x - P.r)),
    coord hi L.boundA hx.1, coord hj L.boundB hx.2]

private theorem eval_bound_of_incident {i j d x : ℝ} {f : ℝ → ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (L P : RationalLine i j) (hq : L.q ≤ P.q)
    (h : L.A * P.p + L.B * P.r + L.C * P.q = 0)
    (hx : x ∈ nearRational f i j d P.q P.p P.r) : P.Q * |L.eval f x| ≤ 2 * d := by
  simpa only [h, Int.cast_zero, sub_zero, abs_mul, abs_of_pos P.Q_pos] using
    incidence_error hi hj L P hq hx

private theorem eval_taylor_bound {i j : ℝ} (L : RationalLine i j) (f : ℝ → ℝ)
    {x y d K : ℝ} (hd : 0 < d)
    (ht : |f y - f x - deriv f x * (y - x)| ≤ K * (y - x) ^ 2)
    (hx : L.Q * |L.eval f x| ≤ 2 * d) :
    L.Q * |L.eval f y| ≤ 2 * d + L.height f d x * |y - x| +
      K * (L.height f d x) ^ 2 / d * (y - x) ^ 2 := by
  have hB : d * L.Q * |(L.B : ℝ)| ≤ (L.height f d x) ^ 2 := by
    have h := Real.sq_sqrt (mul_nonneg (mul_nonneg hd.le L.Q_pos.le) (abs_nonneg (L.B : ℝ)))
    exact h.symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right ..) 2)
  have heq : L.eval f y = L.eval f x + L.slope f x * (y - x) +
      L.B * (f y - f x - deriv f x * (y - x)) := by
    dsimp [RationalLine.eval, RationalLine.slope]
    ring
  have hrem : |(L.B : ℝ)| * |f y - f x - deriv f x * (y - x)| ≤
      |(L.B : ℝ)| * (K * (y - x) ^ 2) := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hK : 0 ≤ K * (y - x) ^ 2 := (abs_nonneg _).trans ht
  have hquad := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd).mpr
    (by linarith only [hB]) : L.Q * |(L.B : ℝ)| ≤ (L.height f d x) ^ 2 / d) hK
  have hab := abs_add_le (L.eval f x) (L.slope f x * (y - x))
  have hab' := abs_add_le (L.eval f x + L.slope f x * (y - x))
    ((L.B : ℝ) * (f y - f x - deriv f x * (y - x)))
  rw [← heq, abs_mul] at hab'
  rw [abs_mul] at hab
  have hsum := mul_le_mul_of_nonneg_left (by linarith only [hab', hab, hrem] :
    |L.eval f y| ≤ |L.eval f x| + |L.slope f x| * |y - x| + |(L.B : ℝ)| * (K * (y - x) ^ 2))
    L.Q_pos.le
  have hlin := mul_le_mul_of_nonneg_right (le_max_left .. : L.Q * |L.slope f x| ≤ L.height f d x)
    (abs_nonneg (y - x))
  change L.Q * |L.slope f x| * |y - x| ≤ L.height f d x * |y - x| at hlin
  simp only [div_eq_mul_inv] at hquad ⊢
  linarith only [hsum, hx, hlin, hquad]

private structure CurveBounds (f : ℝ → ℝ) (J : Set ℝ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  slope_upper : ∀ x ∈ J, |deriv f x| ≤ K
  slope_lower : ∀ x ∈ J, K⁻¹ ≤ |deriv f x|
  lip : ∀ x ∈ J, ∀ y ∈ J, |deriv f x - deriv f y| ≤ K * |x - y|
  taylor : ∀ x ∈ J, ∀ y ∈ J, |f y - f x - deriv f x * (y - x)| ≤ K * (y - x) ^ 2
  curvature : ∃ s : ℝ, |s| = 1 ∧ ∀ x ∈ J, ∀ y ∈ J,
    K⁻¹ / 2 * (y - x) ^ 2 ≤ s * (f y - f x - deriv f x * (y - x))

private theorem height_mul_width_of_three {i j K d ℓ : ℝ} {J : Set ℝ} {f : ℝ → ℝ}
    (L : RationalLine i j) (h : CurveBounds f J K) (hd : 0 < d) (hℓ : 0 < ℓ)
    {u v w p : ℝ} (hu : u ∈ J) (hv : v ∈ J) (hw : w ∈ J) (hp : p ∈ J)
    (huv : ℓ ≤ v - u) (hvw : ℓ ≤ w - v)
    (hgu : L.Q * |L.eval f u| ≤ 2 * d) (hgv : L.Q * |L.eval f v| ≤ 2 * d)
    (hgw : L.Q * |L.eval f w| ≤ 2 * d) (hgp : L.Q * |L.eval f p| ≤ 2 * d) :
    L.height f d p * ℓ ≤ 32 * K ^ 2 * d := by
  let δ := 2 * d / L.Q
  have hQ := L.Q_pos
  have hK := h.one_le
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hδ : 0 < δ := div_pos (by positivity) hQ
  have small {x : ℝ} (hx : L.Q * |L.eval f x| ≤ 2 * d) : |L.eval f x| ≤ δ :=
    (le_div_iff₀ hQ).mpr (by linarith only [hx])
  have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have larg : 4 * d ≤ 32 * K ^ 2 * d := by nlinarith [mul_le_mul_of_nonneg_right hKsq hd.le]
  by_cases hB : L.B = 0
  · have heq : L.eval f v - L.eval f u = L.A * (v - u) := by
      simp [RationalLine.eval, hB]; ring
    have hs : |(L.A : ℝ)| * ℓ ≤ 2 * δ := calc
      _ ≤ |(L.A : ℝ)| * (v - u) := mul_le_mul_of_nonneg_left huv (abs_nonneg _)
      _ = |L.eval f v - L.eval f u| := by rw [heq, abs_mul, abs_of_pos (hℓ.trans_le huv)]
      _ ≤ |L.eval f v| + |L.eval f u| := abs_sub _ _
      _ ≤ _ := by linarith only [small hgu, small hgv]
    have ht := mul_le_mul_of_nonneg_right hs hQ.le
    dsimp only [δ] at ht
    rw [mul_assoc 2 _ L.Q, div_mul_cancel₀ _ hQ.ne'] at ht
    simpa [RationalLine.height, RationalLine.slope, hB, max_eq_left (mul_nonneg hQ.le
      (abs_nonneg (L.A : ℝ)))] using (by linarith only [ht, larg] :
        L.Q * |(L.A : ℝ)| * ℓ ≤ 32 * K ^ 2 * d)
  have hb : 0 < |(L.B : ℝ)| := abs_pos.mpr (by exact_mod_cast hB)
  obtain ⟨s, hs, hcurv⟩ := h.curvature
  let t := if 0 < (L.B : ℝ) then s else -s
  have ht : |t| = 1 := by dsimp [t]; split <;> simpa using hs
  have htB : t * L.B = |(L.B : ℝ)| * s := by
    dsimp [t]
    split_ifs with hpos
    · rw [abs_of_pos hpos, mul_comm]
    · rw [abs_of_nonpos (le_of_not_gt hpos)]; ring
  let m := |(L.B : ℝ)| / K
  let M := |(L.B : ℝ)| * K
  let g (x : ℝ) := t * L.eval f x
  let g' (x : ℝ) := t * L.slope f x
  have hge (x : ℝ) : |g x| = |L.eval f x| := by simp [g, abs_mul, ht]
  have hge' (x : ℝ) : |g' x| = |L.slope f x| := by simp [g', abs_mul, ht]
  have htay (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
      m / 2 * (y - x) ^ 2 ≤ g y - g x - g' x * (y - x) := by
    have heq : g y - g x - g' x * (y - x) =
        t * L.B * (f y - f x - deriv f x * (y - x)) := by
      dsimp only [g, g', RationalLine.eval, RationalLine.slope]
      ring
    rw [heq, htB, mul_assoc]
    simpa only [m, div_eq_mul_inv, mul_assoc] using
      mul_le_mul_of_nonneg_left (hcurv x hx y hy) hb.le
  have hlip (x : ℝ) (hx : x ∈ J) (y : ℝ) (hy : y ∈ J) :
      |g' x - g' y| ≤ M * |x - y| := by
    have heq : g' x - g' y = t * (L.B * (deriv f x - deriv f y)) := by
      dsimp only [g', RationalLine.slope]; ring
    rw [heq, abs_mul, ht, one_mul, abs_mul]
    simpa [M, mul_assoc] using mul_le_mul_of_nonneg_left (h.lip x hx y hy) hb.le
  have hratio : M / m = K ^ 2 := by
    dsimp only [M, m]
    field_simp
  obtain ⟨hm, hE⟩ := three_sublevel_points (div_pos hb hKpos) (mul_nonneg hb.le hKpos.le)
    hδ.le hℓ htay hlip hu hv hw hp huv hvw ((hge u).trans_le (small hgu))
    ((hge v).trans_le (small hgv)) ((hge w).trans_le (small hgw)) ((hge p).trans_le (small hgp))
  rw [hge', hratio] at hE
  have hδQ : δ * L.Q = 2 * d := div_mul_cancel₀ _ hQ.ne'
  have hlin := mul_le_mul_of_nonneg_right hE hQ.le
  rw [mul_assoc (2 + _) δ L.Q, hδQ] at hlin
  rw [RationalLine.height, max_mul_of_nonneg _ _ hℓ.le, max_le_iff]
  constructor
  · have hk : d ≤ K ^ 2 * d := by simpa using mul_le_mul_of_nonneg_right hKsq hd.le
    linarith only [hlin, hk, hd.le]
  · have hmK := mul_le_mul_of_nonneg_right hm hKpos.le
    have hmk : m * K = |(L.B : ℝ)| := div_mul_cancel₀ _ hKpos.ne'
    rw [mul_right_comm, hmk] at hmK
    have hmQ := mul_le_mul_of_nonneg_right hmK hQ.le
    have hval : 4 * δ * K * L.Q = 8 * K * d := by linear_combination 4 * K * hδQ
    rw [hval] at hmQ
    have hsq := Real.sq_sqrt (mul_nonneg (mul_nonneg hd.le hQ.le) hb.le)
    have hcomp : 8 * K ≤ (32 * K ^ 2) ^ 2 := by
      nlinarith only [sq_nonneg (K - 1), hK, hKsq, sq_nonneg (K ^ 2 - 1)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hsq, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hmQ hd.le,
      mul_le_mul_of_nonneg_right hcomp (sq_nonneg d)]

private theorem incident_of_small_eval {f : ℝ → ℝ} {i j d x : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (L P : RationalLine i j) (hq : L.q ≤ P.q) (hx : x ∈ nearRational f i j d P.q P.p P.r)
    (hsmall : P.Q * |L.eval f x| + 2 * d < 1) : L.A * P.p + L.B * P.r + L.C * P.q = 0 := by
  let N := L.A * P.p + L.B * P.r + L.C * P.q
  have hclose : |P.Q * L.eval f x - (N : ℝ)| ≤ 2 * d := incidence_error hi hj L P hq hx
  have hab : |(N : ℝ)| < 1 := calc
    _ = |P.Q * L.eval f x - (P.Q * L.eval f x - N)| := by rw [sub_sub_cancel]
    _ ≤ |P.Q * L.eval f x| + |P.Q * L.eval f x - N| := abs_sub _ _
    _ < 1 := by rw [abs_mul, abs_of_pos P.Q_pos]; linarith only [hclose, hsmall]
  have hint : |N| < 1 := by exact_mod_cast hab
  change N = 0
  exact abs_eq_zero.mp (le_antisymm (by omega) (abs_nonneg _))

/- Small integer minors make parallel lines coincide. For nonparallel lines, the determinant
gives a denominator for their intersection and Cramer's rule controls its two coordinate errors. -/
private theorem incident_or_near_intersection {f : ℝ → ℝ} {i j x d Z : ℝ}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : 0 < d) (L P : RationalLine i j)
    (ha : |(L.A : ℝ) * P.eval f x - (P.A : ℝ) * L.eval f x| ≤ d / Z ^ j)
    (hb : |(P.B : ℝ) * L.eval f x - (L.B : ℝ) * P.eval f x| ≤ d / Z ^ i)
    (hdA : d / Z ^ j < 1) (hdB : d / Z ^ i < 1)
    (hdet : |(L.A : ℝ) * P.B - (P.A : ℝ) * L.B| ≤ Z) :
    L.A * P.p + L.B * P.r + L.C * P.q = 0 ∨
      ∃ (q : ℕ) (p r : ℤ), 0 < q ∧ (q : ℝ) = |(L.A : ℝ) * P.B - (P.A : ℝ) * L.B| ∧
        x ∈ nearRational f i j d q p r := by
  by_cases h : L.A * P.B - P.A * L.B = 0
  · left
    have hh : (L.A : ℝ) * P.B - (P.A : ℝ) * L.B = 0 := by exact_mod_cast h
    have heqA : (L.A : ℝ) * P.eval f x - (P.A : ℝ) * L.eval f x =
        L.A * (P.C : ℝ) - P.A * (L.C : ℝ) := by
      dsimp [RationalLine.eval]; linear_combination f x * hh
    have heqB : (P.B : ℝ) * L.eval f x - (L.B : ℝ) * P.eval f x =
        P.B * (L.C : ℝ) - L.B * (P.C : ℝ) := by
      dsimp [RationalLine.eval]; linear_combination x * hh
    rw [heqA] at ha
    rw [heqB] at hb
    have hA : |L.A * P.C - P.A * L.C| < 1 := by exact_mod_cast ha.trans_lt hdA
    have hB : |P.B * L.C - L.B * P.C| < 1 := by exact_mod_cast hb.trans_lt hdB
    have hA' := abs_lt.mp hA
    have hB' := abs_lt.mp hB
    have ha₀ : L.A * P.C - P.A * L.C = 0 := by omega
    have hb₀ : P.B * L.C - L.B * P.C = 0 := by omega
    rcases P.nonzero with hPA | hPB
    · apply (mul_eq_zero.mp (_ : P.A * (L.A * P.p + L.B * P.r + L.C * P.q) = 0)).resolve_left hPA
      linear_combination L.A * P.incident - P.r * h - P.q * ha₀
    · apply (mul_eq_zero.mp (_ : P.B * (L.A * P.p + L.B * P.r + L.C * P.q) = 0)).resolve_left hPB
      linear_combination L.B * P.incident + P.p * h + P.q * hb₀
  · right
    obtain ⟨q, p, r, hq, hqD, hF⟩ := rational_intersection L.A L.B L.C P.A P.B P.C h
    have hqZ := hqD.trans_le hdet
    obtain ⟨hx, hy⟩ := hF x (f x)
    have coord {s y : ℝ} {m : ℤ} (hs : 0 ≤ s) (hy : |(q : ℝ) * y - m| ≤ d / Z ^ s) :
        |y - (m : ℝ) / q| ≤ d / (q : ℝ) ^ (1 + s) := by
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have heq : y - (m : ℝ) / q = ((q : ℝ) * y - m) / q := by field_simp
      rw [heq, abs_div, abs_of_pos hq', Real.rpow_add hq', Real.rpow_one, ← div_div, div_right_comm]
      exact div_le_div_of_nonneg_right (hy.trans (div_le_div_of_nonneg_left hd.le
        (Real.rpow_pos_of_pos hq' _) (Real.rpow_le_rpow hq'.le hqZ hs))) hq'.le
    exact ⟨q, p, r, hq, hqD, coord hi (hx.trans_le hb), coord hj (hy.trans_le ha)⟩

private theorem height_controls {i j d x H : ℝ} {f : ℝ → ℝ} (L : RationalLine i j)
    (hd : 0 < d) (h : L.height f d x ≤ H) :
    L.Q * |L.slope f x| ≤ H ∧ L.Q * |(L.B : ℝ)| ≤ H ^ 2 / d := by
  have hs : Real.sqrt (d * L.Q * |(L.B : ℝ)|) ≤ H := (le_max_right ..).trans h
  refine ⟨(le_max_left ..).trans h, (le_div_iff₀ hd).mpr ?_⟩
  have hs' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hd.le L.Q_pos.le) (abs_nonneg _))] at hs'
  linarith only [hs']

private theorem determinant_bound {i j d K x y H Y : ℝ} {J : Set ℝ} {f : ℝ → ℝ}
    (L P : RationalLine i j) (h : CurveBounds f J K) (hd : 0 < d) (hY : 0 ≤ Y)
    (hx : x ∈ J) (hy : y ∈ J) (hL : L.height f d x ≤ H) (hP : P.height f d y ≤ H)
    (hcoeff : (|(L.B : ℝ)| ≤ Y * P.Q ∧ |(P.B : ℝ)| ≤ Y * L.Q) ∨
      (|(L.A : ℝ)| ≤ Y * P.Q ∧ |(P.A : ℝ)| ≤ Y * L.Q)) :
    |(L.A : ℝ) * P.B - (P.A : ℝ) * L.B| ≤
      K * (2 * Y * H + Y * (H ^ 2 / d) * K * |x - y|) := by
  let D := (L.A : ℝ) * P.B - (P.A : ℝ) * L.B
  obtain ⟨hE, -⟩ := height_controls L hd hL
  obtain ⟨hE', hB⟩ := height_controls P hd hP
  have hK := h.one_le
  have hKpos := zero_lt_one.trans_le hK
  have est {c₁ c₂ : ℝ} (hc₁ : |c₁| ≤ Y * P.Q) (hc₂ : |c₂| ≤ Y * L.Q) :
      |c₁ * P.slope f y - c₂ * L.slope f x + c₁ * P.B * (deriv f x - deriv f y)| ≤
        2 * Y * H + Y * (H ^ 2 / d) * K * |x - y| := by
    have hs {a b Q : ℝ} (ha : |a| ≤ Y * Q) (hb : Q * |b| ≤ H) : |a * b| ≤ Y * H := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hb hY)
    have hr : |c₁ * (P.B : ℝ)| ≤ Y * (H ^ 2 / d) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)).trans
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hB hY)
    have h₁ := abs_add_le (c₁ * P.slope f y - c₂ * L.slope f x)
      (c₁ * P.B * (deriv f x - deriv f y))
    have h₂ := abs_sub (c₁ * P.slope f y) (c₂ * L.slope f x)
    rw [abs_mul (c₁ * P.B)] at h₁
    have h₃ := mul_le_mul hr (h.lip x hx y hy) (abs_nonneg _)
      (mul_nonneg hY (div_nonneg (sq_nonneg _) hd.le))
    linarith only [h₁, h₂, h₃, hs hc₁ hE', hs hc₂ hE]
  rcases hcoeff with ⟨hb, hb'⟩ | ⟨ha, ha'⟩
  · have heq : (L.B : ℝ) * P.slope f y - (P.B : ℝ) * L.slope f x +
        (L.B : ℝ) * P.B * (deriv f x - deriv f y) = -D := by
      dsimp [RationalLine.slope, D]; ring
    have hh := est hb hb'
    rw [heq, abs_neg] at hh
    exact hh.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hh) hK)
  · have heq : (L.A : ℝ) * P.slope f y - (P.A : ℝ) * L.slope f x +
        (L.A : ℝ) * P.B * (deriv f x - deriv f y) = D * deriv f x := by
      dsimp [RationalLine.slope, D]; ring
    have hh := est ha ha'
    rw [heq, abs_mul] at hh
    have hunit : 1 ≤ |deriv f x| * K := (div_le_iff₀ hKpos).mp (by
      simpa only [one_div] using h.slope_lower x hx)
    have hh' := mul_le_mul_of_nonneg_left hh hKpos.le
    nlinarith only [hh', mul_le_mul_of_nonneg_left hunit (abs_nonneg D)]

private theorem rpow_ratio_bound {a b Z V S i j : ℝ} (hZ : 0 < Z) (hV : 0 < V)
    (hS : 1 ≤ S) (hi : 0 ≤ i) (hj : 0 ≤ j) (hij : i + j = 1) (ha : 0 ≤ a)
    (hlo : V * Z ≤ b) (hhi : a ≤ S * b) :
    a ^ i ≤ (S / V ^ j / Z ^ j) * b := by
  have hb : 0 < b := (mul_pos hV hZ).trans_le hlo
  have hSi : S ^ i ≤ S := by
    simpa using Real.rpow_le_rpow_of_exponent_le hS (by linarith : i ≤ 1)
  have h₁ : a ^ i ≤ S * b ^ i := calc
    _ ≤ (S * b) ^ i := Real.rpow_le_rpow ha hhi hi
    _ = S ^ i * b ^ i := Real.mul_rpow (zero_le_one.trans hS) hb.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hSi (Real.rpow_nonneg hb.le _)
  have h₂ : V ^ j * Z ^ j ≤ b ^ j := by
    rw [← Real.mul_rpow hV.le hZ.le]
    exact Real.rpow_le_rpow (mul_nonneg hV.le hZ.le) hlo hj
  have hp : b ^ i * b ^ j = b := by rw [← Real.rpow_add hb, hij, Real.rpow_one]
  have he := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have heq : S * b ^ i * b ^ j = S * b := by rw [mul_assoc, hp]
  rw [heq] at he
  rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact he

private theorem height_range {i j d K x : ℝ} {f : ℝ → ℝ} (L : RationalLine i j)
    (hd : 0 < d) (hd' : d ≤ 1) (hK : 1 ≤ K) (hf : |deriv f x| ≤ K)
    (hi : 0 ≤ i) :
    d * L.Q ≤ (L.height f d x) ^ 2 ∧ L.height f d x ≤ (K + 1) * L.Q ^ (1 + max i j) := by
  have hQ : 1 ≤ L.Q := by exact_mod_cast L.q_pos
  have hQ' := L.Q_pos
  have hH : 0 ≤ L.height f d x := (Real.sqrt_nonneg _).trans (le_max_right ..)
  have hpow := Real.one_le_rpow hQ (hi.trans (le_max_left i j))
  have hA := L.boundA.trans (Real.rpow_le_rpow_of_exponent_le hQ (le_max_left i j))
  have hB := L.boundB.trans (Real.rpow_le_rpow_of_exponent_le hQ (le_max_right i j))
  constructor
  · by_cases hb : L.B = 0
    · have ha : L.A ≠ 0 := L.nonzero.resolve_right (not_not.mpr hb)
      have ha' : (1 : ℝ) ≤ |(L.A : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |L.A| by have := abs_pos.mpr ha; omega)
      have hs : L.Q ≤ L.height f d x := calc
        _ ≤ L.Q * |(L.A : ℝ)| := le_mul_of_one_le_right hQ'.le ha'
        _ = L.Q * |L.slope f x| := by simp [RationalLine.slope, hb]
        _ ≤ _ := le_max_left ..
      have hH1 := hQ.trans hs
      have hsquare : L.height f d x ≤ (L.height f d x) ^ 2 := by
        nlinarith [sq_nonneg (L.height f d x - 1)]
      exact (mul_le_of_le_one_left hQ'.le hd').trans (hs.trans hsquare)
    · have hb' : (1 : ℝ) ≤ |(L.B : ℝ)| := by
        exact_mod_cast (show (1 : ℤ) ≤ |L.B| by have := abs_pos.mpr hb; omega)
      have h₁ := (height_controls L hd (le_refl (L.height f d x))).2
      have h₂ := (le_div_iff₀ hd).mp h₁
      nlinarith only [h₂, le_mul_of_one_le_right (mul_nonneg hd.le hQ'.le) hb']
  · rw [Real.rpow_add hQ', Real.rpow_one, RationalLine.height, max_le_iff]
    constructor
    · have hE : |L.slope f x| ≤ L.Q ^ max i j * (K + 1) := by
        have h := abs_add_le (L.A : ℝ) ((L.B : ℝ) * deriv f x)
        rw [abs_mul] at h
        change |(L.A : ℝ) + L.B * deriv f x| ≤ _
        linarith only [h, hA, mul_le_mul hB hf (abs_nonneg _) (by positivity)]
      simpa only [mul_left_comm, mul_comm, mul_assoc] using mul_le_mul_of_nonneg_left hE hQ'.le
    · have hprod : 1 ≤ L.Q * L.Q ^ max i j := one_le_mul_of_one_le_of_one_le hQ hpow
      calc
        _ ≤ Real.sqrt (L.Q * L.Q ^ max i j) := Real.sqrt_le_sqrt <|
          mul_le_mul (mul_le_of_le_one_left hQ'.le hd') hB (abs_nonneg _) hQ'.le
        _ ≤ L.Q * L.Q ^ max i j := (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hprod, by
          nlinarith [sq_nonneg (L.Q * L.Q ^ max i j - 1)]⟩)
        _ ≤ _ := le_mul_of_one_le_left (zero_le_one.trans hprod) (by linarith)

private theorem eval_bound_in_cell {i j d x y K H U r : ℝ} {J : Set ℝ} {f : ℝ → ℝ}
    (L : RationalLine i j) (h : CurveBounds f J K) (hd : 0 < d) (hH : 0 < H)
    (hU : 0 < U) (hr : 1 ≤ r) (hx : x ∈ J) (hy : y ∈ J)
    (hdist : |y - x| ≤ U * d * r / H) (hL : L.height f d x ≤ 64 * H)
    (hsmall : L.Q * |L.eval f x| ≤ 2 * d) :
    L.Q * |L.eval f y| ≤ (2 + 64 * U + 4096 * K * U ^ 2) * d * r ^ 2 := by
  have h₀ : 0 ≤ L.height f d x := (Real.sqrt_nonneg _).trans (le_max_right ..)
  have hK := zero_le_one.trans h.one_le
  have h₁ := mul_le_mul hL hdist (abs_nonneg _) (by positivity)
  have h₂ : (y - x) ^ 2 ≤ (U * d * r / H) ^ 2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hdist 2
  have h₃ := mul_le_mul (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hL 2) hK) hd.le) h₂
    (sq_nonneg _) (by positivity)
  have heq : K * (64 * H) ^ 2 / d * (U * d * r / H) ^ 2 = 4096 * K * U ^ 2 * d * r ^ 2 := by
    field_simp; ring
  have heq' : 64 * H * (U * d * r / H) = 64 * U * d * r := by field_simp
  rw [heq] at h₃
  rw [heq'] at h₁
  have hr' : r ≤ r ^ 2 := by nlinarith [sq_nonneg (r - 1)]
  linarith only [eval_taylor_bound L f hd (h.taylor x hx y hy) hsmall, h₁, h₃,
    mul_le_mul_of_nonneg_left (hr.trans hr') hd.le,
    mul_le_mul_of_nonneg_left hr' (mul_nonneg hU.le hd.le)]

private theorem cross_bound {c₁ c₂ F₁ F₂ q₁ q₂ β T : ℝ}
    (hβ : 0 ≤ β) (hc₁ : |c₁| ≤ β * q₂) (hc₂ : |c₂| ≤ β * q₁)
    (hf₁ : q₁ * |F₁| ≤ T) (hf₂ : q₂ * |F₂| ≤ T) :
    |c₁ * F₂ - c₂ * F₁| ≤ 2 * β * T := by
  have hs {c q F : ℝ} (hc : |c| ≤ β * q) (hf : q * |F| ≤ T) : |c * F| ≤ β * T := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hf hβ)
  exact (abs_sub _ _).trans (by linarith only [hs hc₁ hf₂, hs hc₂ hf₁])

private theorem incident_or_earlier_rectangle {i j x y d K Z H V C U r : ℝ}
    {J : Set ℝ} {f : ℝ → ℝ} (L P : RationalLine i j) (h : CurveBounds f J K)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hd : 0 < d) (hZ : 0 < Z) (hH : 0 < H)
    (hU : 0 < U) (hV : 1 ≤ V) (hr : 1 ≤ r)
    (hHZ : Z * Z ^ max i j = H)
    (hC₁ : 2 * (2 + 64 * U + 4096 * K * U ^ 2) ≤ C)
    (hC₂ : V * K * (128 + 4096 * K * U) ≤ C)
    (hdA : d / Z ^ j < 1) (hdB : d / Z ^ i < 1)
    (hx : x ∈ J) (hy : y ∈ J) (hdist : |x - y| ≤ U * d * r / H)
    (hfx : L.Q * |L.eval f x| ≤ 2 * d) (hfy : P.Q * |P.eval f y| ≤ 2 * d)
    (hL : L.height f d x ≤ 64 * H) (hP : P.height f d y ≤ 64 * H)
    (hA : |(L.A : ℝ)| ≤ (1 / (C * r ^ 2 * Z ^ j)) * P.Q ∧
      |(P.A : ℝ)| ≤ (1 / (C * r ^ 2 * Z ^ j)) * L.Q)
    (hB : |(L.B : ℝ)| ≤ (1 / (C * r ^ 2 * Z ^ i)) * P.Q ∧
      |(P.B : ℝ)| ≤ (1 / (C * r ^ 2 * Z ^ i)) * L.Q) :
    L.A * P.p + L.B * P.r + L.C * P.q = 0 ∨
      ∃ (q : ℕ) (p r' : ℤ), 0 < q ∧ (q : ℝ) ≤ Z / (V * r) ∧
        x ∈ nearRational f i j d q p r' := by
  let T := 2 + 64 * U + 4096 * K * U ^ 2
  have hr' := zero_lt_one.trans_le hr
  have hK := zero_lt_one.trans_le h.one_le
  have hV' := zero_lt_one.trans_le hV
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := (mul_pos (by norm_num : (0 : ℝ) < 2) hT).trans_le hC₁
  have bound (s : ℝ) : 2 * (1 / (C * r ^ 2 * Z ^ s)) * (T * d * r ^ 2) ≤ d / Z ^ s := by
    have hs := Real.rpow_pos_of_pos hZ s
    field_simp
    exact hC₁
  have hx' : L.Q * |L.eval f x| ≤ T * d * r ^ 2 := by
    apply eval_bound_in_cell L h hd hH hU hr hx hx _ hL hfx
    rw [sub_self, abs_zero]; positivity
  have hy' := eval_bound_in_cell P h hd hH hU hr hy hx hdist hP hfy
  change P.Q * |P.eval f x| ≤ T * d * r ^ 2 at hy'
  have ha := (cross_bound (by positivity) hA.1 hA.2 hx' hy').trans (bound j)
  have hb := (cross_bound (by positivity) hB.2 hB.1 hy' hx').trans (bound i)
  let Y := 1 / (C * r ^ 2 * Z ^ max i j)
  have hc : (|(L.B : ℝ)| ≤ Y * P.Q ∧ |(P.B : ℝ)| ≤ Y * L.Q) ∨
      (|(L.A : ℝ)| ≤ Y * P.Q ∧ |(P.A : ℝ)| ≤ Y * L.Q) := by
    rcases le_total i j with hle | hle
    · exact Or.inr (by simpa only [Y, max_eq_right hle] using hA)
    · exact Or.inl (by simpa only [Y, max_eq_left hle] using hB)
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hdet := determinant_bound L P h hd hY.le hx hy hL hP hc
  have h₁ : |(L.A : ℝ) * P.B - (P.A : ℝ) * L.B| ≤
      K * (2 * Y * (64 * H) + Y * ((64 * H) ^ 2 / d) * K * (U * d * r / H)) :=
    hdet.trans (by gcongr)
  have heq : K * (2 * Y * (64 * H) + Y * ((64 * H) ^ 2 / d) * K * (U * d * r / H)) =
      K * (128 + 4096 * K * U * r) * Z / (C * r ^ 2) := by
    dsimp only [Y]
    rw [← hHZ]
    field_simp
    ring
  rw [heq] at h₁
  have h₂ : K * (128 + 4096 * K * U * r) * Z / (C * r ^ 2) ≤ Z / (V * r) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_right hC₂ (by positivity : 0 ≤ Z * r ^ 2)
    have h' := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 128 * V * K * Z * r)
    linarith only [h, h']
  have hD := h₁.trans h₂
  have hDZ : |(L.A : ℝ) * P.B - (P.A : ℝ) * L.B| ≤ Z :=
    hD.trans (div_le_self hZ.le (one_le_mul_of_one_le_of_one_le hV hr))
  rcases incident_or_near_intersection hi hj hd L P ha hb hdA hdB hDZ with hI | ⟨q, p, r', hq,
    hqd, hxr⟩
  · exact Or.inl hI
  · exact Or.inr ⟨q, p, r', hq, hqd.trans_le hD, hxr⟩

private noncomputable abbrev widthFactor (K : ℝ) := 64 * K ^ 2
private noncomputable abbrev parentFactor (K : ℝ) := 64 * widthFactor K
private noncomputable abbrev evalFactor (K : ℝ) :=
  2 + 64 * parentFactor K + 4096 * K * (parentFactor K) ^ 2
private noncomputable abbrev denomFactor (K : ℝ) := 2 * (K + 1)
private noncomputable abbrev ratioFactor (K : ℝ) :=
  2 * evalFactor K + denomFactor K * K * (128 + 4096 * K * parentFactor K)

/- Stage `n` groups heights between `H n` and `64 * H n`. The index `m ≤ n` sorts these
points by denominator and selects the ancestor interval charged for their exclusion. -/
private structure Scales (i j K : ℝ) where
  ε : ℝ
  S : ℝ
  M : ℝ
  pos : 0 < ε
  small : ε < 1
  base : 4096 ≤ S
  growth : 4096 ≤ S ^ min i j
  start : 4096 ≤ M * ε
  decay : ratioFactor K * S ≤ M ^ min i j
  comparable : (K + 1) * M * S * evalFactor K * ε ^ 2 + 2 * ε ^ 2 < 1

private noncomputable abbrev Scales.H {i j K : ℝ} (G : Scales i j K) (n : ℕ) :=
  G.ε * 64 ^ n

private noncomputable abbrev Scales.Z {i j K : ℝ} (G : Scales i j K) (n : ℕ) :=
  (G.H n) ^ (1 + max i j)⁻¹

private noncomputable abbrev Scales.w {i j K : ℝ} (G : Scales i j K) (n : ℕ) :=
  parentFactor K * G.ε / 64 ^ n

private def inBand {i j K : ℝ} (G : Scales i j K) (L : RationalLine i j)
    (f : ℝ → ℝ) (x : ℝ) (n m : ℕ) : Prop :=
  G.H n ≤ L.height f (G.ε ^ 2) x ∧ L.height f (G.ε ^ 2) x < 64 * G.H n ∧
    L.Q ≤ G.M * G.S ^ (n - m + 1) * G.Z n ∧
    (m < n → G.M * G.S ^ (n - m) * G.Z n ≤ L.Q)

private def excluded {i j K : ℝ} (G : Scales i j K) (f : ℝ → ℝ) (n m : ℕ) : Set ℝ :=
  {x | ∃ L : RationalLine i j, x ∈ nearRational f i j (G.ε ^ 2) L.q L.p L.r ∧ inBand G L f x n m}

private theorem exists_scales {i j K l : ℝ} (hi : 0 < i) (hj : 0 < j) (hK : 1 ≤ K)
    (hl : 0 < l) : ∃ G : Scales i j K, G.w 0 ≤ l := by
  let t := min i j
  have ht : 0 < t := lt_min hi hj
  have hk := zero_lt_one.trans_le hK
  let S := max 4096 ((4096 : ℝ) ^ t⁻¹)
  have hS : 4096 ≤ S := le_max_left ..
  have hS' : 0 < S := by linarith
  have hgrowth : 4096 ≤ S ^ t := by
    apply (Real.rpow_inv_le_iff_of_pos (by norm_num) hS'.le ht).mp
    exact le_max_right ..
  let B := max 4096 ((ratioFactor K * S) ^ t⁻¹)
  have hB : 4096 ≤ B := le_max_left ..
  have hB' : 0 < B := by linarith
  have hC : 0 < ratioFactor K := by
    dsimp [ratioFactor, evalFactor, parentFactor, widthFactor, denomFactor]
    positivity
  have hdecay : ratioFactor K * S ≤ B ^ t :=
    (Real.rpow_inv_le_iff_of_pos (mul_pos hC hS').le hB'.le ht).mp (le_max_right ..)
  let A := (K + 1) * B * S * evalFactor K
  have hA : 0 < A := by dsimp [A, evalFactor, parentFactor, widthFactor]; positivity
  have hU : 0 < parentFactor K := by dsimp [parentFactor, widthFactor]; positivity
  let ε := min (l / parentFactor K) (1 / (A + 4))
  have hε : 0 < ε := lt_min (div_pos hl hU) (one_div_pos.mpr (by linarith))
  have h₁ : ε * (A + 4) ≤ 1 := (le_div_iff₀ (by linarith)).mp (min_le_right ..)
  have hsmall : ε < 1 := by nlinarith [mul_pos hA hε]
  let M := B / ε
  have hM : B ≤ M := le_div_self hB'.le hε hsmall.le
  have hMε : M * ε = B := div_mul_cancel₀ _ hε.ne'
  refine ⟨⟨ε, S, M, hε, hsmall, hS, hgrowth, hB.trans_eq hMε.symm,
    hdecay.trans (Real.rpow_le_rpow hB'.le hM ht.le), ?_⟩, ?_⟩
  · have heq : (K + 1) * M * S * evalFactor K * ε ^ 2 = A * ε := by
      dsimp only [A]; linear_combination (K + 1) * S * evalFactor K * ε * hMε
    rw [heq]
    nlinarith only [h₁, hε, mul_lt_mul_of_pos_right hsmall hε]
  · simpa only [Scales.w, pow_zero, div_one, mul_comm] using
      (le_div_iff₀ hU).mp (min_le_left (l / parentFactor K) (1 / (A + 4)))

private theorem scale_root_bounds {i j K : ℝ} (G : Scales i j K) (hi : 0 < i) (n : ℕ) :
    G.ε ≤ G.Z n ∧ (G.Z n) ^ (1 + max i j) = G.H n := by
  have hε := G.pos
  have hε' := G.small
  have hs := hi.trans_le (le_max_left i j)
  have hexp : 0 < 1 + max i j := by linarith
  have hH : 0 < G.H n := mul_pos hε (by positivity)
  have hz := Real.rpow_pos_of_pos hH (1 + max i j)⁻¹
  change 0 < G.Z n at hz
  have heq : (G.Z n) ^ (1 + max i j) = G.H n := Real.rpow_inv_rpow hH.le hexp.ne'
  refine ⟨(Real.rpow_le_rpow_iff hε.le hz.le hexp).mp ?_, heq⟩
  rw [heq, Real.rpow_add hε, Real.rpow_one]
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_one hε.le hε'.le hs.le).trans
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 64))) hε.le

private theorem band_exists {i j K : ℝ} (G : Scales i j K) (hi : 0 < i) {f : ℝ → ℝ}
    (L : RationalLine i j) (x : ℝ) (hK : 1 ≤ K) (hx : |deriv f x| ≤ K) :
    ∃ n m, m ≤ n ∧ inBand G L f x n m := by
  have hε := G.pos
  have hε' := G.small
  have hS := G.base
  have hS' : 1 ≤ G.S := by linarith
  have hM' := G.start
  have hM : 0 < G.M := pos_of_mul_pos_left (by linarith : 0 < G.M * G.ε) hε.le
  have hQ : 1 ≤ L.Q := by exact_mod_cast L.q_pos
  obtain ⟨hlow, -⟩ := height_range L (sq_pos_of_pos hε) (by
    nlinarith [mul_le_mul_of_nonneg_left hε'.le hε.le]) hK hx hi.le
  have hH : 0 ≤ L.height f (G.ε ^ 2) x := (Real.sqrt_nonneg _).trans (le_max_right ..)
  have hl : G.ε ≤ L.height f (G.ε ^ 2) x := le_of_sq_le_sq (by
    linarith only [hlow, le_mul_of_one_le_right (sq_nonneg G.ε) hQ]) hH
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near ((le_div_iff₀ hε).mpr (by simpa using hl))
    (by norm_num : (1 : ℝ) < 64)
  have h₁ : G.H n ≤ L.height f (G.ε ^ 2) x := by
    simpa only [Scales.H, mul_comm] using (le_div_iff₀ hε).mp hn
  have h₂ : L.height f (G.ε ^ 2) x < 64 * G.H n := by
    simpa only [Scales.H, pow_succ, mul_comm, mul_assoc, mul_left_comm] using
      (div_lt_iff₀ hε).mp hn'
  have hZ := (scale_root_bounds G hi n).1
  have huge : L.Q ≤ (4096 : ℝ) ^ (n + 1) := by
    have hh := pow_le_pow_left₀ hH h₂.le 2
    have he : (64 * G.H n) ^ 2 = G.ε ^ 2 * (4096 : ℝ) ^ (n + 1) := by
      rw [Scales.H, pow_succ (4096 : ℝ), mul_pow, mul_pow, ← pow_mul, Nat.mul_comm,
        pow_mul]; norm_num; ring
    exact le_of_mul_le_mul_left (by simpa only [he] using hlow.trans hh) (sq_pos_of_pos hε)
  have endBand : L.Q ≤ G.M * G.S ^ (n + 1) * G.Z n := calc
    _ ≤ (4096 : ℝ) ^ (n + 1) := huge
    _ ≤ G.S ^ (n + 1) := pow_le_pow_left₀ (by norm_num) hS _
    _ ≤ _ := by
      have hz : 1 ≤ G.M * G.Z n := (by linarith : 1 ≤ G.M * G.ε).trans
        (mul_le_mul_of_nonneg_left hZ hM.le)
      nlinarith only [le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hS') (n + 1)) hz]
  let prop (k : ℕ) := L.Q ≤ G.M * G.S ^ (k + 1) * G.Z n
  have hex : ∃ k, prop k := ⟨n, endBand⟩
  classical
  let k := Nat.find hex
  have hk : k ≤ n := Nat.find_min' hex endBand
  refine ⟨n, n - k, Nat.sub_le .., h₁, h₂, ?_, ?_⟩
  · simpa only [Nat.sub_sub_self hk] using (Nat.find_spec hex : prop k)
  · intro hm
    rw [Nat.sub_sub_self hk]
    have hk' : k - 1 < k := by omega
    have hh : ¬ prop (k - 1) := Nat.find_min hex hk'
    simpa only [prop, Nat.sub_add_cancel (by omega : 1 ≤ k)] using le_of_not_ge hh

private theorem coeff_in_band {i j K : ℝ} (G : Scales i j K) (hi : 0 < i) (hj : 0 < j)
    (hij : i + j = 1) (hK : 1 ≤ K) {f : ℝ → ℝ} {x y : ℝ} {n m : ℕ}
    (hm : m < n) (L P : RationalLine i j) (hL : inBand G L f x n m) (hP : inBand G P f y n m) :
    |(L.A : ℝ)| ≤ 1 / (ratioFactor K * ((64 : ℝ) ^ (n - m)) ^ 2 * (G.Z n) ^ j) * P.Q ∧
    |(L.B : ℝ)| ≤ 1 / (ratioFactor K * ((64 : ℝ) ^ (n - m)) ^ 2 * (G.Z n) ^ i) * P.Q := by
  let k := n - m
  have hε := G.pos
  have hS : 1 ≤ G.S := by linarith [G.base]
  have hM : 1 ≤ G.M := by
    have h₀ : 0 < G.M := pos_of_mul_pos_left (by linarith [G.start] : 0 < G.M * G.ε) hε.le
    linarith [G.start, mul_lt_mul_of_pos_left G.small h₀]
  have hZ := hε.trans_le (scale_root_bounds G hi n).1
  have hK' := zero_lt_one.trans_le hK
  have hC : 0 < ratioFactor K := by
    dsimp [ratioFactor, evalFactor, parentFactor, widthFactor, denomFactor]; positivity
  have hlo := hP.2.2.2 hm
  have hhi : L.Q ≤ G.S * P.Q := calc
    _ ≤ G.M * G.S ^ (k + 1) * G.Z n := hL.2.2.1
    _ = G.S * (G.M * G.S ^ k * G.Z n) := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (zero_le_one.trans hS)
  have hrule {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : min i j ≤ b) (hab : a + b = 1) :
      L.Q ^ a ≤ 1 / (ratioFactor K * ((64 : ℝ) ^ k) ^ 2 * (G.Z n) ^ b) * P.Q := by
    have hV : 0 < G.M * G.S ^ k :=
      mul_pos (zero_lt_one.trans_le hM) (pow_pos (zero_lt_one.trans_le hS) _)
    have h := rpow_ratio_bound hZ hV hS ha.le hb.le hab L.Q_pos.le hlo hhi
    have hpow : ((G.S ^ k) : ℝ) ^ b = (G.S ^ b) ^ k := by
      rw [← Real.rpow_natCast_mul (zero_le_one.trans hS), mul_comm,
        Real.rpow_mul_natCast (zero_le_one.trans hS)]
    have hk : ((64 : ℝ) ^ k) ^ 2 = (4096 : ℝ) ^ k := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    have hMpow := G.decay.trans (Real.rpow_le_rpow_of_exponent_le hM ht)
    have hSpow := G.growth.trans (Real.rpow_le_rpow_of_exponent_le hS ht)
    have hprod : ratioFactor K * G.S * ((64 : ℝ) ^ k) ^ 2 ≤ (G.M * G.S ^ k) ^ b := by
      rw [Real.mul_rpow (zero_le_one.trans hM) (pow_nonneg (zero_le_one.trans hS) k), hpow, hk]
      exact mul_le_mul hMpow (pow_le_pow_left₀ (by norm_num) hSpow k) (by positivity)
        (Real.rpow_nonneg (zero_le_one.trans hM) _)
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ P.Q_pos.le
    have hz := Real.rpow_pos_of_pos hZ b
    have hv := Real.rpow_pos_of_pos hV b
    field_simp
    linarith only [hprod]
  exact ⟨L.boundA.trans (hrule hi hj (min_le_right ..) hij),
    L.boundB.trans (hrule hj hi (min_le_left ..) ((add_comm j i).trans hij))⟩

private theorem width_identity {i j K : ℝ} (G : Scales i j K) {m n : ℕ} (hm : m ≤ n) :
    G.w m = parentFactor K * G.ε ^ 2 * (64 : ℝ) ^ (n - m) / G.H n := by
  have hε := G.pos
  change _ / (64 : ℝ) ^ m = _ / (G.ε * 64 ^ n)
  have hp : (64 : ℝ) ^ m * 64 ^ (n - m) = 64 ^ n := by rw [← pow_add, Nat.add_sub_of_le hm]
  rw [← hp]
  field_simp

private theorem earlier_height {i j K : ℝ} (G : Scales i j K) (hi : 0 < i)
    {f : ℝ → ℝ} {m n : ℕ} (hm : m ≤ n) {x : ℝ} (hK : 1 ≤ K) (hx : |deriv f x| ≤ K)
    (L : RationalLine i j) (hq : L.Q ≤ G.Z n / (denomFactor K * (64 : ℝ) ^ (n - m))) :
    L.height f (G.ε ^ 2) x < G.H m := by
  have hε := G.pos
  have hε' := G.small
  have hk := zero_lt_one.trans_le hK
  have hs := hi.trans_le (le_max_left i j)
  let r := (64 : ℝ) ^ (n - m)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have he : G.H n = G.H m * r := by
    change G.ε * 64 ^ n = G.ε * 64 ^ m * 64 ^ (n - m)
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm]
  have hV : 1 ≤ denomFactor K := by dsimp [denomFactor]; linarith
  have hV' := one_le_mul_of_one_le_of_one_le hV hr
  have hexp : 0 < 1 + max i j := by linarith
  have h₁ : L.Q * (denomFactor K * r) ≤ G.Z n :=
    (le_div_iff₀ (zero_lt_one.trans_le hV')).mp hq
  have hs₁ := Real.rpow_le_rpow (mul_nonneg L.Q_pos.le (zero_le_one.trans hV')) h₁ hexp.le
  rw [Real.mul_rpow L.Q_pos.le (zero_le_one.trans hV'), (scale_root_bounds G hi n).2, he] at hs₁
  have hs₂ : denomFactor K * r ≤ (denomFactor K * r) ^ (1 + max i j) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hV' (by linarith : 1 ≤ 1 + max i j)
  have hs₃ := (mul_le_mul_of_nonneg_left hs₂ (Real.rpow_nonneg L.Q_pos.le _)).trans hs₁
  have h₄ : L.Q ^ (1 + max i j) * denomFactor K ≤ G.H m :=
    le_of_mul_le_mul_right (by simpa only [mul_assoc] using hs₃) (zero_lt_one.trans_le hr)
  have hupper := (height_range L (sq_pos_of_pos hε) (by nlinarith [mul_lt_mul_of_pos_left hε' hε])
    hK hx hi.le).2
  apply hupper.trans_lt
  dsimp only [denomFactor] at h₄
  linarith only [h₄, mul_pos (by linarith : 0 < K + 1)
    (Real.rpow_pos_of_pos L.Q_pos (1 + max i j))]

private theorem root_le_denom {i j K : ℝ} (G : Scales i j K) (hi : 0 < i) (hK : 1 ≤ K)
    {n m : ℕ} {x : ℝ} {f : ℝ → ℝ} (hx : |deriv f x| ≤ K)
    (L : RationalLine i j) (hL : inBand G L f x n m) : G.Z n ≤ (K + 1) * L.Q := by
  have hε := G.pos
  have hε' := G.small
  have hs := hi.trans_le (le_max_left i j)
  have hK' : 1 ≤ K + 1 := by linarith
  have hZ := hε.trans_le (scale_root_bounds G hi n).1
  apply (Real.rpow_le_rpow_iff hZ.le (mul_nonneg (zero_le_one.trans hK') L.Q_pos.le)
    (by linarith : 0 < 1 + max i j)).mp
  rw [(scale_root_bounds G hi n).2, Real.mul_rpow (zero_le_one.trans hK') L.Q_pos.le]
  refine hL.1.trans ((height_range L (sq_pos_of_pos hε) (by
    nlinarith [mul_lt_mul_of_pos_right hε' hε]) hK hx hi.le).2.trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg L.Q_pos.le _)
  simpa using Real.rpow_le_rpow_of_exponent_le hK' (by linarith : 1 ≤ 1 + max i j)

/- Comparable small denominators give incidence by integrality. For the other denominator
ranges, nonincidence produces a rational rectangle that the ancestor already avoids. -/
private theorem incident_in_cell {i j K u : ℝ} (G : Scales i j K) (hi : 0 < i) (hj : 0 < j)
    (hij : i + j = 1) {f : ℝ → ℝ} {J : Set ℝ} (h : CurveBounds f J K) {n m t : ℕ}
    (hm : m ≤ n) (hJ : gridCell u (G.w m) t ⊆ J)
    (hold : ∀ v < m, ∀ z ≤ v, Disjoint (gridCell u (G.w m) t) (excluded G f v z))
    (L P : RationalLine i j) (hq : L.q ≤ P.q) {x y : ℝ}
    (hx : x ∈ gridCell u (G.w m) t) (hy : y ∈ gridCell u (G.w m) t)
    (hxL : x ∈ nearRational f i j (G.ε ^ 2) L.q L.p L.r)
    (hyP : y ∈ nearRational f i j (G.ε ^ 2) P.q P.p P.r)
    (hL : inBand G L f x n m) (hP : inBand G P f y n m) :
    L.A * P.p + L.B * P.r + L.C * P.q = 0 := by
  have hε := G.pos
  have hsmall := G.small
  have hK := h.one_le
  have hk := zero_lt_one.trans_le hK
  have hS : 0 < G.S := by linarith [G.base]
  have hM : 0 < G.M := pos_of_mul_pos_left (by linarith [G.start] : 0 < G.M * G.ε) hε.le
  have hH : 0 < G.H n := mul_pos hε (by positivity)
  have hz := (scale_root_bounds G hi n).1
  have hZ := hε.trans_le hz
  have hU : 0 < parentFactor K := by dsimp [parentFactor, widthFactor]; positivity
  have hd := sq_pos_of_pos hε
  have hV : 1 ≤ denomFactor K := by dsimp [denomFactor]; linarith
  have hdxy : |x - y| ≤ G.w m := abs_le.mpr ⟨by linarith [hx.1, hy.2],
    by linarith [hx.2, hy.1]⟩
  rw [width_identity G hm] at hdxy
  have hLx := eval_bound_of_incident hi.le hj.le L L le_rfl L.incident hxL
  have hPy := eval_bound_of_incident hi.le hj.le P P le_rfl P.incident hyP
  rcases hm.eq_or_lt with rfl | hlt
  · apply incident_of_small_eval hi.le hj.le L P hq hyP
    simp only [Nat.sub_self, pow_zero] at hdxy
    have hyx := eval_bound_in_cell L h hd hH hU (le_refl 1) (hJ hx) (hJ hy)
      (by rwa [abs_sub_comm]) hL.2.1.le hLx
    simp only [one_pow, mul_one] at hyx
    have hqP := hP.2.2.1
    simp only [Nat.sub_self, Nat.zero_add, pow_one] at hqP
    have hqL := root_le_denom G hi hK (h.slope_upper x (hJ hx)) L hL
    have hcomp : P.Q ≤ ((K + 1) * G.M * G.S) * L.Q := calc
      _ ≤ G.M * G.S * ((K + 1) * L.Q) :=
        hqP.trans (mul_le_mul_of_nonneg_left hqL (mul_pos hM hS).le)
      _ = _ := by ring
    have hc := mul_le_mul_of_nonneg_right hcomp (abs_nonneg (L.eval f y))
    have heval : L.Q * |L.eval f y| ≤ evalFactor K * G.ε ^ 2 := hyx
    have hrhs := mul_le_mul_of_nonneg_left heval (by positivity : 0 ≤ (K + 1) * G.M * G.S)
    linarith only [hc, hrhs, G.comparable]
  · have hA := coeff_in_band G hi hj hij hK hlt L P hL hP
    have hB := coeff_in_band G hi hj hij hK hlt P L hP hL
    have hr : (1 : ℝ) ≤ 64 ^ (n - m) := one_le_pow₀ (by norm_num)
    have h₁ : 2 * evalFactor K ≤ ratioFactor K := by
      dsimp [ratioFactor]; exact le_add_of_nonneg_right (by
        dsimp [denomFactor, parentFactor, widthFactor]; positivity)
    have h₂ : denomFactor K * K * (128 + 4096 * K * parentFactor K) ≤ ratioFactor K := by
      dsimp [ratioFactor]; exact le_add_of_nonneg_left (by
        dsimp [evalFactor, parentFactor, widthFactor]; positivity)
    have hδ (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) : G.ε ^ 2 / G.Z n ^ s < 1 := by
      rw [div_lt_one (Real.rpow_pos_of_pos hZ _)]
      have hεs : G.ε ≤ G.ε ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hε hsmall.le hs'
      exact (by nlinarith [mul_lt_mul_of_pos_right hsmall hε] : G.ε ^ 2 < G.ε).trans_le
        (hεs.trans (Real.rpow_le_rpow hε.le hz hs.le))
    have hHZ := (scale_root_bounds G hi n).2
    rw [Real.rpow_add hZ, Real.rpow_one] at hHZ
    rcases incident_or_earlier_rectangle L P h hi.le hj.le hd hZ hH hU hV hr hHZ h₁ h₂
      (hδ j hj (by linarith)) (hδ i hi (by linarith)) (hJ hx) (hJ hy) hdxy hLx hPy
      hL.2.1.le hP.2.1.le ⟨hA.1, hB.1⟩ ⟨hA.2, hB.2⟩ with hI | ⟨q, p, r, hq', hlow, hnear⟩
    · exact hI
    obtain ⟨A, B, C, hn, hinc, hA', hB'⟩ := exists_bounded_line hij hq' p r
    let O : RationalLine i j := ⟨q, p, r, A, B, C, hq', hn, hinc, hA', hB'⟩
    have hlt' := earlier_height G hi hm hK (h.slope_upper x (hJ hx)) O hlow
    obtain ⟨v, z, hz, hband⟩ := band_exists G hi O x hK (h.slope_upper x (hJ hx))
    have hv : v < m := by
      by_contra! hv
      have hmv : G.H m ≤ G.H v := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 64) hv) hε.le
      exact (not_lt_of_ge (hmv.trans hband.1)) hlt'
    exact False.elim (Set.disjoint_left.mp (hold v hv z hz) hx ⟨O, hnear, hband⟩)

private theorem excluded_thin {i j K u : ℝ} (G : Scales i j K) (hi : 0 < i) (hj : 0 < j)
    (hij : i + j = 1) {f : ℝ → ℝ} {J : Set ℝ} (h : CurveBounds f J K) {m n t : ℕ}
    (hm : m ≤ n) (hJ : gridCell u (G.w m) t ⊆ J)
    (hold : ∀ v < m, ∀ z ≤ v, Disjoint (gridCell u (G.w m) t) (excluded G f v z)) :
    NoThreeSeparated (G.w (n + 1)) (gridCell u (G.w m) t ∩ excluded G f n m) := by
  classical
  intro x hx y hy z hz hxy hyz
  let good (q : ℕ) := ∃ (L : RationalLine i j) (p : ℝ), L.q = q ∧ p ∈ gridCell u (G.w m) t ∧
    p ∈ nearRational f i j (G.ε ^ 2) L.q L.p L.r ∧ inBand G L f p n m
  obtain ⟨P, hP, hbP⟩ := hx.2
  have hex : ∃ q, good q := ⟨P.q, P, x, rfl, hx.1, hP, hbP⟩
  obtain ⟨L, p, hq, hp, hpL, hband⟩ := (Nat.find_spec hex : good _)
  have small {a : ℝ} (ha : a ∈ gridCell u (G.w m) t ∩ excluded G f n m) :
      L.Q * |L.eval f a| ≤ 2 * G.ε ^ 2 := by
    obtain ⟨P', haP, hP'⟩ := ha.2
    have hq' : L.q ≤ P'.q := hq.trans_le (Nat.find_min' hex
      (show good P'.q from ⟨P', a, rfl, ha.1, haP, hP'⟩))
    have hI := incident_in_cell G hi hj hij h hm hJ hold L P' hq' hp ha.1 hpL haP hband hP'
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hq' : L.Q ≤ P'.Q)
      (abs_nonneg _)).trans (eval_bound_of_incident hi.le hj.le L P' hq' hI haP)
  have hk := zero_lt_one.trans_le h.one_le
  have hε := G.pos
  have hw : 0 < G.w (n + 1) := by dsimp [Scales.w, parentFactor, widthFactor]; positivity
  have ht := height_mul_width_of_three L h (sq_pos_of_pos hε) hw (hJ hx.1) (hJ hy.1)
    (hJ hz.1) (hJ hp) hxy hyz (small hx) (small hy) (small hz)
    (eval_bound_of_incident hi.le hj.le L L le_rfl L.incident hpL)
  have hprod : G.H n * G.w (n + 1) = widthFactor K * G.ε ^ 2 := by
    dsimp only [Scales.H, Scales.w, parentFactor]
    rw [pow_succ]
    field_simp
  have hs := mul_le_mul_of_nonneg_right hband.1 hw.le
  rw [hprod] at hs
  dsimp only [widthFactor] at hs
  nlinarith only [hs, ht, mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hε)]

private theorem uncountable_of_curve_bounds {i j K a b u v : ℝ} {f : ℝ → ℝ}
    (hi : 0 < i) (hj : 0 < j) (hij : i + j = 1) (huv : u < v)
    (hI : Set.Icc u v ⊆ Set.Ioo a b) (h : CurveBounds f (Set.Icc u v) K) :
    ¬ Set.Countable {p ∈ badSet i j | ∃ x ∈ Set.Ioo a b, p = (x, f x)} := by
  obtain ⟨G, hsize⟩ := exists_scales hi hj h.one_le (sub_pos.mpr huv)
  have hk := zero_lt_one.trans_le h.one_le
  have hε := G.pos
  have hsub : gridCell u (G.w 0) 0 ⊆ Set.Icc u v := by
    intro x hx
    simp only [gridCell, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] at hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  apply uncountable_graph_of_local_cover (u := u) (w := G.w) hi hj (sq_pos_of_pos hε)
    (fun n ↦ by dsimp [Scales.w, parentFactor, widthFactor]; positivity)
    (fun n ↦ by dsimp only [Scales.w]; rw [pow_succ]; field_simp) (hsub.trans hI) (excluded G f)
  · intro q hq p r x hx hnear
    obtain ⟨A, B, C, hn, hinc, hA, hB⟩ := exists_bounded_line hij hq p r
    let L : RationalLine i j := ⟨q, p, r, A, B, C, hq, hn, hinc, hA, hB⟩
    obtain ⟨n, m, hm, hband⟩ := band_exists G hi L x h.one_le (h.slope_upper x (hsub hx))
    exact ⟨n, m, hm, L, hnear, hband⟩
  · exact fun m n t hm ht ↦ excluded_thin G hi hj hij h hm (ht.trans hsub)

/- Localize the graph to an interval where the first two derivatives stay away from zero.
The lower bound on the first derivative allows either coordinate to have the larger weight. -/
private theorem second_order_remainder {a b u v : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (hJ : Set.Icc u v ⊆ Set.Ioo a b)
    {x y : ℝ} (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    ∃ z ∈ Set.Icc u v, f y - f x - deriv f x * (y - x) =
      deriv (deriv f) z * (y - x) ^ 2 / 2 := by
  by_cases hxy : x = y
  · subst y; exact ⟨x, hx, by simp⟩
  have hsub := Set.uIcc_subset_Icc hx hy
  obtain ⟨z, hz, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    hxy (hf.mono (hsub.trans hJ))
  have hd : DifferentiableAt ℝ f x := (hf.contDiffAt (isOpen_Ioo.mem_nhds (hJ hx))).differentiableAt
    (by norm_num)
  have hwithin : derivWithin f (Set.uIcc x y) x = deriv f x :=
    hd.derivWithin (uniqueDiffOn_uIcc hxy x Set.left_mem_uIcc)
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hwithin,
    iteratedDeriv_succ, iteratedDeriv_one] at h
  refine ⟨z, hsub (Set.uIoo_subset_uIcc_self hz), ?_⟩
  norm_num [Nat.factorial, smul_eq_mul] at h
  linarith only [h]

private theorem curve_bounds_on_interval {a b u v K s : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (hJ : Set.Icc u v ⊆ Set.Ioo a b) (hK : 1 ≤ K)
    (hs : |s| = 1) (hb : ∀ x ∈ Set.Icc u v, K⁻¹ ≤ |deriv f x| ∧ |deriv f x| ≤ K ∧
      K⁻¹ ≤ s * deriv (deriv f) x ∧ s * deriv (deriv f) x ≤ K) :
    CurveBounds f (Set.Icc u v) K := by
  have hk := zero_lt_one.trans_le hK
  have h₁ : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h₂ (x : ℝ) (hx : x ∈ Set.Icc u v) : |deriv (deriv f) x| ≤ K := by
    have h := hb x hx
    have hab : |s * deriv (deriv f) x| = |deriv (deriv f) x| := by rw [abs_mul, hs, one_mul]
    rw [← hab, abs_of_nonneg ((inv_pos.mpr hk).le.trans h.2.2.1)]
    exact h.2.2.2
  refine ⟨hK, fun x hx ↦ (hb x hx).2.1, fun x hx ↦ (hb x hx).1, ?_, ?_, ⟨s, hs, ?_⟩⟩
  · intro x hx y hy
    have hd (z : ℝ) (hz : z ∈ Set.Icc u v) : DifferentiableAt ℝ (deriv f) z :=
      (h₁.contDiffAt (isOpen_Ioo.mem_nhds (hJ hz))).differentiableAt (by norm_num)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc u v).norm_image_sub_le_of_norm_deriv_le hd h₂ hy hx
  · intro x hx y hy
    obtain ⟨z, hz, he⟩ := second_order_remainder hf hJ hx hy
    rw [he, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (y - x)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right (h₂ z hz) (sq_nonneg (y - x)),
      mul_nonneg hk.le (sq_nonneg (y - x))]
  · intro x hx y hy
    obtain ⟨z, hz, he⟩ := second_order_remainder hf hJ hx hy
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right (hb z hz).2.2.1 (sq_nonneg (y - x))]

private theorem exists_curve_bounds {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Ioo a b)) (hx₀ : x₀ ∈ Set.Ioo a b)
    (hcurv : iteratedDeriv 2 f x₀ ≠ 0) :
    ∃ u v K : ℝ, u < v ∧ Set.Icc u v ⊆ Set.Ioo a b ∧ CurveBounds f (Set.Icc u v) K := by
  let g := deriv (deriv f)
  have hg₀ : g x₀ ≠ 0 := by simpa only [g, iteratedDeriv_succ, iteratedDeriv_zero] using hcurv
  have h₁ : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hg : ContinuousOn g (Set.Ioo a b) := h₁.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  obtain ⟨z, hz, hz₁, hz₂⟩ : ∃ z ∈ Set.Ioo a b, deriv f z ≠ 0 ∧ g z ≠ 0 := by
    by_contra! h
    have hn := isOpen_Ioo.mem_nhds hx₀
    have hd : deriv f =ᶠ[nhds x₀] fun _ ↦ 0 := by
      filter_upwards [hn, (hg.continuousAt hn).eventually_ne hg₀] with x hx hne
      exact not_ne_iff.mp (fun hn' ↦ hne (h x hx hn'))
    exact hg₀ (by simpa [g] using hd.deriv_eq)
  let s : ℝ := if 0 < g z then 1 else -1
  have hs : |s| = 1 := by dsimp [s]; split <;> norm_num
  have hB : 0 < s * g z := by
    dsimp [s]
    split_ifs with hp
    · simpa using hp
    · simpa using lt_of_le_of_ne (le_of_not_gt hp) hz₂
  let A := |deriv f z|
  let B := s * g z
  have hA : 0 < A := abs_pos.mpr hz₁
  change 0 < B at hB
  let K := 2 + A + B + 2 / A + 2 / B
  have h₂A : 0 < 2 / A := by positivity
  have h₂B : 0 < 2 / B := by positivity
  have hK : 1 ≤ K := by dsimp only [K]; linarith
  have hk := zero_lt_one.trans_le hK
  have lower {c : ℝ} (hc : 0 < c) (hh : 2 / c ≤ K) : K⁻¹ ≤ c / 2 := by
    have hcK := (div_le_iff₀ hc).mp hh
    rw [← one_div, div_le_div_iff₀ hk (by norm_num)]
    linarith only [hcK]
  have hlowA : K⁻¹ ≤ A / 2 := lower hA (by dsimp only [K]; linarith)
  have hlowB : K⁻¹ ≤ B / 2 := lower hB (by dsimp only [K]; linarith)
  have hn := isOpen_Ioo.mem_nhds hz
  have heA := (h₁.continuousOn.continuousAt hn).abs.eventually
    (Ioo_mem_nhds (half_lt_self hA) (lt_add_one A))
  have heB := (continuousAt_const.mul (hg.continuousAt hn) :
    ContinuousAt (fun x ↦ s * g x) z).eventually (Ioo_mem_nhds (half_lt_self hB) (lt_add_one B))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.Eventually.and hn (heA.and heB))
  have near {x : ℝ} (hx : x ∈ Set.Icc (z - δ / 2) (z + δ / 2)) : x ∈ Metric.ball z δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ : Set.Icc (z - δ / 2) (z + δ / 2) ⊆ Set.Ioo a b := fun _ hx ↦ (hball (near hx)).1
  refine ⟨_, _, K, by linarith, hJ, curve_bounds_on_interval hf hJ hK hs (fun x hx ↦ ?_)⟩
  obtain ⟨-, ⟨h₁, h₂⟩, h₃, h₄⟩ := hball (near hx)
  exact ⟨hlowA.trans h₁.le, h₂.le.trans (by dsimp only [K]; linarith),
    hlowB.trans h₃.le, h₄.le.trans (by dsimp only [K]; linarith)⟩

/--
Resolved true: Badziahin and Velani (and An, Beresnevich and Velani) proved that `C_f ∩ Bad(i, j)`
is uncountable for every `C^(2)` non-degenerate planar curve `C_f`, as a consequence of a stronger
result that is not proved here, `dim (Bad(i, j) ∩ C_f) = 1`; the report concludes "In particular,
the answer to the Davenport's question in this case is positive" (p. 2780). Source: H. Husakova,
Davenport's problem: an overview, in Arbeitsgemeinschaft: Diophantine Approximation, Fractal
Geometry and Dynamics, Oberwolfach Reports 13 (2016), no. 48, pp. 2779-2780, Problem 1 and
Definition 1, DOI 10.4171/OWR/2016/48; resolution: D. Badziahin and S. Velani, Badly approximable
points on planar curves and a problem of Davenport, Math. Ann. 359 (2014), 969-1023; J. An, V.
Beresnevich and S. Velani, Badly approximable points on planar curves and winning, Adv. Math. 324
(2018), arXiv:1409.0064, Oberwolfach Report 48/2016, p. 2780: for any C^(2) non-degenerate planar
curve C_f, dim(Bad(i,j) ∩ C_f) = 1 [4, 3], 'In particular, the answer to the Davenport's question in
this case is positive', https://doi.org/10.1007/s00208-014-1020-z.
-/
public theorem davenportProblemPlanarCurves_holds : davenportProblemPlanarCurves := by
  intro f a b _ hf hcurv i j hi hj hij
  obtain ⟨x₀, hx₀, h₂⟩ := hcurv
  obtain ⟨u, v, K, huv, hI, hK⟩ := exists_curve_bounds hf hx₀ h₂
  exact uncountable_of_curve_bounds hi hj hij huv hI hK

end MathlibExt.NumberTheory.BadlyApproximablePlanarCurvesOWR15169Problem008Wanted
