/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Data.Int.Interval
import MathlibExt.Topology.MetricSpace.GromovHyperbolicTriangles

/-!
# The complex hyperbolic plane in four trees

We construct four systems of separated boxes in alternating Cayley charts. Padding the
boxes at all finer scales makes each system into a tree. The height of a vertex is the
number of boxes containing a given point up to a given scale, and the height of a fork
counts the boxes shared by two vertices.
-/

@[expose] public section

namespace MathlibExt.Geometry.ComplexHyperbolicPlaneFourTreesOWR761Problem005Wanted

/-!
Source: S. V. Buyalo (joint work with V. Schroeder), Embedding and nonembedding results in
asymptotic geometry, in Geometrie, Oberwolfach Reports 1 (2004), no. 47, p. 2504, DOI
10.4171/OWR/2004/47. UnsolvedMath record UM-30000138 (`OWR-761-005`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

`H²_ℂ` is the unit ball of `ℂ²` with the distance `cosh d(z, w) = |1 - ⟨z, w⟩| / √((1 - |z|²)(1 -
|w|²))` (W. Goldman, Complex hyperbolic geometry, 1999, §3.1; the metric of curvature between `-4`
and `-1`); a different
normalization rescales `d` and does not change quasi-isometric embeddability. A metric tree is an
`ℝ`-tree: a geodesic `0`-hyperbolic metric space. Buyalo-Lebedeva's simplicial metric trees are
metric trees in this sense. The product carries the max metric (any product norm gives the same
notion).
-/

/-- The complex hyperbolic plane `H²_ℂ` in the ball model: the open unit ball of `ℂ²`. -/
abbrev ComplexHyperbolicPlane := {z : EuclideanSpace ℂ (Fin 2) // ‖z‖ < 1}

/-- The distance of `H²_ℂ` in the ball model:
`cosh d(z, w) = |1 - ⟪z, w⟫| / √((1 - ‖z‖²)(1 - ‖w‖²))`. This is half the Bergman distance of
holomorphic sectional curvature `-1`, i.e. the Riemannian distance of the normalization with
sectional curvature between `-4` and `-1`; quasi-isometric embeddability does not depend on the
scale. -/
noncomputable def chDist (z w : ComplexHyperbolicPlane) : ℝ :=
  Real.arcosh (‖1 - inner ℂ (z : EuclideanSpace ℂ (Fin 2)) (w : EuclideanSpace ℂ (Fin 2))‖ /
    Real.sqrt ((1 - ‖(z : EuclideanSpace ℂ (Fin 2))‖ ^ 2) *
      (1 - ‖(w : EuclideanSpace ℂ (Fin 2))‖ ^ 2)))

/-- The Gromov product `(x | y)_w = (d(x, w) + d(y, w) - d(x, y)) / 2`. -/
noncomputable def gromovProduct {X : Type*} [MetricSpace X] (w x y : X) : ℝ :=
  (dist x w + dist y w - dist x y) / 2

/-- `X` is a metric tree (an `ℝ`-tree): any two points are joined by a geodesic segment, and `X` is
`0`-hyperbolic, `min ((x | y)_w, (y | z)_w) ≤ (x | z)_w` for all `x, y, z, w`. -/
def IsMetricTree (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Set.Icc 0 (dist x y), ∀ t ∈ Set.Icc 0 (dist x y), dist (γ s) (γ t) = |s - t|) ∧
    ∀ x y z w : X, min (gromovProduct w x y) (gromovProduct w y z) ≤ gromovProduct w x z

/-- Buyalo's question (Oberwolfach Report 47/2004, p. 2504): the complex hyperbolic plane admits a
quasi-isometric embedding into a product `T₁ × T₂ × T₃ × T₄` of four metric trees (product with the
max metric; any product norm gives the same notion): some `f` and `a ≥ 1`, `b ≥ 0` satisfy
`d(z, w) / a - b ≤ d(f z, f w) ≤ a d(z, w) + b` for all `z, w`. -/
def complexHyperbolicPlaneEmbedsInFourTrees : Prop :=
  ∃ (T : Fin 4 → Type) (_ : ∀ i, MetricSpace (T i)), (∀ i, IsMetricTree (T i)) ∧
    ∃ (f : ComplexHyperbolicPlane → ∀ i, T i) (a b : ℝ), 1 ≤ a ∧ 0 ≤ b ∧
      ∀ z w, chDist z w / a - b ≤ dist (f z) (f w) ∧ dist (f z) (f w) ≤ a * chDist z w + b

open scoped ComplexConjugate
open Finset

noncomputable section

-- § A boundary scale, extended to interior points

private abbrev Ball := ComplexHyperbolicPlane

private def height (x : Ball) := Real.sqrt (1 - ‖x.val‖ ^ 2)

private def gap (x y : Ball) := 1 - inner ℂ x.val y.val

private def ρ (x y : Ball) := Real.sqrt ‖gap x y‖

private lemma unit_sq (x : Ball) : ‖x.val‖ ^ 2 < 1 := by
  nlinarith [x.property, norm_nonneg x.val]

private lemma height_pos (x : Ball) : 0 < height x :=
  Real.sqrt_pos.2 (sub_pos.2 (unit_sq x))

private lemma height_le (x : Ball) : height x ≤ 1 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg ‖x.val‖]⟩

private lemma height_sq (x : Ball) : height x ^ 2 = 1 - ‖x.val‖ ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 (unit_sq x).le)

private lemma rho_sq (x y : Ball) : ρ x y ^ 2 = ‖gap x y‖ :=
  Real.sq_sqrt (norm_nonneg _)

private lemma rho_comm (x y : Ball) : ρ x y = ρ y x := by
  unfold ρ gap
  rw [← inner_conj_symm (𝕜 := ℂ) x.val y.val, ← map_one (starRingEnd ℂ), ← map_sub,
    Complex.norm_conj, map_one]

private lemma gap_re (x y : Ball) : 1 - ‖x.val‖ * ‖y.val‖ ≤ (gap x y).re := by
  simp only [gap, Complex.sub_re, Complex.one_re]
  exact sub_le_sub_left ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _))) _

private lemma gap_bounds (x y : Ball) :
    height x * height y ≤ ‖gap x y‖ ∧ height x ^ 2 ≤ 2 * ‖gap x y‖ ∧ ρ x y ≤ 2 := by
  have ha := x.property
  have hb := y.property
  have h := (gap_re x y).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have h' : ‖x.val‖ * ‖y.val‖ ≤ ‖x.val‖ := mul_le_of_le_one_right (norm_nonneg _) hb.le
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ h
    apply le_of_sq_le_sq _ (by linarith : 0 ≤ 1 - ‖x.val‖ * ‖y.val‖)
    rw [mul_pow, height_sq, height_sq]
    nlinarith [sq_nonneg (‖x.val‖ - ‖y.val‖)]
  · rw [height_sq]
    nlinarith [sq_nonneg (1 - ‖x.val‖)]
  · apply Real.sqrt_le_iff.2
    have hu := norm_sub_le (1 : ℂ) (inner ℂ x.val y.val)
    rw [norm_one] at hu
    exact ⟨by norm_num, hu.trans (by linarith [norm_inner_le_norm (𝕜 := ℂ) x.val y.val])⟩

private lemma rho_nonneg (x y : Ball) : 0 ≤ ρ x y := Real.sqrt_nonneg _

private lemma chord_le (x y : Ball) : ‖x.val - y.val‖ ≤ Real.sqrt 2 * ρ x y := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (rho_nonneg x y))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), rho_sq, norm_sub_sq (𝕜 := ℂ)]
  have h := (le_abs_self _).trans (Complex.abs_re_le_norm (gap x y))
  simp only [gap, Complex.sub_re, Complex.one_re] at h ⊢
  change ‖x.val‖ ^ 2 - 2 * (inner ℂ x.val y.val).re + ‖y.val‖ ^ 2 ≤ _
  linarith [unit_sq x, unit_sq y]

private lemma rho_triangle (x y z : Ball) : ρ x z ≤ ρ x y + ρ y z := by
  have hreal : 0 ≤ (gap x z).re := (sub_nonneg.mpr
    ((mul_le_of_le_one_right (norm_nonneg _) z.property.le).trans x.property.le)).trans
      (gap_re x z)
  have hnorm : ‖gap x z‖ ≤ ‖gap x z + ((height y ^ 2 : ℝ) : ℂ)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg hreal (sq_nonneg (height y)), sq_nonneg (height y ^ 2)]
  have he : gap x z + ((height y ^ 2 : ℝ) : ℂ) =
      gap x y + gap y z - inner ℂ (x.val - y.val) (z.val - y.val) := by
    simp only [gap, inner_sub_left, inner_sub_right, inner_self_eq_norm_sq_to_K, height_sq]
    rw [RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  rw [he] at hnorm
  have hm := mul_le_mul (chord_le x y) (chord_le z y) (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (rho_nonneg x y))
  rw [rho_comm z y, mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hm
  apply le_of_sq_le_sq _ (add_nonneg (rho_nonneg x y) (rho_nonneg y z))
  rw [rho_sq, add_sq, rho_sq, rho_sq]
  linarith [norm_sub_le (gap x y + gap y z) (inner ℂ (x.val - y.val) (z.val - y.val)),
    norm_add_le (gap x y) (gap y z),
    norm_inner_le_norm (𝕜 := ℂ) (x.val - y.val) (z.val - y.val)]

-- The unmodified gauge at a point is its height. For padding we need zero on the diagonal.
open scoped Classical in
private def δ (x y : Ball) := if x = y then 0 else ρ x y

private lemma delta_self (x : Ball) : δ x x = 0 := ite_eq_left rfl

private lemma delta_comm (x y : Ball) : δ x y = δ y x := by
  simp only [δ, eq_comm (a := x) (b := y), rho_comm x y]

private lemma delta_le (x y : Ball) : δ x y ≤ ρ x y := by
  unfold δ
  split <;> [exact rho_nonneg _ _; exact le_rfl]

private lemma triangle (x y z : Ball) : δ x z ≤ δ x y + δ y z := by
  by_cases h : x = y
  · simp [h, delta_self]
  by_cases h' : y = z
  · simp [h', delta_self]
  exact (delta_le _ _).trans (by
    simpa only [δ, ite_eq_right h, ite_eq_right h'] using rho_triangle x y z)

-- § Two Cayley charts

private structure Coord where
  x : ℝ
  y : ℝ
  t : ℝ

private def twist (a b x y : ℝ) := 2 * (a * y - b * x)

private def vertical (p q : Coord) := q.t - p.t - twist p.x p.y q.x q.y

private def first (j : ℕ) (z : Ball) :=
  if j % 2 = 0 then z.val 0 else -z.val 0

private def chart (j : ℕ) (z : Ball) := 0 ≤ (first j z).re

private lemma charts (j : ℕ) (z : Ball) : chart j z ∨ chart (j + 1) z := by
  unfold chart first
  split_ifs <;> simp only [Complex.neg_re] <;> first | omega | (by_contra! h; linarith)

private def a (j : ℕ) (z : Ball) := z.val 1 / (1 + first j z)
private def w (j : ℕ) (z : Ball) := (1 - first j z) / (1 + first j z)

private def coord (j : ℕ) (r : ℝ) (z : Ball) : Coord :=
  ⟨(a j z).re / r, (a j z).im / r, (w j z).im / r ^ 2⟩

private lemma denom {j : ℕ} {z : Ball} (hz : chart j z) :
    1 ≤ ‖1 + first j z‖ ∧ ‖1 + first j z‖ ≤ 2 := by
  constructor
  · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    simpa [chart] using hz
  · have h := unit_sq z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    have h0 : ‖first j z‖ ≤ 1 := by
      unfold first
      split <;> simp only [norm_neg] <;> nlinarith [sq_nonneg ‖z.val 1‖]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

private def pair (j : ℕ) (x y : Ball) :=
  conj (w j x) + w j y - 2 * conj (a j x) * a j y

private lemma cayley {j : ℕ} {x y : Ball} (hx : chart j x) (hy : chart j y) :
    ‖gap x y‖ ≤ 2 * ‖pair j x y‖ ∧ ‖pair j x y‖ ≤ 2 * ‖gap x y‖ := by
  have hn {z : Ball} (hz : chart j z) : 1 + first j z ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (denom hz).1)
  have h : inner ℂ x.val y.val = conj (first j x) * first j y + conj (x.val 1) * y.val 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    unfold first
    split <;> simp [RCLike.inner_apply, mul_comm]
  have he : pair j x y * (conj (1 + first j x) * (1 + first j y)) = 2 * gap x y := by
    have hc : 1 + conj (first j x) ≠ 0 := by
      simpa using ((map_ne_zero (starRingEnd ℂ)).mpr (hn hx))
    have hd := hn hy
    simp only [gap, h, pair, w, a, map_div₀, map_sub, map_one, map_add]
    field_simp
    ring
  have he' := congrArg norm he
  simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat] at he'
  have hd := mul_le_mul (denom hx).1 (denom hy).1 (by norm_num) (norm_nonneg _)
  have hu := mul_le_mul (denom hx).2 (denom hy).2 (norm_nonneg _) (by norm_num)
  constructor <;> linarith [mul_le_mul_of_nonneg_left hd (norm_nonneg (pair j x y)),
    mul_le_mul_of_nonneg_left hu (norm_nonneg (pair j x y))]

-- The real part of the Cayley coordinate includes an interior error, bounded by the
-- squared height. Keeping this term avoids choosing a direction for the origin.
private def excess (j : ℕ) (x : Ball) := (w j x).re - ‖a j x‖ ^ 2

private lemma excess_bounds (j : ℕ) (x : Ball) (hx : chart j x) :
    0 ≤ excess j x ∧ excess j x ≤ height x ^ 2 := by
  have hn := (denom hx).1
  have hp : 0 < ‖1 + first j x‖ ^ 2 := by nlinarith
  have h : ‖first j x‖ ^ 2 + ‖x.val 1‖ ^ 2 = ‖x.val‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    unfold first
    split <;> simp
  have he : excess j x = height x ^ 2 / ‖1 + first j x‖ ^ 2 := by
    rw [excess, w, a, Complex.div_re, ← add_div, norm_div, div_pow, Complex.normSq_eq_norm_sq,
      ← sub_div,
      height_sq, ← h]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [he]
  exact ⟨div_nonneg (sq_nonneg _) hp.le, div_le_self (sq_nonneg _) (by nlinarith)⟩

private lemma pair_eq {r : ℝ} (hr : 0 < r) (j : ℕ) (x y : Ball) :
    let p := coord j r x
    let q := coord j r y
    (pair j x y).re = excess j x + excess j y +
      ((p.x - q.x) ^ 2 + (p.y - q.y) ^ 2) * r ^ 2 ∧
    (pair j x y).im = vertical p q * r ^ 2 := by
  simp [pair, excess, coord, vertical, twist, Complex.sq_norm, Complex.normSq_apply]
  constructor <;> field_simp <;> ring

private lemma coord_near {j : ℕ} {x y : Ball} {r : ℝ} (hr : 0 < r)
    (hx : chart j x) (hy : chart j y) (hd : ρ x y ≤ r / 100) :
    let p := coord j r x
    let q := coord j r y
    |p.x - q.x| ≤ 1 / 50 ∧ |p.y - q.y| ≤ 1 / 50 ∧ |vertical p q| ≤ 1 / 100 := by
  intro p q
  obtain ⟨he, hi⟩ := pair_eq hr j x y
  have hb : ‖pair j x y‖ ≤ r ^ 2 / 5000 := by
    have hg := (cayley hx hy).2
    rw [← rho_sq] at hg
    nlinarith [rho_nonneg x y]
  have hs := ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hb
  rw [he] at hs
  have ht := (Complex.abs_im_le_norm _).trans hb
  rw [hi, abs_mul, abs_of_nonneg (sq_nonneg r)] at ht
  have hsum : (p.x - q.x) ^ 2 + (p.y - q.y) ^ 2 ≤ 1 / 5000 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
    linarith [(excess_bounds j x hx).1, (excess_bounds j y hy).1]
  refine ⟨?_, ?_, le_of_mul_le_mul_right (by linarith [sq_nonneg r]) (sq_pos_of_pos hr)⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    nlinarith [sq_nonneg (p.y - q.y)]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    nlinarith [sq_nonneg (p.x - q.x)]

private lemma coord_far {j : ℕ} {x y : Ball} {r : ℝ} (hr : 0 < r)
    (hx : chart j x) (hy : chart j y) (hx' : height x ≤ r) (hy' : height y ≤ r)
    (hd : |(coord j r x).x - (coord j r y).x| ≤ 4)
    (he : |(coord j r x).y - (coord j r y).y| ≤ 4)
    (hv : |vertical (coord j r x) (coord j r y)| ≤ 5100) : ρ x y ≤ 128 * r := by
  obtain ⟨hre, him⟩ := pair_eq hr j x y
  have ha := Complex.norm_le_abs_re_add_abs_im (pair j x y)
  rw [hre, him, abs_mul, abs_of_nonneg (sq_nonneg r)] at ha
  obtain ⟨h₁, h₂⟩ := excess_bounds j x hx
  obtain ⟨h₃, h₄⟩ := excess_bounds j y hy
  rw [abs_of_nonneg (by positivity)] at ha
  have sq {t : ℝ} (h : |t| ≤ 4) : t ^ 2 ≤ 16 := by nlinarith [sq_abs t, abs_nonneg t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [rho_sq]
  linarith [(cayley hx hy).1, mul_le_mul_of_nonneg_right hv (sq_nonneg r),
    mul_le_mul_of_nonneg_right (add_le_add (sq hd) (sq he)) (sq_nonneg r),
    pow_le_pow_left₀ (height_pos x).le hx' 2, pow_le_pow_left₀ (height_pos y).le hy' 2]

-- § Stagger the vertical seams of nearby boxes

private abbrev Center := ℤ × ℤ

private def rank (c : Center) := (c.1 % 4).toNat

private def shear (c : Center) (p : Coord) := p.t - twist c.1 c.2 p.x p.y

private def seam (b l : ℤ) : ℝ := 100 * (b : ℝ) + 5000 * (l : ℝ)

private def avoid (b e : ℤ) (c d : Center) :=
  ∀ l m : ℤ, 23 < |seam b l - seam e m - twist d.1 d.2 c.1 c.2|

open scoped Classical in
private lemma one_bad (e : ℤ) (c d : Center) :
    #{b ∈ Icc (0 : ℤ) 49 | ¬ avoid b e c d} ≤ 1 := by
  apply card_le_one.mpr
  intro b hb b' hb'
  obtain ⟨hb, h⟩ := mem_filter.mp hb
  obtain ⟨hb', h'⟩ := mem_filter.mp hb'
  rw [mem_Icc] at hb hb'
  unfold avoid at h h'
  push Not at h h'
  obtain ⟨l, m, hl⟩ := h
  obtain ⟨l', m', hl'⟩ := h'
  rw [abs_le] at hl hl'
  have hdiff : |100 * (b - b' : ℤ) + 5000 * ((l - m) - (l' - m'))| ≤ 46 := by
    suffices |100 * ((b : ℝ) - b') + 5000 * (((l : ℝ) - m) - (l' - (m' : ℝ)))| ≤ 46 by
      exact_mod_cast this
    unfold seam at hl hl'
    rw [abs_le]
    constructor <;> linarith
  rw [abs_le] at hdiff
  omega

private def neighbors (c : Center) :=
  Icc (c.1 - 3) (c.1 + 3) ×ˢ Icc (c.2 - 3) (c.2 + 3)

private lemma pick_offset (f : Center → ℤ) (c : Center) :
    ∃ b : ℤ, ∀ d ∈ neighbors c, avoid b (f d) c d := by
  classical
  -- Each of the 49 neighbors rules out at most one of the 50 offsets.
  let I := Icc (0 : ℤ) 49
  let bad (d : Center) := I.filter fun b => ¬ avoid b (f d) c d
  have h : #((neighbors c).biUnion bad) < #I := by
    calc
      _ ≤ ∑ d ∈ neighbors c, #(bad d) := card_biUnion_le
      _ ≤ ∑ _d ∈ neighbors c, 1 := sum_le_sum fun d _ => one_bad (f d) c d
      _ < #I := by
        simp only [sum_const, smul_eq_mul, mul_one, neighbors, card_product, Int.card_Icc, I]
        rw [show c.1 + 3 + 1 - (c.1 - 3) = 7 by ring,
          show c.2 + 3 + 1 - (c.2 - 3) = 7 by ring]
        decide
  obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨b, fun d hd => ?_⟩
  by_contra hbad
  exact hb' (mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨hb, hbad⟩⟩)

private lemma offsets (n : ℕ) : ∃ f : Center → ℤ,
    ∀ c d, rank c < n → rank d < rank c → d ∈ neighbors c → avoid (f c) (f d) c d := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    choose g hg using pick_offset f
    refine ⟨fun c => if rank c = n then g c else f c, fun c d hc hd h => ?_⟩
    dsimp only
    rw [ite_eq_right (show rank d ≠ n by omega)]
    split
    · exact hg c d h
    · exact hf c d (by omega) hd h

private def off := (offsets 4).choose

-- § Coverage by four colors

private abbrev Color := Fin 4

private def aligned (k : Color) (i : ℤ) := i % 4 = (k.val : ℤ)

private def fits (k : Color) (p : Coord) (c : Center) :=
  aligned k c.1 ∧ aligned k c.2 ∧ |p.x - c.1| ≤ 7 / 4 ∧ |p.y - c.2| ≤ 7 / 4

private abbrev Box := Center × ℤ

private def inside (k : Color) (p : Coord) (b : Box) :=
  fits k p b.1 ∧ seam (off b.1) b.2 + 1 ≤ shear b.1 p ∧
    shear b.1 p ≤ seam (off b.1) b.2 + 4999

private def misses (t : ℝ) (k : Color) := ¬∃ i, aligned k i ∧ |t - i| ≤ 7 / 4

private lemma horizontal_seam {t : ℝ} {k : Color} (h : misses t k) :
    ∃ i, aligned k i ∧ |t - (i + 2 : ℝ)| ≤ 1 / 4 := by
  let j := ⌊(t - k.val) / 4⌋
  let i := 4 * j + (k.val : ℤ)
  have ha : aligned k i := by unfold aligned i; omega
  have h₁ : (i : ℝ) ≤ t := by
    unfold i
    push_cast
    linarith [show (j : ℝ) ≤ (t - k.val) / 4 from Int.floor_le _]
  have h₂ : t < (i : ℝ) + 4 := by
    unfold i
    push_cast
    linarith [show (t - k.val) / 4 < (j : ℝ) + 1 from Int.lt_floor_add_one _]
  have hl : ¬ |t - (i : ℝ)| ≤ 7 / 4 := fun hi => h ⟨i, ha, hi⟩
  have hr : ¬ |t - ((i + 4 : ℤ) : ℝ)| ≤ 7 / 4 :=
    fun hi => h ⟨_, by unfold aligned i; omega, hi⟩
  push_cast at hr
  rw [abs_of_nonneg (by linarith)] at hl
  rw [abs_of_nonpos (by linarith)] at hr
  exact ⟨i, ha, abs_le.mpr ⟨by linarith, by linarith⟩⟩

open scoped Classical in
private lemma misses_card (t : ℝ) : #{k | misses t k} ≤ 1 := by
  apply card_le_one.mpr
  intro k hk l hl
  obtain ⟨i, hi, hx⟩ := horizontal_seam (mem_filter.mp hk).2
  obtain ⟨j, hj, hy⟩ := horizontal_seam (mem_filter.mp hl).2
  rw [abs_le] at hx hy
  have h : i < j + 1 ∧ j < i + 1 := by
    exact_mod_cast (show (i : ℝ) < j + (1 : ℝ) ∧ (j : ℝ) < i + (1 : ℝ) from
      ⟨by linarith, by linarith⟩)
  have hij : i = j := by omega
  subst j
  exact Fin.ext (by exact_mod_cast hi.symm.trans hj)

private lemma twist_bound {a b x y A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ A)
    (hx : |x| ≤ B) (hy : |y| ≤ B) : |twist a b x y| ≤ 4 * A * B := by
  unfold twist
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := abs_sub (a * y) (b * x)
  rw [abs_mul, abs_mul] at h
  linarith [mul_le_mul ha hy (abs_nonneg _) ((abs_nonneg _).trans ha),
    mul_le_mul hb hx (abs_nonneg _) ((abs_nonneg _).trans hb)]

private def onSeam (p : Coord) (k : Color) :=
  ∃ c l, fits k p c ∧ |shear c p - seam (off c) l| ≤ 1

private lemma centers_close {t : ℝ} {i j : ℤ}
    (hi : |t - i| ≤ 7 / 4) (hj : |t - j| ≤ 7 / 4) : j ∈ Icc (i - 3) (i + 3) := by
  rw [abs_le] at hi hj
  have h : i - 4 < j ∧ j < i + 4 := by
    exact_mod_cast (show (i : ℝ) - 4 < j ∧ (j : ℝ) < i + 4 from ⟨by linarith, by linarith⟩)
  rw [mem_Icc]
  omega

private lemma seams_differ {k l : Color} {p : Coord} (hk : onSeam p k) (hl : onSeam p l) :
    ¬ l < k := by
  intro hlt
  obtain ⟨c, i, ⟨hc, _, hx, hy⟩, hi⟩ := hk
  obtain ⟨d, m, ⟨hd, _, hx', hy'⟩, hm⟩ := hl
  have hx₀ := centers_close hx hx'
  have hy₀ := centers_close hy hy'
  have hr : rank d < rank c := by
    unfold aligned at hc hd
    simpa only [rank, hd, hc, Int.toNat_natCast] using (show l.val < k.val from hlt)
  have hf := (offsets 4).choose_spec c d (by unfold rank; omega) hr
    (mem_product.mpr ⟨hx₀, hy₀⟩) i m
  have bound {u v : ℤ} (h : u ∈ Icc (v - 3) (v + 3)) : |(u : ℝ) - v| ≤ 3 := by
    rw [mem_Icc] at h
    exact_mod_cast (show |u - v| ≤ 3 by rw [abs_le]; omega)
  have he := twist_bound (bound hx₀) (bound hy₀) hx hy
  change 23 < |seam (off c) i - seam (off d) m - twist d.1 d.2 c.1 c.2| at hf
  apply (not_le.mpr hf)
  unfold shear at hi hm
  unfold twist at hi hm he ⊢
  rw [abs_le] at hi hm he ⊢
  constructor <;> linarith

private lemma coverage (p : Coord) : ∃ k b, inside k p b := by
  classical
  -- Two horizontal coordinates can each exclude one color, and the seams at most one more.
  let s := univ.filter (misses p.x) ∪ univ.filter (misses p.y) ∪ univ.filter (onSeam p)
  have hv : #{k | onSeam p k} ≤ 1 := by
    apply card_le_one.mpr
    intro k hk l hl
    exact le_antisymm (not_lt.mp (seams_differ (mem_filter.mp hk).2 (mem_filter.mp hl).2))
      (not_lt.mp (seams_differ (mem_filter.mp hl).2 (mem_filter.mp hk).2))
  have hs : #s < #(univ : Finset Color) := by
    have h := (card_union_le (univ.filter (misses p.x)) (univ.filter (misses p.y))).trans
      (Nat.add_le_add (misses_card p.x) (misses_card p.y))
    exact lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add h hv)) (by decide)
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [s, mem_union, mem_filter, mem_univ, true_and, not_or, misses, not_not] at hk
  obtain ⟨⟨⟨x, hx, hx'⟩, y, hy, hy'⟩, h⟩ := hk
  let c : Center := (x, y)
  have hc : fits k p c := ⟨hx, hy, hx', hy'⟩
  let t := (shear c p - 100 * off c) / 5000
  let i := ⌊t⌋
  have hs₀ : seam (off c) i ≤ shear c p := by
    have := Int.floor_le t
    unfold seam i
    unfold t at *
    linarith
  have hs₁ : shear c p ≤ seam (off c) (i + 1) := by
    have := Int.lt_floor_add_one t
    unfold seam i
    push_cast
    unfold t at *
    linarith
  have hn (l : ℤ) : ¬ |shear c p - seam (off c) l| ≤ 1 := fun he => h ⟨c, l, hc, he⟩
  have hu := hn i
  have hw := hn (i + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr hs₀)] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr hs₁)] at hw
  have hd : seam (off c) (i + 1) = seam (off c) i + 5000 := by
    unfold seam
    push_cast
    ring
  refine ⟨k, (c, i), hc, ?_, ?_⟩ <;> dsimp only <;> linarith

-- § Diameter and separation

private lemma shear_eq (c : Center) (p q : Coord) :
    shear c q - shear c p =
      vertical p q + twist (p.x - c.1) (p.y - c.2) (q.x - p.x) (q.y - p.y) := by
  unfold shear vertical twist
  ring

private lemma box_bounds {k : Color} {p q : Coord} {b : Box} (hp : inside k p b)
    (hq : inside k q b) : |p.x - q.x| ≤ 4 ∧ |p.y - q.y| ≤ 4 ∧ |vertical p q| ≤ 5100 := by
  obtain ⟨⟨_, _, hx, hy⟩, hp₁, hp₂⟩ := hp
  obtain ⟨⟨_, _, hx', hy'⟩, hq₁, hq₂⟩ := hq
  have h {x y t : ℝ} (h₁ : |x - t| ≤ 7 / 4) (h₂ : |y - t| ≤ 7 / 4) : |x - y| ≤ 4 := by
    rw [abs_le] at *
    constructor <;> linarith
  refine ⟨h hx hx', h hy hy', ?_⟩
  have he := twist_bound hx hy (h hx' hx) (h hy' hy)
  rw [abs_le] at he ⊢
  constructor <;> linarith [shear_eq b.1 p q]

private lemma box_unique {k : Color} {p q : Coord} {b b' : Box} (hp : inside k p b)
    (hq : inside k q b') (hx : |p.x - q.x| ≤ 1 / 50) (hy : |p.y - q.y| ≤ 1 / 50)
    (hv : |vertical p q| ≤ 1 / 100) : b = b' := by
  obtain ⟨⟨ha, hb, h₁, h₂⟩, hp₁, hp₂⟩ := hp
  obtain ⟨⟨ha', hb', h₃, h₄⟩, hq₁, hq₂⟩ := hq
  have same {x y : ℝ} {i j : ℤ} (hi : aligned k i) (hj : aligned k j)
      (h : |x - i| ≤ 7 / 4) (h' : |y - j| ≤ 7 / 4) (hd : |x - y| ≤ 1 / 50) : i = j := by
    rw [abs_le] at h h' hd
    have hu : i < j + 4 ∧ j < i + 4 := by
      exact_mod_cast (show (i : ℝ) < j + (4 : ℝ) ∧ (j : ℝ) < i + (4 : ℝ) from
        ⟨by linarith, by linarith⟩)
    unfold aligned at hi hj
    omega
  have hc : b.1 = b'.1 := Prod.ext (same ha ha' h₁ h₃ hx) (same hb hb' h₂ h₄ hy)
  apply Prod.ext hc
  rw [← hc] at hq₁ hq₂
  rw [abs_sub_comm] at hx hy
  have he := twist_bound h₁ h₂ hx hy
  rw [abs_le] at hv he
  have hd := shear_eq b.1 p q
  unfold seam at hp₁ hp₂ hq₁ hq₂
  have ht : b.2 < b'.2 + 1 ∧ b'.2 < b.2 + 1 := by
    exact_mod_cast (show (b.2 : ℝ) < b'.2 + (1 : ℝ) ∧ (b'.2 : ℝ) < b.2 + (1 : ℝ) from
      ⟨by linarith, by linarith⟩)
  omega

private def scale (j : ℕ) : ℝ := ((100000000 : ℝ) ^ j)⁻¹

private lemma scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

private lemma scale_succ (j : ℕ) : scale (j + 1) = scale j / 100000000 := by
  rw [scale, pow_succ, mul_inv, scale, div_eq_mul_inv]

private lemma scale_anti : Antitone scale := by
  apply antitone_nat_of_succ_le
  intro i
  rw [scale_succ]
  linarith [scale_pos i]

private def core (k : Color) (j : ℕ) (b : Box) (x : Ball) :=
  chart j x ∧ height x ≤ scale j ∧ inside k (coord j (scale j) x) b

private lemma diameter {k : Color} {j : ℕ} {b : Box} {x y : Ball}
    (hx : core k j b x) (hy : core k j b y) : δ x y ≤ 128 * scale j := by
  obtain ⟨h, h', hv⟩ := box_bounds hx.2.2 hy.2.2
  exact (delta_le _ _).trans (coord_far (scale_pos j) hx.1 hy.1 hx.2.1 hy.2.1 h h' hv)

private lemma separated {k : Color} {j : ℕ} {b c : Box} {x y : Ball}
    (hx : core k j b x) (hy : core k j c y) (hd : δ x y ≤ scale j / 100) : b = c := by
  by_cases h : x = y
  · subst y
    exact box_unique hx.2.2 hy.2.2 (by norm_num) (by norm_num)
      (by simp [vertical, twist, mul_comm])
  rw [δ, ite_eq_right h] at hd
  obtain ⟨h₁, h₂, h₃⟩ := coord_near (scale_pos j) hx.1 hy.1 hd
  exact box_unique hx.2.2 hy.2.2 h₁ h₂ h₃

-- § Padding. A route records only the levels at which a box is added.

private def near (k : Color) (j : ℕ) (b : Box) (x : Ball) :=
  ∃ u, core k j b u ∧ δ x u ≤ scale j / 1000

private lemma near_diam {k : Color} {j : ℕ} {b : Box} {x y : Ball}
    (hx : near k j b x) (hy : near k j b y) : δ x y ≤ 129 * scale j := by
  obtain ⟨u, hu, h₁⟩ := hx
  obtain ⟨v, hv, h₂⟩ := hy
  linarith [triangle x u y, triangle u v y, diameter hu hv, delta_comm v y, scale_pos j]

private inductive Route (k : Color) (j : ℕ) (b : Box) : ℕ → Ball → Prop
  | start {x} : core k j b x → Route k j b j x
  | jump {s t x y c} : Route k j b s x → s < t → near k t c x → near k t c y →
      Route k j b t y

private def padded (k : Color) (j : ℕ) (b : Box) (x : Ball) := ∃ n, Route k j b n x

-- A jump to level v costs at most 129 times its scale. The scale ratio lets us
-- telescope this against the decrease of the scale divided by 100000.
private lemma truncate_route {k : Color} {j n : ℕ} {b : Box} {x : Ball}
    (h : Route k j b n x) {t : ℕ} (ht : j ≤ t) :
    ∃ s y, s ≤ t ∧ Route k j b s y ∧ δ x y ≤ (scale t - scale (max t n)) / 100000 := by
  induction h with
  | start hx =>
    exact ⟨_, _, ht, .start hx, by simp [delta_self, max_eq_left ht]⟩
  | @jump u v x y c hu huv hx hy ih =>
    by_cases hv : v ≤ t
    · exact ⟨_, _, hv, .jump hu huv hx hy, by simp [delta_self, max_eq_left hv]⟩
    obtain ⟨s, z, hs, hz, hd⟩ := ih
    refine ⟨s, z, hs, hz, ?_⟩
    have hle := scale_anti (show max t u + 1 ≤ v by omega)
    rw [scale_succ] at hle
    rw [max_eq_right (by omega : t ≤ v)]
    linarith [triangle y x z, near_diam hy hx, scale_pos v]

private lemma prefix_route {k : Color} {j t : ℕ} {b : Box} {x : Ball}
    (hx : padded k j b x) (ht : j ≤ t) :
    ∃ s y, s ≤ t ∧ Route k j b s y ∧ δ x y ≤ scale t / 100000 := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨s, y, hs, hy, hd⟩ := truncate_route hn ht
  exact ⟨s, y, hs, hy, by linarith [scale_pos (max t n)]⟩

private lemma route_level {k : Color} {j n : ℕ} {b : Box} {x : Ball}
    (h : Route k j b n x) : j ≤ n := by
  induction h with
  | start => exact le_rfl
  | jump _ h _ _ ih => exact ih.trans h.le

private lemma to_core {k : Color} {j : ℕ} {b : Box} {x : Ball} (hx : padded k j b x) :
    ∃ u, core k j b u ∧ δ x u ≤ scale j / 100000 := by
  obtain ⟨s, y, hs, hy, hd⟩ := prefix_route hx le_rfl
  cases hy with
  | start h => exact ⟨_, h, hd⟩
  | jump h h' => exact (not_lt_of_ge (hs.trans (route_level h)) h').elim

private lemma padded_unique {k : Color} {j : ℕ} {b c : Box} {x : Ball}
    (hx : padded k j b x) (hy : padded k j c x) : b = c := by
  obtain ⟨u, hu, h₁⟩ := to_core hx
  obtain ⟨v, hv, h₂⟩ := to_core hy
  exact separated hu hv (by linarith [triangle u x v, delta_comm x u, scale_pos j])

private lemma padded_diam {k : Color} {j : ℕ} {b : Box} {x y : Ball}
    (hx : padded k j b x) (hy : padded k j b y) : δ x y ≤ 129 * scale j := by
  obtain ⟨u, hu, h₁⟩ := to_core hx
  obtain ⟨v, hv, h₂⟩ := to_core hy
  exact near_diam (k := k) (b := b) ⟨u, hu, by linarith [scale_pos j]⟩
    ⟨v, hv, by linarith [scale_pos j]⟩

-- At a meeting, the coarser route can jump into the finer box. If it already
-- jumped at level t, separation forces that jump to be into the same box.
private lemma padding {k : Color} {j t : ℕ} {b c : Box} {x y z : Ball}
    (hjt : j < t) (hx : padded k j b x) (hx' : padded k t c x) (hy : padded k t c y)
    (hd : δ y z ≤ scale t / 2000) : padded k j b z := by
  obtain ⟨s, w, hs, hw, h₁⟩ := prefix_route hx hjt.le
  obtain ⟨u, hu, h₂⟩ := to_core hx'
  obtain ⟨v, hv, h₃⟩ := to_core hy
  have hw' : near k t c w :=
    ⟨u, hu, by linarith [delta_comm w x, triangle w x u, scale_pos t]⟩
  have hz : near k t c z :=
    ⟨v, hv, by linarith [delta_comm z y, triangle z y v, scale_pos t]⟩
  rcases hs.eq_or_lt with rfl | hlt
  · cases hw with
    | start => exact (lt_irrefl _ hjt).elim
    | @jump r s q w d h hr hq hw =>
      obtain ⟨a, ha, h₄⟩ := hw
      obtain ⟨a', ha', h₅⟩ := hw'
      have he := separated ha ha' (by linarith [triangle a w a', delta_comm a w, scale_pos s])
      subst d
      exact ⟨_, .jump h hr hq hz⟩
  · exact ⟨_, .jump hw hlt hw' hz⟩

-- § Shared boxes are an initial segment on each of the two branches.

private abbrev Vertex := Ball × ℕ

open scoped Classical in
private def shared (k : Color) (x y : Vertex) : Finset ℕ :=
  {j ∈ range x.2 | j < y.2 ∧ ∃ b, padded k j b x.1 ∧ padded k j b y.1}

private lemma mem_shared {k : Color} {x y : Vertex} {j : ℕ} : j ∈ shared k x y ↔
    j < x.2 ∧ j < y.2 ∧ ∃ b, padded k j b x.1 ∧ padded k j b y.1 := by
  classical
  simp only [shared, mem_filter, mem_range]

private lemma shared_comm (k : Color) (x y : Vertex) : shared k x y = shared k y x := by
  ext i
  simp only [mem_shared, and_comm, and_left_comm]

private lemma shared_sub (k : Color) (x y : Vertex) : shared k x y ⊆ shared k x x := by
  intro j hj
  obtain ⟨h₁, _, b, hx, _⟩ := mem_shared.mp hj
  exact mem_shared.mpr ⟨h₁, h₁, b, hx, hx⟩

private lemma initial {k : Color} {x y z : Vertex} {i j : ℕ} (hi : i ∈ shared k x y)
    (hj : j ∈ shared k y z) (hij : i ≤ j) : i ∈ shared k x z := by
  obtain ⟨hi, _, b, hx, hy⟩ := mem_shared.mp hi
  obtain ⟨_, hj, c, hy', hz⟩ := mem_shared.mp hj
  refine mem_shared.mpr ⟨hi, hij.trans_lt hj, b, hx, ?_⟩
  rcases hij.eq_or_lt with rfl | h
  · rwa [padded_unique hy hy']
  · exact padding h hy hy' hz (by rw [delta_self]; exact div_nonneg (scale_pos _).le (by norm_num))

private lemma shared_fork (k : Color) (x y z : Vertex) :
    shared k x y ⊆ shared k x z ∨ shared k y z ⊆ shared k x z := by
  by_cases h : shared k x y ⊆ shared k x z
  · exact Or.inl h
  obtain ⟨i, hi, hnot⟩ := not_subset.mp h
  right
  intro j hj
  rcases le_total i j with h | h
  · exact (hnot (initial hi hj h)).elim
  · rw [shared_comm k x y] at hi
    rw [shared_comm k y z] at hj
    rw [shared_comm k x z]
    exact initial hj hi h

-- § Fill in all real heights on each branch, then identify coincident prefixes.

private structure Stem (k : Color) where
  v : Vertex
  h : ℝ
  hn : 0 ≤ h
  cap : h ≤ #(shared k v v)

namespace Stem

variable {k : Fin 4}

private def fork (x y : Stem k) : ℝ := min (min x.h y.h) #(shared k x.v y.v)

private lemma fork_self (x : Stem k) : fork x x = x.h := by
  rw [fork, min_self, min_eq_left x.cap]

private lemma fork_comm (x y : Stem k) : fork x y = fork y x := by
  rw [fork, fork, shared_comm k x.v y.v, min_comm x.h y.h]

private lemma fork_left (x y : Stem k) : fork x y ≤ x.h :=
  (min_le_left _ _).trans (min_le_left _ _)

private lemma fork_right (x y : Stem k) : fork x y ≤ y.h :=
  (min_le_left _ _).trans (min_le_right _ _)

private lemma fork_min (x y z : Stem k) : min (fork x y) (fork y z) ≤ fork x z := by
  refine le_min (le_min ((min_le_left _ _).trans (fork_left x y))
    ((min_le_right _ _).trans (fork_right y z))) ?_
  rcases shared_fork k x.v y.v z.v with h | h
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (Nat.cast_le.mpr (card_le_card h)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (Nat.cast_le.mpr (card_le_card h)))

private instance instPseudoMetricSpace : PseudoMetricSpace (Stem k) where
  dist x y := x.h + y.h - 2 * fork x y
  dist_self x := by rw [fork_self]; ring
  dist_comm x y := by rw [fork_comm x y]; ring
  dist_triangle x y z := by
    rcases min_le_iff.mp (fork_min x y z) with h | h <;>
      linarith [fork_right x y, fork_left y z]

private abbrev Tree (k : Color) := SeparationQuotient (Stem k)

private def pt (x : Stem k) : Tree k := SeparationQuotient.mk x

private lemma pt_dist (x y : Stem k) : dist x.pt y.pt = x.h + y.h - 2 * fork x y := rfl

private lemma hyper (x y z w : Stem k) :
    min (gromovProduct w.pt x.pt y.pt) (gromovProduct w.pt y.pt z.pt) ≤
      gromovProduct w.pt x.pt z.pt := by
  let o : Stem k := ⟨w.v, 0, le_rfl, Nat.cast_nonneg _⟩
  have root_dist (a : Stem k) : dist o a = a.h := by
    change 0 + a.h - 2 * min (min 0 a.h) (#(shared k o.v a.v) : ℝ) = a.h
    rw [min_eq_left a.hn, min_eq_left (Nat.cast_nonneg _)]
    ring
  have root_product (a b : Stem k) : Metric.gromovProduct o a b = fork a b := by
    rw [Metric.gromovProduct_eq, root_dist, root_dist]
    change (a.h + b.h - (a.h + b.h - 2 * fork a b)) / 2 = _
    ring
  have h : Metric.IsDeltaHyperbolic (Stem k) (2 * 0) := by
    apply Metric.isDeltaHyperbolic_two_mul_of_basepoint (o := o) le_rfl
    intro a b c
    rw [root_product, root_product, root_product, sub_zero]
    exact fork_min a b c
  have key := h.four_point w x y z
  simp only [Metric.gromovProduct_eq, mul_zero, sub_zero] at key
  rw [dist_comm w x, dist_comm w y, dist_comm w z] at key
  exact key

private def down (x : Stem k) (t : ℝ) : Stem k where
  v := x.v
  h := max 0 (min t x.h)
  hn := le_max_left _ _
  cap := max_le (Nat.cast_nonneg _) ((min_le_right _ _).trans x.cap)

private lemma down_top (x : Stem k) : down x x.h = x := by
  simp [down, max_eq_right x.hn]

private lemma down_dist {x y : Stem k} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : s ≤ x.h) (hy : t ≤ y.h) :
    dist (down x s).pt (down y t).pt = s + t - 2 * min (min s t) (fork x y) := by
  rw [pt_dist, fork, fork]
  have he : min (min s t) (min x.h y.h) = min s t := min_eq_left (min_le_min hx hy)
  simp only [down, min_eq_left hx, min_eq_left hy, max_eq_right hs, max_eq_right ht,
    ← min_assoc, he]

private lemma same_dist {x : Stem k} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : s ≤ x.h) (hy : t ≤ x.h) :
    dist (down x s).pt (down x t).pt = |s - t| := by
  rw [down_dist hs ht hx hy, fork_self, min_eq_left ((min_le_left _ _).trans hx)]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

private lemma segment (x y : Stem k) :
    ∃ γ : ℝ → Tree k, γ 0 = x.pt ∧ γ (dist x.pt y.pt) = y.pt ∧
      ∀ s ∈ Set.Icc 0 (dist x.pt y.pt), ∀ t ∈ Set.Icc 0 (dist x.pt y.pt),
        dist (γ s) (γ t) = |s - t| := by
  let m := fork x y
  let a := x.h - m
  have hx : m ≤ x.h := fork_left x y
  have hy : m ≤ y.h := fork_right x y
  have hm : 0 ≤ m := le_min (le_min x.hn y.hn) (Nat.cast_nonneg _)
  have hd : dist x.pt y.pt = x.h + y.h - 2 * m := pt_dist x y
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  let γ := fun s => if s ≤ a then (down x (x.h - s)).pt else (down y (m + (s - a))).pt
  have cross (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ a) (hat : a ≤ t) (ht : t ≤ dist x.pt y.pt) :
      dist (down x (x.h - s)).pt (down y (m + (t - a))).pt = t - s := by
    dsimp only [a] at *
    rw [down_dist (by linarith) (by linarith) (by linarith) (by linarith),
      show fork x y = m from rfl, min_eq_right (le_min (by linarith) (by linarith))]
    ring
  refine ⟨γ, by simp [γ, ha, down_top], ?_, ?_⟩
  · dsimp only [γ]
    have hd' : m + (dist x.pt y.pt - a) = y.h := by unfold a; linarith
    split
    next h =>
      have he := cross (dist x.pt y.pt) (dist x.pt y.pt) dist_nonneg h
        (by unfold a; linarith) le_rfl
      rw [hd', down_top, sub_self] at he
      exact dist_eq_zero.mp he
    next => rw [hd', down_top]
  · rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
    dsimp only [γ]
    split_ifs with h h' h'
    · dsimp only [a] at *
      rw [same_dist (by linarith) (by linarith) (by linarith) (by linarith),
        show x.h - s - (x.h - t) = -(s - t) by ring, abs_neg]
    · rw [cross s t hs h (lt_of_not_ge h').le ht', abs_of_nonpos (by linarith)]
      ring
    · rw [dist_comm, cross t s ht h' (lt_of_not_ge h).le hs', abs_of_nonneg (by linarith)]
    · dsimp only [a] at *
      rw [same_dist (by linarith) (by linarith) (by linarith) (by linarith)]
      congr 1
      ring

private lemma tree (k : Color) : IsMetricTree (Tree k) := by
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
    exact segment x y
  · intro x y z w
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk y
    obtain ⟨z, rfl⟩ := SeparationQuotient.surjective_mk z
    obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk w
    exact hyper x y z w

private def tip (k : Color) (x : Vertex) : Stem k :=
  ⟨x, #(shared k x x), Nat.cast_nonneg _, le_rfl⟩

private def imagePt (x : Vertex) (k : Color) : Tree k := (tip k x).pt

private lemma image_dist (x y : Vertex) (k : Color) :
    dist (imagePt x k) (imagePt y k) =
      (#(shared k x x) : ℝ) + #(shared k y y) - 2 * #(shared k x y) := by
  have hx := card_le_card (shared_sub k x y)
  have hy := card_le_card (shared_sub k y x)
  rw [shared_comm k y x] at hy
  rw [imagePt, imagePt, pt_dist, fork, min_eq_right]
  · rfl
  · exact le_min (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)

end Stem

open Stem

-- § The two legs of a tree distance count unshared levels.

private def leg (k : Color) (x y : Vertex) := shared k x x \ shared k x y

private lemma leg_dist (x y : Vertex) (k : Color) :
    dist (imagePt x k) (imagePt y k) = (#(leg k x y) : ℝ) + #(leg k y x) := by
  rw [image_dist, leg, leg, card_sdiff_of_subset (shared_sub k x y),
    card_sdiff_of_subset (shared_sub k y x), Nat.cast_sub (card_le_card (shared_sub k x y)),
    Nat.cast_sub (card_le_card (shared_sub k y x)), shared_comm k y x]
  ring

-- Two unshared levels below the cutoff would force the earlier box to contain y.
private lemma leg_short {h : ℕ} {x y : Vertex} (k : Color) (hy : h ≤ y.2)
    (hd : ∀ j < h, δ x.1 y.1 ≤ scale j / 2000) : #(leg k x y) ≤ 1 + (x.2 - h) := by
  let early := leg k x y ∩ range h
  have he {i j : ℕ} (hi : i ∈ early) (hj : j ∈ early) : ¬ i < j := by
    intro hij
    obtain ⟨hi, hi'⟩ := mem_inter.mp hi
    obtain ⟨hj, hj'⟩ := mem_inter.mp hj
    obtain ⟨hi, hnot⟩ := mem_sdiff.mp hi
    obtain ⟨hi, _, b, hb, _⟩ := mem_shared.mp hi
    obtain ⟨_, _, c, hc, _⟩ := mem_shared.mp (mem_sdiff.mp hj).1
    exact hnot (mem_shared.mpr ⟨hi, (mem_range.mp hi').trans_le hy, b, hb,
      padding hij hb hc hc (hd j (mem_range.mp hj'))⟩)
  have hs : #early ≤ 1 := card_le_one.mpr fun _ hi _ hj =>
    le_antisymm (not_lt.mp (he hj hi)) (not_lt.mp (he hi hj))
  have hsub : leg k x y ⊆ early ∪ Ico h x.2 := by
    intro i hi
    rcases lt_or_ge i h with h' | h'
    · exact mem_union_left _ (mem_inter.mpr ⟨hi, mem_range.mpr h'⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨h', (mem_shared.mp (mem_sdiff.mp hi).1).1⟩)
  have ht := (card_le_card hsub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at ht
  omega

private lemma dist_upper {h : ℕ} {x y : Vertex} (hx : h ≤ x.2) (hy : h ≤ y.2)
    (hd : ∀ j < h, δ x.1 y.1 ≤ scale j / 2000) :
    dist (imagePt x) (imagePt y) ≤ (x.2 : ℝ) + y.2 - 2 * h + 2 := by
  have hx' : (h : ℝ) ≤ x.2 := by exact_mod_cast hx
  have hy' : (h : ℝ) ≤ y.2 := by exact_mod_cast hy
  apply (dist_pi_le_iff (by linarith)).mpr
  intro k
  rw [leg_dist]
  have hxk := Nat.cast_le (α := ℝ) |>.mpr (leg_short k hy hd)
  have hyk := Nat.cast_le (α := ℝ) |>.mpr
    (leg_short k hx (fun j hj => by rw [delta_comm]; exact hd j hj))
  rw [Nat.cast_add, Nat.cast_sub hx, Nat.cast_one] at hxk
  rw [Nat.cast_add, Nat.cast_sub hy, Nat.cast_one] at hyk
  linarith

-- Each pair of consecutive levels beyond the cutoff sees both hemispheres,
-- so one of its levels contributes to at least one leg.
private lemma leg_long {h : ℕ} {x y : Vertex} (hx : ∀ j < x.2, height x.1 ≤ scale j)
    (hd : ∀ k j, h + 2 ≤ j → j ∉ shared k x y) :
    x.2 ≤ h + 3 + 2 * ∑ k, #(leg k x y) := by
  let spans (k : Color) := leg k x y ∪ (leg k x y).image Nat.pred
  have covers (j : ℕ) (hj : j < x.2) (hj' : h + 2 ≤ j) (hc : chart j x.1) :
      ∃ k, j ∈ leg k x y := by
    obtain ⟨k, b, hb⟩ := coverage (coord j (scale j) x.1)
    have hp : padded k j b x.1 := ⟨j, .start ⟨hc, hx j hj, hb⟩⟩
    exact ⟨k, mem_sdiff.mpr ⟨mem_shared.mpr ⟨hj, hj, b, hp, hp⟩, hd k j hj'⟩⟩
  have hs : Ico (h + 2) (x.2 - 1) ⊆ univ.biUnion spans := by
    intro j hj
    obtain ⟨hl, hu⟩ := mem_Ico.mp hj
    rcases charts j x.1 with hc | hc
    · obtain ⟨k, hk⟩ := covers j (by omega) hl hc
      exact mem_biUnion.mpr ⟨k, mem_univ _, mem_union_left _ hk⟩
    · obtain ⟨k, hk⟩ := covers (j + 1) (by omega) (by omega) hc
      exact mem_biUnion.mpr ⟨k, mem_univ _, mem_union_right _ (mem_image.mpr ⟨_, hk, rfl⟩)⟩
  have hu : #(univ.biUnion spans) ≤ 2 * ∑ k, #(leg k x y) := by
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun k _ => ?_)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have ht := (card_le_card hs).trans hu
  rw [Nat.card_Ico] at ht
  omega

private lemma dist_lower {h : ℕ} {x y : Vertex} (hx : ∀ j < x.2, height x.1 ≤ scale j)
    (hy : ∀ j < y.2, height y.1 ≤ scale j) (hd : ∀ k j, h + 2 ≤ j → j ∉ shared k x y) :
    (x.2 : ℝ) + y.2 - 2 * h ≤ 8 * dist (imagePt x) (imagePt y) + 6 := by
  have hx' := Nat.cast_le (α := ℝ) |>.mpr (leg_long hx hd)
  have hy' := Nat.cast_le (α := ℝ) |>.mpr
    (leg_long hy (h := h) (y := x) (fun k j hj => by rw [shared_comm]; exact hd k j hj))
  push_cast at hx' hy'
  have hsum : (∑ k, ((#(leg k x y) : ℝ) + #(leg k y x))) ≤
      ∑ _k : Color, dist (imagePt x) (imagePt y) := by
    apply sum_le_sum
    intro k _
    rw [← leg_dist]
    exact dist_le_pi_dist _ _ k
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

-- § Logarithmic depth

private def unitLen : ℝ := Real.log 100000000

private lemma unitLen_ge : 1 ≤ unitLen := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2)
    (by norm_num : (2 : ℝ) ^ 2 ≤ 100000000)
  rw [Real.log_pow] at h'
  norm_num at h h'
  unfold unitLen
  linarith

private lemma unitLen_pos : 0 < unitLen := zero_lt_one.trans_le unitLen_ge

private def depth (t : ℝ) : ℕ := ⌊-Real.log t / unitLen⌋₊

private lemma log_scale (j : ℕ) : Real.log (scale j) = -(j : ℝ) * unitLen := by
  rw [scale, Real.log_inv, Real.log_pow, unitLen, neg_mul]

private lemma depth_upper {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    (depth t : ℝ) * unitLen ≤ -Real.log t := by
  apply (le_div_iff₀ unitLen_pos).mp
  exact Nat.floor_le (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht.le hu)) unitLen_pos.le)

private lemma depth_lower (t : ℝ) :
    -Real.log t < ((depth t : ℝ) + 1) * unitLen :=
  (div_lt_iff₀ unitLen_pos).mp (Nat.lt_floor_add_one _)

private lemma depth_zero {t : ℝ} (ht : 1 < t) : depth t = 0 :=
  Nat.floor_eq_zero.mpr
    ((div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_pos ht).le) unitLen_pos.le).trans_lt
      zero_lt_one)

private lemma scale_depth {t : ℝ} (ht : 0 < t) (j : ℕ) (hj : j < depth t) :
    t ≤ scale j / 100000000 := by
  rw [← scale_succ]
  apply (Real.log_le_log_iff ht (scale_pos _)).mp
  rw [log_scale]
  have hle : ((j + 1 : ℕ) : ℝ) ≤ depth t := by exact_mod_cast hj
  have hu : t ≤ 1 := by
    by_contra! h
    rw [depth_zero h] at hj
    exact Nat.not_lt_zero _ hj
  linarith [depth_upper ht hu, mul_le_mul_of_nonneg_right hle unitLen_pos.le]

private lemma depth_scale_lt {t : ℝ} (ht : 0 < t) : scale (depth t + 1) < t := by
  apply (Real.log_lt_log_iff (scale_pos _) ht).mp
  rw [log_scale, Nat.cast_add, Nat.cast_one]
  linarith [depth_lower t]

private def vertex (x : Ball) : Vertex := (x, depth (height x))

private def joint (x y : Ball) := max (max (height x) (height y)) (ρ x y)

private lemma joint_pos (x y : Ball) : 0 < joint x y :=
  (height_pos x).trans_le ((le_max_left _ _).trans (le_max_left _ _))

private lemma at_level (x : Ball) (j : ℕ) (hj : j < (vertex x).2) : height x ≤ scale j :=
  (scale_depth (height_pos x) j hj).trans (by linarith [scale_pos j])

private lemma rho_self (x : Ball) : ρ x x = height x := by
  unfold ρ gap height
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (unit_sq x).le)]

private lemma no_shared (x y : Ball) (k : Color) (j : ℕ) (hj : depth (joint x y) + 2 ≤ j) :
    j ∉ shared k (vertex x) (vertex y) := by
  intro h
  obtain ⟨hx, hy, b, hb, hb'⟩ := mem_shared.mp h
  have hx' := at_level x j hx
  have hy' := at_level y j hy
  have hu : joint x y ≤ 129 * scale j := by
    refine max_le (max_le (by linarith [scale_pos j]) (by linarith [scale_pos j])) ?_
    by_cases he : x = y
    · rw [he, rho_self]
      linarith [scale_pos j]
    · have hd : δ x y ≤ 129 * scale j := padded_diam hb hb'
      rwa [δ, ite_eq_right he] at hd
  have hl := scale_anti hj
  rw [show depth (joint x y) + 2 = depth (joint x y) + 1 + 1 from rfl, scale_succ] at hl
  linarith [depth_scale_lt (joint_pos x y), scale_pos j]

private def embedding (x : Ball) := imagePt (vertex x)

private def steps (x y : Ball) : ℝ :=
  (depth (height x) : ℝ) + depth (height y) - 2 * depth (joint x y)

private lemma steps_estimate (x y : Ball) :
    dist (embedding x) (embedding y) ≤ steps x y + 2 ∧
    steps x y ≤ 8 * dist (embedding x) (embedding y) + 6 := by
  have le {t : ℝ} (ht : 0 < t) (hu : t ≤ joint x y) : depth (joint x y) ≤ depth t :=
    Nat.floor_mono (div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ht hu)) unitLen_pos.le)
  refine ⟨dist_upper (h := depth (joint x y)) (x := vertex x) (y := vertex y)
    (le (height_pos x) ((le_max_left _ _).trans (le_max_left _ _)))
    (le (height_pos y) ((le_max_right _ _).trans (le_max_left _ _))) ?_,
    dist_lower (at_level x) (at_level y) (no_shared x y)⟩
  intro j hj
  exact (delta_le x y).trans ((le_max_right _ _).trans
    ((scale_depth (joint_pos x y) j hj).trans (by linarith [scale_pos j])))

-- § Comparison with the ball-model distance

private lemma log_arcosh {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ Real.arcosh u ∧ Real.arcosh u ≤ Real.log u + 1 := by
  have hp : 0 < u := zero_lt_one.trans_le hu
  have hs : Real.sqrt (u ^ 2 - 1) ≤ u := Real.sqrt_le_iff.mpr ⟨hp.le, by linarith⟩
  have he := Real.exp_arcosh hu
  constructor
  · exact (Real.log_le_iff_le_exp hp).mpr (by linarith [Real.sqrt_nonneg (u ^ 2 - 1)])
  · have h := Real.log_le_log (Real.exp_pos (Real.arcosh u))
      (by linarith : Real.exp (Real.arcosh u) ≤ 2 * u)
    rw [Real.log_exp, Real.log_mul (by norm_num) hp.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma joint_bounds (x y : Ball) :
    ‖gap x y‖ ≤ joint x y ^ 2 ∧ joint x y ^ 2 ≤ 2 * ‖gap x y‖ ∧ joint x y ≤ 2 := by
  have hx := gap_bounds x y
  have hy := (gap_bounds y x).2.1
  rw [← rho_sq, rho_comm y x, rho_sq] at hy
  refine ⟨?_, ?_, max_le (max_le (by linarith [height_le x]) (by linarith [height_le y])) hx.2.2⟩
  · rw [← rho_sq]
    exact pow_le_pow_left₀ (rho_nonneg x y) (le_max_right _ _) 2
  · unfold joint
    rcases max_choice (max (height x) (height y)) (ρ x y) with h | h <;> rw [h]
    · rcases max_choice (height x) (height y) with h | h <;> rw [h]
      · exact hx.2.1
      · exact hy
    · rw [rho_sq]
      linarith [norm_nonneg (gap x y)]

private lemma depth_bound {t : ℝ} (ht : 0 < t) (hu : t ≤ 2) :
    (depth t : ℝ) * unitLen ≤ -Real.log t + 1 := by
  rcases le_or_gt t 1 with h | h
  · linarith [depth_upper ht h]
  · rw [depth_zero h, Nat.cast_zero]
    linarith [Real.log_le_sub_one_of_pos ht]

private lemma distance_estimate (x y : Ball) :
    steps x y * unitLen ≤ chDist x y + 2 * unitLen + 1 ∧
    chDist x y ≤ steps x y * unitLen + 2 * unitLen + 3 := by
  have hx := height_pos x
  have hy := height_pos y
  have ht := mul_pos hx hy
  have hj := joint_pos x y
  have hg := (gap_bounds x y).1
  have hp := ht.trans_le hg
  obtain ⟨h₁, h₂, h₃⟩ := joint_bounds x y
  have hl := Real.log_le_log hp h₁
  have hu := Real.log_le_log (sq_pos_of_pos hj) h₂
  rw [Real.log_pow, Nat.cast_ofNat] at hl hu
  rw [Real.log_mul (by norm_num) hp.ne'] at hu
  have hc : chDist x y = Real.arcosh (‖gap x y‖ / (height x * height y)) := by
    rw [chDist, Real.sqrt_mul (sub_nonneg.mpr (unit_sq x).le)]
    rfl
  have ha := log_arcosh ((one_le_div ht).mpr hg)
  rw [Real.log_div hp.ne' ht.ne', Real.log_mul hx.ne' hy.ne', ← hc] at ha
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold steps
  constructor
  · linarith [depth_upper hx (height_le x), depth_upper hy (height_le y), depth_lower (joint x y)]
  · linarith [depth_lower (height x), depth_lower (height y), depth_bound hj h₃]

private lemma comparison (x y : Ball) :
    chDist x y / (10 * unitLen) - 20 ≤ dist (embedding x) (embedding y) ∧
    dist (embedding x) (embedding y) ≤ 10 * unitLen * chDist x y + 20 := by
  obtain ⟨h₁, h₂⟩ := steps_estimate x y
  obtain ⟨h₃, h₄⟩ := distance_estimate x y
  have hd : 0 ≤ dist (embedding x) (embedding y) := dist_nonneg
  have he := unitLen_ge
  have hp := unitLen_pos
  constructor
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity : 0 < 10 * unitLen)).mpr
    linarith [mul_le_mul_of_nonneg_right h₂ hp.le, mul_nonneg hd hp.le]
  · have hc : 0 ≤ chDist x y := by
      rw [chDist, Real.sqrt_mul (sub_nonneg.mpr (unit_sq x).le)]
      exact Real.arcosh_nonneg ((one_le_div (mul_pos (height_pos x) (height_pos y))).mpr
        (gap_bounds x y).1)
    have hd' : dist (embedding x) (embedding y) ≤ chDist x y + 5 := by
      apply le_of_mul_le_mul_right _ hp
      linarith [mul_le_mul_of_nonneg_right h₁ hp.le, mul_le_mul_of_nonneg_left he hc]
    linarith [mul_le_mul_of_nonneg_right he hc]

end

/--
Resolved true: Buyalo and Lebedeva (Theorem 6.6 and the example after it) show that the complex
hyperbolic plane admits a quasi-isometric embedding into the product of four simplicial metric
trees. Source: S. V. Buyalo (joint work with V. Schroeder), Embedding and nonembedding results in
asymptotic geometry, in Geometrie, Oberwolfach Reports 1 (2004), no. 47, p. 2504, DOI
10.4171/OWR/2004/47; resolution: S. Buyalo and N. Lebedeva, Dimensions of locally and asymptotically
self-similar spaces, Algebra i Analiz 19 (2007), no. 1; St. Petersburg Math. J. 19 (2008), 45-66,
DOI 10.1090/S1061-0022-07-00985-5, arXiv:math/0509433, Theorem 6.6: every cobounded, hyperbolic,
proper, geodesic space X admits a quasi-isometric embedding X → T_1 × ... × T_n into the n-fold
product of simplicial metric trees with n = dim ∂∞X + 1,
https://arxiv.org/abs/math/0509433.
-/
public theorem complexHyperbolicPlaneEmbedsInFourTrees_holds :
    complexHyperbolicPlaneEmbedsInFourTrees := by
  exact ⟨Stem.Tree, fun _ => inferInstance, Stem.tree, embedding, 10 * unitLen, 20,
    by linarith [unitLen_ge], by norm_num, comparison⟩

end MathlibExt.Geometry.ComplexHyperbolicPlaneFourTreesOWR761Problem005Wanted
