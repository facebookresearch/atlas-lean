/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Delone sets bi-Lipschitz to ℤ² are images of ℤ² under bi-Lipschitz maps of ℝ² (Navas' problem)

F. Adiceam et al., Open Problems and Conjectures Related to the Theory of Mathematical
Quasicrystals, Problem 2.6.1 (A. Navas, after Alestalo, Trotsenko and Väisälä): let `𝒟 ⊆ ℝ²` be a
Delone set BL to `ℤ²`. Does there exist a bi-Lipschitz map `L : ℝ² → ℝ²` with `L(𝒟) = ℤ²`?
-/

module

public import Mathlib.Analysis.AperiodicOrder.Delone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Displacement
import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Embedding
import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Filling
import MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014.Gluing
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.LocallyFinite
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014Wanted

@[expose] public section

/-!
Source: F. Adiceam, D. Damanik, F. Gähler, U. Grimm, A. Haynes, A. Julien, A. Navas, L. Sadun and B.
Weiss, Open Problems and Conjectures Related to the Theory of Mathematical Quasicrystals (2016),
arXiv:1604.06280, Problem 2.6.1 (A. Navas). UnsolvedMath record UM-06600014 (`AMR-065-0014`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A Delone set (uniformly discrete and relatively dense) is Mathlib's `Delone.DeloneSet`. "BL to `ℤ²`"
means there is a bijection `D → ℤ²` that is bi-Lipschitz for the Euclidean metric: `LipschitzWith`
and `AntilipschitzWith` of its restriction to `D` (the convention of
`Delone.DeloneSet.mapBilipschitz`), with a positive antilipschitz constant `K₁`, and likewise for
`L` (`AntilipschitzWith K₁ f` is `edist x y ≤ K₁ * edist (f x) (f y)`; `K₁ = 0` would force a
one-point domain, so the positivity only makes the bi-Lipschitz reading explicit). `L` is not
required to be onto in the statement, as in the source; a bi-Lipschitz self-map of `ℝ²` is onto
anyway.

## Proof

Work in `ℂ` with the inverse lattice bijection `g`. Draw a coarse grid near `g` by routing
polygonal arcs through rounded samples. Two different routes can meet only near a shared
endpoint, where straight radii separate them. There are finitely many boundary shapes up to
translation. Fill one copy of each shape by cutting along interior diagonals.

An escaping grid ray cannot enter the bounded image of another cell. This gives injectivity
of the glued map, and properness and invariance of domain give surjectivity. Continuous
induction along segments promotes local estimates on the tiles to global bounds in both
directions. The rescaled inverse leaves only a bounded displacement to correct.
-/

open scoped NNReal

/-- The integer lattice `ℤ²` inside the Euclidean plane. -/
def integerLattice : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i, ∃ k : ℤ, x i = k}

/-- Navas' problem (Adiceam et al., Open Problems ... Mathematical Quasicrystals, Problem 2.6.1):
for every Delone set `D ⊆ ℝ²` (Mathlib's `Delone.DeloneSet`) that is bi-Lipschitz equivalent to
`ℤ²` (a bijection `f : D → ℤ²` that is Lipschitz and antilipschitz, with a positive antilipschitz
constant, for the subspace metric) there is a bi-Lipschitz map `L : ℝ² → ℝ²` with `L(D) = ℤ²`. -/
def deloneBilipschitzRectification : Prop :=
  ∀ D : Delone.DeloneSet (EuclideanSpace ℝ (Fin 2)),
    (∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (K₁ K₂ : ℝ≥0),
      Set.BijOn f D integerLattice ∧ 0 < K₁ ∧
        AntilipschitzWith K₁ ((D : Set (EuclideanSpace ℝ (Fin 2))).domRestrict f) ∧
        LipschitzWith K₂ ((D : Set (EuclideanSpace ℝ (Fin 2))).domRestrict f)) →
    ∃ (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (K₁ K₂ : ℝ≥0),
      0 < K₁ ∧ AntilipschitzWith K₁ L ∧ LipschitzWith K₂ L ∧ L '' D = integerLattice

end

open scoped NNReal
open Set Function

private noncomputable def grid (i : ℤ × ℤ) : ℂ := i.1 + (i.2 : ℂ) * Complex.I

private theorem grid_sep {i j : ℤ × ℤ} (hne : i ≠ j) : 1 ≤ dist (grid i) (grid j) := by
  have hcoord {x y : ℤ} (h : x ≠ y) : 1 ≤ |(x : ℝ) - y| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  rw [dist_eq_norm]
  by_cases h : i.1 = j.1
  · have h' : i.2 ≠ j.2 := fun he ↦ hne (Prod.ext h he)
    exact le_trans (by simpa [grid] using hcoord h') (Complex.abs_im_le_norm _)
  · exact le_trans (by simpa [grid] using hcoord h) (Complex.abs_re_le_norm _)

private theorem grid_diff (i j k l : ℤ × ℤ) (hne : grid i - grid j ≠ grid k - grid l) :
    1 ≤ dist (grid i - grid j) (grid k - grid l) := by
  have sub (a b : ℤ × ℤ) : grid a - grid b = grid (a - b) := by
    simp only [grid, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
    ring
  rw [sub, sub] at hne ⊢
  exact grid_sep (fun he ↦ hne (congrArg grid he))

private theorem grid_range : range (Complex.orthonormalBasisOneI.repr ∘ grid) = integerLattice := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩ j
    fin_cases j
    · exact ⟨i.1, by simp [Complex.orthonormalBasisOneI_repr_apply, grid]⟩
    · exact ⟨i.2, by simp [Complex.orthonormalBasisOneI_repr_apply, grid]⟩
  · intro hx
    obtain ⟨a, ha⟩ := hx 0
    obtain ⟨b, hb⟩ := hx 1
    refine ⟨(a, b), ?_⟩
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    rw [comp_apply, LinearIsometryEquiv.symm_apply_apply,
      Complex.orthonormalBasisOneI_repr_symm_apply, ha, hb]
    simp [grid]

private def square : Set ℂ := {p | p.re ∈ Icc 0 1 ∧ p.im ∈ Icc 0 1}

private noncomputable def wire : Set ℂ := ⋃ i : ℤ × ℤ, (grid i + ·) '' frontier square

private def Polygonal (f : ℂ → ℂ) : Prop :=
  ContinuousOn f (frontier square) ∧ InjOn f (frontier square) ∧
    ∃ s : Set (ℂ × ℂ), s.Finite ∧ ∀ x ∈ frontier square, ∃ p ∈ s, f x = p.1 * x + p.2

private noncomputable def traceAt (H : ℂ → ℂ) (i : ℤ × ℤ) (z : ℂ) : ℂ :=
  H (grid i + z) - H (grid i)

private structure Drawing (g : ℤ × ℤ → ℂ) (H : ℂ → ℂ) (n : ℕ) : Prop where
  pos : 0 < n
  inj : InjOn H wire
  shape : ∀ i, Polygonal (traceAt H i)
  finite : (range fun i ↦ (frontier square).domRestrict (traceAt H i)).Finite
  near : ∃ M : ℝ, ∀ i, dist (H (grid i)) (g (n • i)) ≤ M

private abbrev Edge := (ℤ × ℤ) × Bool

private def unitStep : Bool → ℤ × ℤ
  | false => (1, 0)
  | true => (0, 1)

private def sample (n : ℕ) (e : Edge) (k : ℕ) := n • e.1 + k • unitStep e.2

private def ends (e : Edge) : Set (ℤ × ℤ) := {e.1, e.1 + unitStep e.2}

private noncomputable def point (n : ℝ) (e : Edge) (t : ℝ) : ℂ :=
  (n : ℂ) * grid e.1 + (t : ℂ) * grid (unitStep e.2)

private theorem grid_add (a b : ℤ × ℤ) : grid (a + b) = grid a + grid b := by
  simp only [grid, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

private theorem grid_smul (n : ℕ) (i : ℤ × ℤ) : grid (n • i) = (n : ℂ) * grid i := by
  simp [grid, nsmul_eq_mul]
  ring

private theorem point_sample (n : ℕ) (e : Edge) (k : ℕ) :
    grid (sample n e k) = point n e k := by
  simp only [sample, grid_add, grid_smul, point, Complex.ofReal_natCast]

private theorem point_zero (n : ℝ) (e : Edge) : point n e 0 = (n : ℂ) * grid e.1 := by
  simp [point]

private theorem point_last (n : ℝ) (e : Edge) :
    point n e n = (n : ℂ) * grid (e.1 + unitStep e.2) := by
  simp [point, grid_add, mul_add]

private theorem point_dist (n : ℝ) (e : Edge) (t u : ℝ) :
    dist (point n e t) (point n e u) = |t - u| := by
  have hone : ‖grid (unitStep e.2)‖ = 1 := by cases e.2 <;> simp [grid, unitStep]
  rw [point, point, dist_add_left, dist_eq_norm, ← sub_mul, norm_mul, hone,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, mul_one]

private theorem point_re_im (n : ℝ) (e : Edge) (t : ℝ) :
    (point n e t).re = n * e.1.1 + (if e.2 then 0 else t) ∧
    (point n e t).im = n * e.1.2 + (if e.2 then t else 0) := by
  cases e with | mk i dir => cases dir <;> simp [point, grid, unitStep]

private theorem axis_lower {n : ℝ} (hn : 0 < n) {a b : ℤ} (h : a < b) :
    n * a + n ≤ n * b := by
  have hab : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show a + 1 ≤ b by omega)
  simpa [mul_add] using mul_le_mul_of_nonneg_left hab hn.le

private theorem close_axis {n : ℝ} (hn : 0 < n) {a b : ℤ} {t u : ℝ}
    (hu : u ∈ Icc 0 n)
    (h₁ : |n * a + t - (n * b + u)| < t)
    (h₂ : |n * a + t - (n * b + u)| < n - t) : a = b ∧ 0 < u := by
  obtain ⟨h₁, h₁'⟩ := abs_lt.mp h₁
  obtain ⟨h₂, h₂'⟩ := abs_lt.mp h₂
  have he : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · linarith only [h₂, axis_lower hn h, hu.1]
    · exact h
    · linarith only [h₁', axis_lower hn h, hu.2]
  subst b
  exact ⟨rfl, by linarith⟩

private theorem point_gap {n t u : ℝ} (hn : 0 < n) {e f : Edge} (hne : e ≠ f)
    (ht : t ∈ Icc 0 n) (hu : u ∈ Icc 0 n) :
    min t (n - t) ≤ dist (point n e t) (point n f u) := by
  by_contra! h
  rw [dist_eq_norm] at h
  have hr := (Complex.abs_re_le_norm _).trans_lt h
  have hi := (Complex.abs_im_le_norm _).trans_lt h
  rw [Complex.sub_re, (point_re_im ..).1, (point_re_im ..).1] at hr
  rw [Complex.sub_im, (point_re_im ..).2, (point_re_im ..).2] at hi
  have hd {a b : ℤ} (h : |n * a - n * b| < min t (n - t)) : a = b := by
    obtain ⟨ha, hb⟩ := abs_lt.mp h
    rcases lt_trichotomy a b with h | h | h
    · linarith [axis_lower hn h, ht.2, min_le_left t (n-t)]
    · exact h
    · linarith [axis_lower hn h, ht.2, min_le_left t (n-t)]
  have he {a b : ℤ} {v : ℝ} (hv : v ∈ Icc 0 n)
      (h : |n * a + t - (n * b + v)| < min t (n - t)) :=
    close_axis hn hv (lt_min_iff.mp h).1 (lt_min_iff.mp h).2
  rcases e with ⟨i, _ | _⟩ <;> rcases f with ⟨j, _ | _⟩ <;> simp only [Bool.false_eq_true,
    ↓reduceIte, add_zero] at hr hi
  · exact hne (Prod.ext (Prod.ext (he hu hr).1 (hd hi)) rfl)
  · exact (lt_irrefl 0) (he (left_mem_Icc.mpr hn.le) (by simpa using hr)).2
  · exact (lt_irrefl 0) (he (left_mem_Icc.mpr hn.le) (by simpa using hi)).2
  · exact hne (Prod.ext (Prod.ext (hd hr) (he hu hi).1) rfl)

private theorem vertex_gap {n t : ℝ} (hn : 0 < n) {e : Edge} {j : ℤ × ℤ}
    (hj : j ∉ ends e) (ht : t ∈ Icc 0 n) :
    n ≤ dist (point n e t) ((n : ℂ) * grid j) := by
  by_contra! h
  rw [dist_eq_norm] at h
  have hr := (Complex.abs_re_le_norm _).trans_lt h
  have hi := (Complex.abs_im_le_norm _).trans_lt h
  rw [Complex.sub_re, (point_re_im ..).1] at hr
  rw [Complex.sub_im, (point_re_im ..).2] at hi
  have haxis {a b : ℤ} {s : ℝ} (hs : s ∈ Icc 0 n) (h : |n * a + s - n * b| < n) :
      b = a ∨ b = a + 1 ∧ 0 < s := by
    obtain ⟨ha, hb⟩ := abs_lt.mp h
    rcases lt_trichotomy a b with h | h | h
    · right
      have h₁ := axis_lower hn h
      refine ⟨?_, by linarith⟩
      by_contra he
      have h₂ := axis_lower hn (show a + 1 < b by omega)
      push_cast at h₂
      linarith [hs.2]
    · exact Or.inl h.symm
    · linarith [axis_lower hn h, hs.1]
  have hfix {a b : ℤ} (h : |n * a - n * b| < n) : b = a :=
    (haxis (left_mem_Icc.mpr hn.le) (by simpa using h)).resolve_right (fun h ↦ lt_irrefl _ h.2)
  rcases e with ⟨i, _ | _⟩ <;> simp only [grid, Bool.false_eq_true, ↓reduceIte, add_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.mul_im, Complex.add_im, mul_zero,
    zero_mul, mul_one, sub_zero, zero_add] at hr hi
  · have hy := hfix hi
    rcases haxis ht hr with hx | hx
    · exact hj (.inl (Prod.ext hx hy))
    · exact hj (.inr (show j = i + unitStep false from Prod.ext hx.1 (by simp [unitStep, hy])))
  · have hx := hfix hr
    rcases haxis ht hi with hy | hy
    · exact hj (.inl (Prod.ext hx hy))
    · exact hj (.inr (show j = i + unitStep true from Prod.ext (by simp [unitStep, hx]) hy.1))

private structure Net (z : ℤ × ℤ → ℂ) (n : ℕ) (A B L R : ℝ) : Prop where
  hn : 0 < n
  ha : 0 ≤ A
  hb : 0 ≤ B
  hl : L = B + 4
  hr : R = B * (A * (L + L + 4)) + 4 + L + 1
  large : A * (R + R + L + 4) < n
  lower : ∀ i j, dist (grid i) (grid j) ≤ A * (dist (z i) (z j) + 4)
  upper : ∀ i j, dist (z i) (z j) ≤ B * dist (grid i) (grid j) + 4
  lat : ∀ i, z i ∈ range grid

private def Tube (z : ℤ × ℤ → ℂ) (n : ℕ) (L : ℝ) (e : Edge) : Set ℂ :=
  {x | ∃ k ≤ n, dist x (z (sample n e k)) ≤ L}

private def Route (z : ℤ × ℤ → ℂ) (n : ℕ) (L R : ℝ) (e : Edge) : Set ℂ :=
  {x | (x ∈ Tube z n L e ∧ ∀ i ∈ ends e, R ≤ dist x (z (n • i))) ∨
    ∃ i ∈ ends e, ∃ y ∈ Tube z n L e, dist y (z (n • i)) = R ∧ x ∈ segment ℝ (z (n • i)) y}

section Separation

variable {z : ℤ × ℤ → ℂ} {n : ℕ} {A B L R : ℝ} (h : Net z n A B L R)

include h

private theorem Net.pos : 0 ≤ L ∧ 0 < R := by
  have := h.ha
  have := h.hb
  rw [h.hr, h.hl]
  constructor <;> positivity

private theorem Net.far {i j : ℤ × ℤ} (hne : i ≠ j) :
    R + R < dist (z (n • i)) (z (n • j)) := by
  have h₁ := h.lower (n • i) (n • j)
  rw [grid_smul, grid_smul, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_natCast,
    ← dist_eq_norm] at h₁
  have hn := (le_mul_of_one_le_right (Nat.cast_nonneg n) (grid_sep hne)).trans h₁
  by_contra! hx
  exact h.large.not_ge (hn.trans (mul_le_mul_of_nonneg_left (by linarith [h.pos.1]) h.ha))

private theorem Net.miss {e : Edge} {i : ℤ × ℤ} (hi : i ∉ ends e)
    {x : ℂ} (hx : x ∈ Tube z n L e) : R < dist x (z (n • i)) := by
  obtain ⟨k, hk, hkx⟩ := hx
  by_contra! he
  have h₁ := h.lower (sample n e k) (n • i)
  rw [point_sample, grid_smul, ← Complex.ofReal_natCast n] at h₁
  have ht : (k : ℝ) ∈ Icc 0 (n : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  have h₂ := (vertex_gap (Nat.cast_pos.mpr h.hn) hi ht).trans h₁
  refine h.large.not_ge (h₂.trans (mul_le_mul_of_nonneg_left ?_ h.ha))
  linarith [dist_triangle_left (z (sample n e k)) (z (n • i)) x, h.pos.2]

private theorem Net.cross {e f : Edge} (hne : e ≠ f) {x : ℂ}
    (hx : x ∈ Tube z n L e) (hy : x ∈ Tube z n L f) :
    ∃ i ∈ ends e, dist x (z (n • i)) < R := by
  obtain ⟨k, hk, hkx⟩ := hx
  obtain ⟨l, hl, hlx⟩ := hy
  have ht : (k : ℝ) ∈ Icc 0 (n : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
  have hu : (l : ℝ) ∈ Icc 0 (n : ℝ) := ⟨Nat.cast_nonneg _, by exact_mod_cast hl⟩
  have hs : dist (grid (sample n e k)) (grid (sample n f l)) ≤ A * (L + L + 4) := by
    refine (h.lower _ _).trans (mul_le_mul_of_nonneg_left ?_ h.ha)
    linarith [dist_triangle_left (z (sample n e k)) (z (sample n f l)) x]
  rw [point_sample, point_sample] at hs
  have hmin := (point_gap (Nat.cast_pos.mpr h.hn) hne ht hu).trans hs
  have hnear : ∃ i ∈ ends e, dist (grid (sample n e k)) (grid (n • i)) ≤ A * (L + L + 4) := by
    rcases le_total (k : ℝ) (n - (k : ℝ)) with hle | hle
    · rw [min_eq_left hle] at hmin
      refine ⟨e.1, .inl rfl, ?_⟩
      rw [point_sample, grid_smul, ← Complex.ofReal_natCast n, ← point_zero (e := e),
        point_dist, sub_zero, abs_of_nonneg ht.1]
      exact hmin
    · rw [min_eq_right hle] at hmin
      refine ⟨e.1 + unitStep e.2, .inr rfl, ?_⟩
      rw [point_sample, grid_smul, ← Complex.ofReal_natCast n, ← point_last (e := e),
        point_dist, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact hmin
  obtain ⟨i, hi, hd⟩ := hnear
  have hu' := (h.upper (sample n e k) (n • i)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hd h.hb) 4)
  exact ⟨i, hi, by linarith [dist_triangle x (z (sample n e k)) (z (n • i)), h.hr]⟩

private theorem Net.hit {e f : Edge} (hne : e ≠ f) {x : ℂ}
    (hx : x ∈ Route z n L R e) (hy : x ∈ Route z n L R f) :
    ∃ i ∈ ends e, i ∈ ends f ∧ x = z (n • i) := by
  have gate {e f : Edge} (hne : e ≠ f) {y : ℂ} (he : y ∈ Tube z n L e)
      (hf : y ∈ Tube z n L f) (hfar : ∀ i ∈ ends e, R ≤ dist y (z (n • i))) : False := by
    obtain ⟨i, hi, hlt⟩ := h.cross hne he hf
    exact hlt.not_ge (hfar i hi)
  have outer {e f : Edge} (hne : e ≠ f) (he : x ∈ Tube z n L e)
      (hfar : ∀ i ∈ ends e, R ≤ dist x (z (n • i))) (hf : x ∈ Route z n L R f) : False := by
    rcases hf with ⟨hf, _⟩ | ⟨i, _, y, hgy, hry, hs⟩
    · exact gate hne he hf hfar
    have hle := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hs)
    rw [dist_comm (z _), hry] at hle
    have hi : i ∈ ends e := Classical.byContradiction fun h' ↦ (h.miss h' he).not_ge hle
    rw [segment_eq_image_lineMap] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    have ht' := hfar i hi
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_comm (z _), hry] at ht'
    have ht1 : t = 1 := by nlinarith [ht.2, h.pos.2]
    subst t
    simp only [AffineMap.lineMap_apply_one] at he hfar
    exact gate hne he hgy hfar
  rcases hx with ⟨he, hfar⟩ | ⟨i, hi, u, hu, hru, hs⟩
  · exact (outer hne he hfar hy).elim
  rcases hy with ⟨hf, hfar⟩ | ⟨j, hj, v, hv, hrv, ht⟩
  · exact (outer hne.symm hf hfar (Or.inr ⟨i, hi, u, hu, hru, hs⟩)).elim
  have h₁ := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hs)
  have h₂ := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ ht)
  rw [dist_comm (z _), hru] at h₁
  rw [dist_comm (z _), hrv] at h₂
  have hij : i = j := by
    by_contra hn
    exact (h.far hn).not_ge ((dist_triangle_left _ _ x).trans (add_le_add h₁ h₂))
  subst j
  refine ⟨i, hi, hj, ?_⟩
  rw [segment_eq_image_lineMap] at hs ht
  obtain ⟨s, hsi, rfl⟩ := hs
  obtain ⟨t, hti, heq⟩ := ht
  have hd := congrArg (fun w ↦ dist w (z (n • i))) heq
  simp only [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hsi.1, abs_of_nonneg hti.1,
    show dist (z (n • i)) u = R by rw [dist_comm, hru],
    show dist (z (n • i)) v = R by rw [dist_comm, hrv]] at hd
  have hst := mul_right_cancel₀ h.pos.2.ne' hd
  subst t
  by_cases hs0 : s = 0
  · simp [hs0]
  have huv : v = u := by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at heq
    exact smul_right_injective ℂ hs0 (add_left_cancel heq)
  subst v
  obtain ⟨j, _, hj'⟩ := h.cross hne hu hv
  by_cases hji : j = i
  · subst j; exact (hj'.ne hru).elim
  exact ((h.far hji).not_ge ((dist_triangle_left _ _ u).trans (add_le_add hj'.le hru.le))).elim

end Separation

private theorem finite_factor {ι α β : Type*} {f : ι → α} {g : ι → β}
    (h : (range f).Finite) (hf : ∀ i j, f i = f j → g i = g j) : (range g).Finite := by
  have hs (a : range f) : ∃ i, f i = a := a.property
  choose i hi using hs
  have : Finite (range f) := h.to_subtype
  refine (finite_range (g ∘ i)).subset ?_
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, mem_range_self j⟩, hf _ _ (hi _)⟩

private theorem sample_zero (n : ℕ) (e : Edge) : sample n e 0 = n • e.1 := by
  simp [sample]

private theorem sample_last (n : ℕ) (e : Edge) : sample n e n = n • (e.1 + unitStep e.2) := by
  rw [sample, smul_add]

private theorem grid_inj : Injective grid := by
  intro i j h
  by_contra hn
  have := grid_sep hn
  rw [h, dist_self] at this
  norm_num at this

private structure Arcs (z : ℤ × ℤ → ℂ) (n : ℕ) (L R : ℝ) (P : Edge → ℝ → ℂ) : Prop where
  cont : ∀ e, ContinuousOn (P e) (Icc 0 1)
  inj : ∀ e, InjOn (P e) (Icc 0 1)
  start : ∀ e, P e 0 = z (n • e.1)
  finish : ∀ e, P e 1 = z (n • (e.1 + unitStep e.2))
  mem : ∀ e, MapsTo (P e) (Icc 0 1) (Route z n L R e)
  pieces : ∀ e, ∃ w : Set (ℂ × ℂ), w.Finite ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    ∃ p ∈ w, P e t = p.1 * t + p.2
  finite : (range fun e ↦ fun t ↦ P e t - P e 0).Finite

private theorem Net.arcs {z : ℤ × ℤ → ℂ} {n : ℕ} {A B L R : ℝ} (h : Net z n A B L R) :
    ∃ P, Arcs z n L R P := by
  let a (e : Edge) := z (n • e.1)
  let v (e : Edge) (k : ℕ) := z (sample n e (min k n)) - a e
  have vk (e : Edge) {k : ℕ} (hk : k ≤ n) : v e k = z (sample n e k) - a e := by
    simp only [v, min_eq_left hk]
  have v₀ (e) : v e 0 = 0 := by rw [vk e (Nat.zero_le _), sample_zero]; exact sub_self _
  have v₁ (e) : v e n = z (n • (e.1 + unitStep e.2)) - a e := by
    rw [vk e le_rfl, sample_last]
  have hs (e) (k) (hk : k < n) : dist (v e k) (v e (k + 1)) ≤ L := by
    rw [vk e hk.le, vk e hk, dist_sub_right]
    refine (h.upper _ _).trans ?_
    rw [point_sample, point_sample, point_dist, h.hl]
    simp
  have he (e) : R + R < dist (v e 0) (v e n) := by
    rw [vk e (Nat.zero_le _), sample_zero, v₁, dist_sub_right]
    apply h.far
    have hne : unitStep e.2 ≠ 0 := by cases e.2 <;> simp [unitStep]
    exact fun he ↦ hne (add_left_cancel (show e.1 + unitStep e.2 = e.1 + 0 by rw [add_zero, ← he]))
  have hfin : (range v).Finite := by
    let S := range grid ∩ Metric.closedBall (0 : ℂ) (B * n + 4)
    have hgrid := Metric.isClosedEmbedding_of_pairwise_le_dist (f := grid) zero_lt_one
      (fun _ _ h ↦ grid_sep h)
    have hf : S.Finite := by
      have hpre := hgrid.isCompact_preimage (isCompact_closedBall (0 : ℂ) (B * n + 4))
      refine (hpre.finite_of_discrete.image grid).subset ?_
      rintro _ ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    have hv (e : Edge) (k : Fin (n + 1)) : v e k ∈ S := by
      have hk : k.val ≤ n := by omega
      rw [vk e hk]
      constructor
      · obtain ⟨i, hi⟩ := h.lat (sample n e k)
        obtain ⟨j, hj⟩ := h.lat (n • e.1)
        refine ⟨i - j, ?_⟩
        unfold a
        rw [← hi, ← hj]
        simp only [grid, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring
      · rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        unfold a
        refine (h.upper _ _).trans ?_
        rw [← sample_zero n e, point_sample, point_sample, point_dist, Nat.cast_zero, sub_zero,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) h.hb) _
    let w (e : Edge) (k : Fin (n+1)) := v e k
    have hw : (range w).Finite := (Set.Finite.pi' (fun _ : Fin (n+1) ↦ hf)).subset (by
      rintro _ ⟨e, rfl⟩; exact hv e)
    refine finite_factor hw (fun i j hij ↦ ?_)
    funext k
    simpa [w, v] using congrFun hij ⟨min k n, by omega⟩
  let T := range v
  have : Finite T := hfin.to_subtype
  have steps (w : T) (j) (hj : j < n) : dist (w.val j) (w.val (j + 1)) ≤ L := by
    obtain ⟨e, he⟩ := w.property; rw [← he]; exact hs e j hj
  have sep (w : T) : R + R < dist (w.val 0) (w.val n) := by
    obtain ⟨e, he'⟩ := w.property; rw [← he']; exact he e
  choose f hc hi h₀ h₁ hpl hm using fun w : T ↦
    PlanarRouting.route w.val h.pos.1 h.pos.2 (steps w) (sep w)
  let r (e : Edge) : T := ⟨v e, mem_range_self e⟩
  let P (e : Edge) (t : ℝ) := a e + f (r e) t
  have start (e) : P e 0 = a e := by
    change a e + f (r e) 0 = a e
    rw [h₀, show (r e).val = v e from rfl, v₀, add_zero]
  refine ⟨P, fun e ↦ continuousOn_const.add (hc (r e)), fun e _ hx _ hy eq ↦
    hi _ hx hy (add_left_cancel eq), start, ?_, ?_, ?_, ?_⟩
  · intro e
    unfold P
    rw [h₁, show (r e).val = v e from rfl, v₁]; ring
  · intro e t ht
    have hh := hm (r e) t ht
    rw [show (r e).val = v e from rfl] at hh
    have shift {w : ℂ} (hw : ∃ k ≤ n, dist w (v e k) ≤ L) : a e + w ∈ Tube z n L e := by
      obtain ⟨k, hk, he⟩ := hw
      refine ⟨k, hk, ?_⟩
      rw [vk e hk, dist_comm, dist_sub_eq_dist_add_left, add_comm, dist_comm] at he
      exact he
    have endpt {o : ℂ} (ho : o ∈ ({v e 0, v e n} : Set ℂ)) :
        ∃ i ∈ ends e, a e + o = z (n • i) := by
      change o = v e 0 ∨ o = v e n at ho
      rcases ho with rfl | rfl
      · exact ⟨e.1, .inl rfl, by rw [v₀, add_zero]⟩
      · exact ⟨_, .inr rfl, by rw [v₁]; ring⟩
    rcases hh with ⟨hh, h₀', h₁'⟩ | ⟨o, ho, w, hw, hd, hseg⟩
    · refine Or.inl ⟨shift hh, fun i hmem ↦ ?_⟩
      unfold P
      change i = e.1 ∨ i = e.1 + unitStep e.2 at hmem
      rcases hmem with rfl | rfl
      · rw [v₀] at h₀'
        simpa [a, dist_eq_norm] using h₀'
      · rw [v₁, dist_comm, dist_sub_eq_dist_add_left, add_comm _ (a e), dist_comm] at h₁'
        exact h₁'
    · obtain ⟨i, hi, ho'⟩ := endpt ho
      refine Or.inr ⟨i, hi, a e + w, shift hw, by rw [← ho', dist_add_left, hd], ?_⟩
      rw [← ho', segment_eq_image]
      rw [segment_eq_image] at hseg
      obtain ⟨u, hu, heq⟩ := hseg
      refine ⟨u, hu, ?_⟩
      unfold P
      rw [← heq]
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  · intro e
    obtain ⟨w, hw, heq⟩ := hpl (r e)
    let u (p : ℂ × ℂ) := (p.1, a e + p.2)
    refine ⟨u '' w, hw.image _, fun t ht ↦ ?_⟩
    obtain ⟨p, hp, eq⟩ := heq t ht
    refine ⟨u p, mem_image_of_mem _ hp, ?_⟩
    unfold P; rw [eq]; simp only [u]; ring
  · refine (finite_range f).subset ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨r e, by funext t; simp only [start]; simp [P]⟩

private theorem Arcs.map {z : ℤ × ℤ → ℂ} {n : ℕ} {A B L R : ℝ} {P : Edge → ℝ → ℂ}
    (h : Net z n A B L R) (p : Arcs z n L R P) :
    ∃ H : ℂ → ℂ, (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, H (point 1 e t) = P e t) ∧
      (∀ i, H (grid i) = z (n • i)) ∧
      ∀ e f, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        P e t = P f u → point 1 e t = point 1 f u := by
  have endpoint (e) (t : ℝ) (ht : t ∈ Icc 0 1) (he : min t (1 - t) ≤ 0) :
      ∃ i, point 1 e t = grid i ∧ P e t = z (n • i) := by
    rcases min_le_iff.mp he with h₀ | h₁
    · rw [le_antisymm h₀ ht.1]
      exact ⟨e.1, by simp [point_zero], p.start _⟩
    · have : t = 1 := by linarith [ht.2]
      rw [this]
      exact ⟨_, by rw [point_last, Complex.ofReal_one, one_mul], p.finish _⟩
  have hdef (e f) (t u) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
      (he : point 1 e t = point 1 f u) : P e t = P f u := by
    by_cases hef : e = f
    · subst f
      have ht' := point_dist 1 e t u
      rw [he, dist_self] at ht'
      exact congrArg (P e) (sub_eq_zero.mp (abs_eq_zero.mp ht'.symm))
    have h₁ := point_gap zero_lt_one hef ht hu
    have h₂ := point_gap zero_lt_one (Ne.symm hef) hu ht
    rw [he, dist_self] at h₁ h₂
    obtain ⟨i, hi, hpi⟩ := endpoint _ _ ht h₁
    obtain ⟨j, hj, hpj⟩ := endpoint _ _ hu h₂
    have hij := grid_inj (hi.symm.trans (he.trans hj))
    rw [hpi, hpj, hij]
  classical
  let H (x : ℂ) := if h : ∃ k : Edge × ℝ, k.2 ∈ Icc (0 : ℝ) 1 ∧ point 1 k.1 k.2 = x then
      P h.choose.1 h.choose.2 else 0
  have hem (e) (t) (ht : t ∈ Icc (0 : ℝ) 1) : H (point 1 e t) = P e t := by
    unfold H
    split
    next h => exact hdef _ _ _ _ h.choose_spec.1 ht h.choose_spec.2
    next h => exact (h ⟨(e, t), ht, rfl⟩).elim
  refine ⟨H, hem, fun i ↦ ?_, ?_⟩
  · simpa [point_zero, p.start] using hem (i, false) 0 (left_mem_Icc.mpr zero_le_one)
  have back {e : Edge} {t : ℝ} (ht : t ∈ Icc 0 1) {i} (hi : i ∈ ends e)
      (he : P e t = z (n • i)) : point 1 e t = grid i := by
    change i = e.1 ∨ i = e.1 + unitStep e.2 at hi
    rcases hi with rfl | rfl
    · rw [p.inj _ ht (left_mem_Icc.mpr zero_le_one) (he.trans (p.start e).symm)]
      simp [point_zero]
    · rw [p.inj _ ht (right_mem_Icc.mpr zero_le_one) (he.trans (p.finish e).symm)]
      simp [point_last]
  intro e f t ht u hu he
  by_cases hef : e = f
  · subst f; rw [p.inj _ ht hu he]
  obtain ⟨i, hi, hj, hie⟩ := h.hit hef (p.mem e ht) (he.symm ▸ p.mem f hu)
  exact (back ht hi hie).trans (back hu hj (he.symm.trans hie)).symm

private abbrev Side := Bool × Bool

private def offset (s : Side) := if s.1 then unitStep (!s.2) else 0

private def edgeAt (i : ℤ × ℤ) (s : Side) : Edge := (i + offset s, s.2)

private noncomputable def side (s : Side) (t : ℝ) := point 1 (offset s, s.2) t

private theorem side_shift (i) (s) (t) : grid i + side s t = point 1 (edgeAt i s) t := by
  simp [point, edgeAt, grid_add, side, add_assoc]

private theorem side_coords (s : Side) (t : ℝ) :
    (side s t).re = (if s.2 then (if s.1 then 1 else 0) else t) ∧
    (side s t).im = (if s.2 then t else (if s.1 then 1 else 0)) := by
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [side, point, grid, offset, unitStep]

private theorem sides : frontier square = ⋃ s, side s '' Icc (0 : ℝ) 1 := by
  rw [show square = Complex.reProdIm (Icc 0 1) (Icc 0 1) from rfl,
    Complex.frontier_reProdIm, isClosed_Icc.closure_eq, frontier_Icc zero_le_one]
  ext x
  rw [mem_union, Complex.mem_reProdIm, Complex.mem_reProdIm, mem_iUnion]
  constructor
  · rintro (⟨h, he⟩ | ⟨he, h⟩)
    · change x.im = 0 ∨ x.im = 1 at he
      rcases he with he | he
      · exact ⟨(false, false), _, h, Complex.ext (by rw [(side_coords ..).1]; rfl)
          (by rw [(side_coords ..).2, he]; rfl)⟩
      · exact ⟨(true, false), _, h, Complex.ext (by rw [(side_coords ..).1]; rfl)
          (by rw [(side_coords ..).2, he]; rfl)⟩
    · change x.re = 0 ∨ x.re = 1 at he
      rcases he with he | he
      · exact ⟨(false, true), _, h, Complex.ext (by rw [(side_coords ..).1, he]; rfl)
          (by rw [(side_coords ..).2]; rfl)⟩
      · exact ⟨(true, true), _, h, Complex.ext (by rw [(side_coords ..).1, he]; rfl)
          (by rw [(side_coords ..).2]; rfl)⟩
  · rintro ⟨s, t, ht, rfl⟩
    rw [(side_coords ..).1, (side_coords ..).2]
    rcases s with ⟨_ | _, _ | _⟩ <;> simp [ht]

private theorem side_cont (s : Side) : Continuous (side s) := by
  unfold side point
  exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem Arcs.drawing {z : ℤ × ℤ → ℂ} {n : ℕ} {A B L R : ℝ} {P : Edge → ℝ → ℂ}
    (h : Net z n A B L R) (p : Arcs z n L R P) (g : ℤ × ℤ → ℂ)
    (hz : ∀ i, dist (z i) (g i) ≤ 2) : ∃ H, Drawing g H n := by
  obtain ⟨H, he, hv, hinj⟩ := p.map h
  have rep {x : ℂ} (hx : x ∈ wire) : ∃ e, ∃ t ∈ Icc (0 : ℝ) 1, x = point 1 e t := by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    rw [sides] at hy
    obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.mp hy
    exact ⟨_, t, ht, side_shift i s t⟩
  have hw : InjOn H wire := by
    intro x hx y hy hxy
    obtain ⟨e, t, ht, rfl⟩ := rep hx
    obtain ⟨f, u, hu, rfl⟩ := rep hy
    rw [he _ _ ht, he _ _ hu] at hxy
    exact hinj e f t ht u hu hxy
  have move (i s t) (ht : t ∈ Icc (0 : ℝ) 1) :
      traceAt H i (side s t) = P (edgeAt i s) t - H (grid i) := by
    rw [traceAt, side_shift, he _ _ ht]
  refine ⟨H, h.hn, hw, fun i ↦ ⟨?_, ?_, ?_⟩, ?_, 2, fun i ↦ by rw [hv]; exact hz _⟩
  · rw [sides]
    apply (locallyFinite_of_finite _).continuousOn_iUnion
      (fun s ↦ (isCompact_Icc.image (side_cont s)).isClosed)
    intro s
    let coord := if s.2 then Complex.im else Complex.re
    have hc : Continuous coord := by
      unfold coord; split <;> first | exact Complex.continuous_re | exact Complex.continuous_im
    have hc' (t) : coord (side s t) = t := by
      unfold coord
      split
      next h => simp [(side_coords s t).2, h]
      next h => simp [(side_coords s t).1, h]
    have hm : MapsTo coord (side s '' Icc 0 1) (Icc 0 1) := by
      rintro _ ⟨t, ht, rfl⟩; rwa [hc']
    have sub := ((p.cont (edgeAt i s)).comp hc.continuousOn hm).sub
      (continuousOn_const (c := H (grid i)))
    refine sub.congr ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Pi.sub_apply, Function.comp_apply, hc', move _ _ _ ht]
  · intro x hx y hy hxy
    have hxw : grid i + x ∈ wire := mem_iUnion.mpr ⟨i, x, hx, rfl⟩
    have hyw : grid i + y ∈ wire := mem_iUnion.mpr ⟨i, y, hy, rfl⟩
    exact add_left_cancel (hw hxw hyw (sub_left_inj.mp hxy))
  · choose w hw hh using p.pieces
    let T (s : Side) (q : ℂ × ℂ) :=
      (q.1 / grid (unitStep s.2), q.2 - H (grid i) - q.1 / grid (unitStep s.2) * grid (offset s))
    refine ⟨⋃ s, T s '' w (edgeAt i s), finite_iUnion (fun s ↦ (hw _).image _), ?_⟩
    intro x hx
    rw [sides] at hx
    obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨q, hq, eq⟩ := hh (edgeAt i s) t ht
    refine ⟨T s q, mem_iUnion.mpr ⟨s, mem_image_of_mem _ hq⟩, ?_⟩
    rw [move _ _ _ ht, eq]
    have hu : grid (unitStep s.2) ≠ 0 := by cases s.2 <;> simp [grid, unitStep]
    simp only [T, side, point, Complex.ofReal_one, one_mul]
    field_simp; ring
  · let r (e : Edge) (t : ℝ) := P e t - P e 0
    let k (i : ℤ × ℤ) (s : Side) := (r (edgeAt i s), r (i, !s.2))
    have fk : (range k).Finite := by
      refine (Set.Finite.pi' (fun _ : Side ↦ p.finite.prod p.finite)).subset ?_
      rintro _ ⟨i, rfl⟩ s
      exact ⟨mem_range_self _, mem_range_self _⟩
    have form (i s t) (ht : t ∈ Icc (0 : ℝ) 1) : traceAt H i (side s t) =
        (k i s).1 t + (if s.1 then (k i s).2 1 else 0) := by
      rw [move _ _ _ ht, hv]
      simp only [k, r, p.start, p.finish, edgeAt, offset]
      split <;> simp
    refine finite_factor fk (fun i j hij ↦ ?_)
    apply domRestrict_eq_domRestrict_iff.mpr
    intro x hx
    rw [sides] at hx
    obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.mp hx
    rw [form i s t ht, form j s t ht, hij]

private theorem draw (g : ℤ × ℤ → ℂ) {A B : ℝ≥0}
    (ha : ∀ i j, dist (grid i) (grid j) ≤ A * dist (g i) (g j))
    (hl : ∀ i j, dist (g i) (g j) ≤ B * dist (grid i) (grid j)) :
    ∃ (H : ℂ → ℂ) (n : ℕ), Drawing g H n := by
  let z (i : ℤ × ℤ) := grid (⌊(g i).re⌋, ⌊(g i).im⌋)
  have hz (i : ℤ × ℤ) : dist (z i) (g i) ≤ 2 := by
    rw [dist_comm, dist_eq_norm]
    have h (t : ℝ) : |t - ⌊t⌋| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
      linarith [Int.lt_floor_add_one t]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simpa [z, grid, one_add_one_eq_two] using add_le_add (h (g i).re) (h (g i).im)
  let L : ℝ := B + 4
  let R : ℝ := B * (A * (L + L + 4)) + 4 + L + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (A * (R + R + L + 4))
  have hpos : 0 < n := Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_le_of_lt (by unfold R L; positivity) hn)
  have h : Net z n A B L R := by
    refine ⟨hpos, A.coe_nonneg, B.coe_nonneg, rfl, rfl, hn, ?_, ?_, fun i ↦ ⟨_, rfl⟩⟩
    · intro i j
      refine (ha i j).trans (mul_le_mul_of_nonneg_left ?_ A.coe_nonneg)
      linarith [dist_triangle4_right (g i) (g j) (z i) (z j), hz i, hz j,
        dist_comm (g i) (z i), dist_comm (g j) (z j)]
    · intro i j
      linarith [hl i j, dist_triangle4_right (z i) (z j) (g i) (g j), hz i, hz j]
  obtain ⟨P, p⟩ := h.arcs
  obtain ⟨H, hd⟩ := p.drawing h g hz
  exact ⟨H, n, hd⟩

open Metric Filter Topology PlanarFilling
open scoped _root_.Manifold

private theorem square_body : Body square := by
  refine ⟨isCompact_Icc.reProdIm isCompact_Icc, ?_, ?_⟩
  · exact ((convex_Icc _ _).linear_preimage Complex.reLm).inter
      ((convex_Icc _ _).linear_preimage Complex.imLm)
  · change (interior (Complex.reProdIm (Icc 0 1) (Icc 0 1))).Nonempty
    rw [Complex.interior_reProdIm, interior_Icc]
    exact ⟨(1 + Complex.I) / 2, by norm_num [Complex.mem_reProdIm]⟩

private theorem cell_fill {f : ℂ → ℂ} (hf : Polygonal f) :
    ∃ F, Chart square F ∧ EqOn F f (frontier square) := by
  obtain ⟨hc, hi, S, hS, h⟩ := hf
  let w (s : Side) := (grid (offset s), grid (unitStep s.2))
  refine PlanarFilling.fill square_body hc hi hS h (finite_range w) ?_
  intro x hx
  rw [sides] at hx
  obtain ⟨s, t, ht, rfl⟩ := mem_iUnion.mp hx
  exact ⟨_, mem_range_self s, t, by simp [side, point, w, Complex.real_smul]⟩

private def Control (A B : ℝ≥0) (F : ℂ → ℂ) : Prop :=
  ∀ x ∈ square, ∀ᶠ y in 𝓝[square] x,
    dist (F x) (F y) ≤ A * dist x y ∧ dist x y ≤ B * dist (F x) (F y)

private theorem uniform_fill {g : ℤ × ℤ → ℂ} {H : ℂ → ℂ} {n : ℕ} (d : Drawing g H n) :
    ∃ (F : ℤ × ℤ → ℂ → ℂ) (A B : ℝ≥0), ∀ i, Chart square (F i) ∧ Control A B (F i) ∧
      EqOn (F i) (traceAt H i) (frontier square) := by
  let s := range (fun i ↦ (frontier square).domRestrict (traceAt H i))
  have : Finite s := d.finite.to_subtype
  have hs (p : s) : ∃ (F : ℂ → ℂ) (A : ℝ≥0), Chart square F ∧ Control A A F ∧
      (frontier square).domRestrict F = p.val := by
    obtain ⟨i, hi⟩ := p.property
    obtain ⟨F, hf, he⟩ := cell_fill (d.shape i)
    obtain ⟨K, hK, hk⟩ := hf.distortion
    exact ⟨F, ⟨K, hK⟩, hf, hk, (domRestrict_eq_domRestrict_iff.mpr he).trans hi⟩
  choose F A hf ha he using hs
  obtain ⟨M, hM⟩ := Finite.exists_le A
  let p (i : ℤ × ℤ) : s := ⟨_, mem_range_self i⟩
  refine ⟨fun i ↦ F (p i), M, M, fun i ↦ ⟨hf _, ?_, domRestrict_eq_domRestrict_iff.mp (he (p i))⟩⟩
  intro x hx
  filter_upwards [ha (p i) x hx] with y hy
  have hle : (A (p i) : ℝ) ≤ M := hM _
  exact ⟨hy.1.trans (mul_le_mul_of_nonneg_right hle dist_nonneg),
    hy.2.trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

private noncomputable def tile (i : ℤ × ℤ) : Set ℂ := (grid i + ·) '' square

private theorem tile_compact (i : ℤ × ℤ) : IsCompact (tile i) :=
  (isCompact_Icc.reProdIm isCompact_Icc).image (continuous_const.add continuous_id)

private theorem tile_frontier (i : ℤ × ℤ) :
    frontier (tile i) = (grid i + ·) '' frontier square :=
  ((Homeomorph.addLeft (grid i)).image_frontier square).symm

private theorem tile_inside (i : ℤ × ℤ) : interior (tile i) =
    (grid i + ·) '' Complex.reProdIm (Ioo 0 1) (Ioo 0 1) := by
  have h : interior (tile i) = (grid i + ·) '' interior square :=
    ((Homeomorph.addLeft (grid i)).image_interior square).symm
  rw [h, show square = Complex.reProdIm (Icc 0 1) (Icc 0 1) from rfl,
    Complex.interior_reProdIm, interior_Icc]

private theorem tile_regular (i : ℤ × ℤ) : closure (interior (tile i)) = tile i := by
  rw [tile_inside]
  change closure ((Homeomorph.addLeft (grid i)) '' _) = _
  rw [← Homeomorph.image_closure, Complex.closure_reProdIm, closure_Ioo zero_ne_one]
  rfl

private theorem tile_conn (i : ℤ × ℤ) : IsPreconnected (interior (tile i)) := by
  rw [tile_inside]
  apply IsPreconnected.image _ _ (continuous_const.add continuous_id).continuousOn
  have eq : Complex.reProdIm (Ioo 0 1) (Ioo 0 1) =
      Complex.equivRealProdCLM.symm '' (Ioo 0 1 ×ˢ Ioo 0 1) := by
    ext x
    rw [ContinuousLinearEquiv.image_eq_preimage_symm]
    rfl
  rw [eq]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    Complex.equivRealProdCLM.symm.continuous.continuousOn

private theorem tile_mem {i : ℤ × ℤ} {x : ℂ} : x ∈ tile i ↔
    x.re - i.1 ∈ Icc (0 : ℝ) 1 ∧ x.im - i.2 ∈ Icc (0 : ℝ) 1 := by
  have h : x ∈ tile i ↔ x - grid i ∈ square := by
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa
    · exact fun hx ↦ ⟨_, hx, by ring⟩
  simp [h, square, grid]

private theorem tile_int_mem {i : ℤ × ℤ} {x : ℂ} : x ∈ interior (tile i) ↔
    x.re - i.1 ∈ Ioo (0 : ℝ) 1 ∧ x.im - i.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [tile_inside]
  have h : x ∈ (grid i + ·) '' Complex.reProdIm (Ioo 0 1) (Ioo 0 1) ↔
      x - grid i ∈ Complex.reProdIm (Ioo 0 1) (Ioo 0 1) := by
    constructor
    · rintro ⟨p, hp, rfl⟩; simpa
    · exact fun hx ↦ ⟨_, hx, by ring⟩
  rw [h, Complex.mem_reProdIm]
  simp [grid]

private theorem tile_cover (x : ℂ) : ∃ i, x ∈ tile i := by
  refine ⟨(⌊x.re⌋, ⌊x.im⌋), tile_mem.mpr ⟨?_, ?_⟩⟩
  · exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
  · exact ⟨sub_nonneg.mpr (Int.floor_le _), (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

private theorem tile_unique {i j : ℤ × ℤ} {x : ℂ} (hi : x ∈ interior (tile i))
    (hj : x ∈ tile j) : i = j := by
  have coord {a b : ℤ} {t : ℝ} (ha : t - a ∈ Ioo (0 : ℝ) 1)
      (hb : t - b ∈ Icc (0 : ℝ) 1) : a = b := by
    have h : (a : ℝ) < b + 1 := by linarith [ha.1, hb.2]
    have h' : (b : ℝ) < a + 1 := by linarith [ha.2, hb.1]
    have h₁ : a < b + 1 := by exact_mod_cast h
    have h₂ : b < a + 1 := by exact_mod_cast h'
    omega
  exact Prod.ext (coord (tile_int_mem.mp hi).1 (tile_mem.mp hj).1)
    (coord (tile_int_mem.mp hi).2 (tile_mem.mp hj).2)

private theorem wire_iff {x : ℂ} : x ∈ wire ↔ (∃ a : ℤ, x.re = a) ∨ (∃ b : ℤ, x.im = b) := by
  have h (i : ℤ × ℤ) : x ∈ frontier (tile i) ↔ x ∈ tile i ∧ x ∉ interior (tile i) := by
    rw [(tile_compact i).isClosed.frontier_eq]; rfl
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [← tile_frontier, h, tile_mem, tile_int_mem] at hi
    by_contra hn
    push Not at hn
    have aux {t : ℝ} {a : ℤ} (hn : ∀ b : ℤ, t ≠ b) (ht : t - a ∈ Icc (0 : ℝ) 1) :
        t - a ∈ Ioo (0 : ℝ) 1 := by
      have h₀ := hn a
      have h₁ := hn (a + 1)
      push_cast at h₁
      grind
    exact hi.2 ⟨aux hn.1 hi.1.1, aux hn.2 hi.1.2⟩
  · intro hx
    obtain ⟨i, hi⟩ := tile_cover x
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← tile_frontier, h]
    refine ⟨hi, fun he ↦ ?_⟩
    have hne {a b : ℤ} {t : ℝ} (ht : t - b ∈ Ioo (0 : ℝ) 1) (ha : t = a) : False := by
      subst t
      have h₁ : 0 < a - b := by exact_mod_cast ht.1
      have h₂ : a - b < 1 := by exact_mod_cast ht.2
      omega
    rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact hne (tile_int_mem.mp he).1 ha
    · exact hne (tile_int_mem.mp he).2 hb

private theorem tile_lf : LocallyFinite tile := by
  have hc : IsClosedEmbedding grid :=
    isClosedEmbedding_of_pairwise_le_dist zero_lt_one (fun _ _ h ↦ grid_sep h)
  obtain ⟨R, hR⟩ := (show IsCompact square from
    isCompact_Icc.reProdIm isCompact_Icc).isBounded.exists_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds _ zero_lt_one,
    (hc.isCompact_preimage (isCompact_closedBall x (R + 1))).finite_of_discrete.subset ?_⟩
  rintro i ⟨y, ⟨p, hp, rfl⟩, hy⟩
  refine (dist_triangle (grid i) (grid i + p) x).trans (add_le_add ?_ (mem_ball.mp hy).le)
  simpa using hR p hp

private theorem global_bound {K : ℝ≥0} {f : ℂ → ℂ} (hc : Continuous f)
    (hl : ∀ x, ∀ᶠ y in 𝓝 x, dist (f x) (f y) ≤ K * dist x y) : LipschitzWith K f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let p := (AffineMap.lineMap x y : ℝ → ℂ)
  have hp : Continuous p := (lipschitzWith_lineMap x y).continuous
  let s := {t : ℝ | dist (f x) (f (p t)) ≤ K * (t * dist x y)}
  have hs : IsClosed s := isClosed_le (continuous_const.dist (hc.comp hp))
    (continuous_const.mul (continuous_id.mul continuous_const))
  have h : Icc (0 : ℝ) 1 ⊆ s := by
    apply (hs.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (by simp [s, p])
    rintro t ⟨ht, _⟩
    filter_upwards [self_mem_nhdsWithin, (hp.continuousWithinAt.eventually (hl (p t)))]
      with u hu htu
    have he : dist (p t) (p u) = (u - t) * dist x y := by
      unfold p
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu))]
    refine (dist_triangle _ (f (p t)) _).trans ((add_le_add ht htu).trans ?_)
    rw [he]; exact le_of_eq (by ring)
  simpa [s, p] using h (right_mem_Icc.mpr zero_le_one)

private theorem wire_ray {x : ℂ} {i : ℤ × ℤ} (hx : x ∈ wire) (hi : x ∉ tile i) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → x + t • v ∈ wire ∧ x + t • v ∉ tile i := by
  rw [tile_mem] at hi
  rcases wire_iff.mp hx with ⟨a, ha⟩ | ⟨b, hb⟩
  · by_cases h : x.im < i.2
    · refine ⟨-Complex.I, by simp, fun t ht ↦ ⟨wire_iff.mpr (.inl ⟨a, by simp [ha]⟩), ?_⟩⟩
      rw [tile_mem]; simp; grind
    · refine ⟨Complex.I, by simp, fun t ht ↦ ⟨wire_iff.mpr (.inl ⟨a, by simp [ha]⟩), ?_⟩⟩
      rw [tile_mem]; simp; grind
  · by_cases h : x.re < i.1
    · refine ⟨-1, by simp, fun t ht ↦ ⟨wire_iff.mpr (.inr ⟨b, by simp [hb]⟩), ?_⟩⟩
      rw [tile_mem]; simp; grind
    · refine ⟨1, norm_one, fun t ht ↦ ⟨wire_iff.mpr (.inr ⟨b, by simp [hb]⟩), ?_⟩⟩
      rw [tile_mem]; simp; grind

private theorem outside {G : ℂ → ℂ} (hp : IsProperMap G) (hinj : InjOn G wire)
    {i : ℤ × ℤ} (hrim : frontier (G '' tile i) = G '' frontier (tile i))
    {x : ℂ} (hx : x ∈ wire) (hi : x ∉ tile i) : G x ∉ G '' tile i := by
  obtain ⟨v, hv, hray⟩ := wire_ray hx hi
  let p (t : ℝ) := x + t • v
  have hpc : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  let T := G '' tile i
  have hc : IsCompact T := (tile_compact i).image hp.continuous
  have havoid (t : ℝ) (ht : 0 ≤ t) : G (p t) ∉ frontier T := by
    rw [show frontier T = _ from hrim]
    rintro ⟨y, hy, he⟩
    have hyw : y ∈ wire := mem_iUnion.mpr ⟨i, (tile_frontier i) ▸ hy⟩
    have he' : y = p t := hinj hyw (hray t ht).1 he
    exact (hray t ht).2 (show p t ∈ tile i by rw [← he']; exact
      (tile_compact i).isClosed.frontier_subset hy)
  have inside (t : ℝ) (ht : 0 ≤ t) (hm : G (p t) ∈ T) : G (p t) ∈ interior T := by
    by_contra hn
    exact havoid t ht (by rw [hc.isClosed.frontier_eq]; exact ⟨hm, hn⟩)
  intro h
  have sub : (G ∘ p) '' Ici 0 ⊆ interior T := by
    have hc' := (isPreconnected_Ici (a := (0 : ℝ))).image _ (hp.continuous.comp hpc).continuousOn
    refine hc'.subset_of_closure_inter_subset
      isOpen_interior ⟨_, ⟨0, le_rfl, rfl⟩, inside 0 le_rfl (by simpa [p])⟩ ?_
    rintro _ ⟨hm, t, ht, rfl⟩
    exact inside t ht (closure_minimal interior_subset hc.isClosed hm)
  obtain ⟨R, hR⟩ := (hp.isCompact_preimage hc).isBounded.subset_closedBall x
  obtain ⟨t, ht, hgt⟩ : ∃ t : ℝ, 0 ≤ t ∧ R < t :=
    ⟨max 0 (R + 1), le_max_left _ _, lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
  have hle : dist (p t) x ≤ R := hR (show G (p t) ∈ T from
    interior_subset (sub ⟨t, ht, rfl⟩))
  exact hgt.not_ge (by simpa [p, dist_eq_norm, hv, abs_of_nonneg ht] using hle)

private theorem rim_wire {i : ℤ × ℤ} {x : ℂ} (h : x ∈ frontier (tile i)) : x ∈ wire :=
  mem_iUnion.mpr ⟨i, (tile_frontier i) ▸ h⟩

private theorem tile_inj {G : ℂ → ℂ} (hp : IsProperMap G) (hinj : InjOn G wire)
    (hlocal : ∀ i, InjOn G (tile i))
    (hrim : ∀ i, frontier (G '' tile i) = G '' frontier (tile i)) : Injective G := by
  have hwire {x : ℂ} {i : ℤ × ℤ} (hx : x ∈ wire) (hx' : G x ∈ G '' tile i) : x ∈ tile i :=
    Classical.byContradiction fun h ↦ outside hp hinj (hrim i) hx h hx'
  intro x y he
  obtain ⟨i, hi⟩ := tile_cover x
  obtain ⟨j, hj⟩ := tile_cover y
  by_cases hx : x ∈ wire
  · exact hlocal j (hwire hx ⟨y, hj, he.symm⟩) hj he
  by_cases hy : y ∈ wire
  · exact hlocal i hi (hwire hy ⟨x, hi, he⟩) he
  have hxi : x ∈ interior (tile i) := by
    by_contra hn
    exact hx (rim_wire (i := i) (by rw [(tile_compact i).isClosed.frontier_eq]; exact ⟨hi, hn⟩))
  have hdisj {z : ℂ} (hz : z ∈ interior (tile i)) : G z ∉ frontier (G '' tile j) := by
    rw [hrim]
    rintro ⟨u, hu, heu⟩
    have hui := hwire (rim_wire hu) ⟨z, interior_subset hz, heu.symm⟩
    have huz := hlocal i hui (interior_subset hz) heu
    subst u
    have hij := tile_unique hz ((tile_compact j).isClosed.frontier_subset hu)
    subst j
    exact hu.2 hz
  have hc := ((tile_compact j).image hp.continuous).isClosed
  have hinside {z : ℂ} (hz : z ∈ interior (tile i)) (hz' : G z ∈ G '' tile j) :
      G z ∈ interior (G '' tile j) := by
    by_contra hn
    exact hdisj hz (by rw [hc.frontier_eq]; exact ⟨hz', hn⟩)
  have hsub : G '' interior (tile i) ⊆ interior (G '' tile j) := by
    refine ((tile_conn i).image _ hp.continuous.continuousOn).subset_of_closure_inter_subset
      isOpen_interior ⟨_, ⟨x, hxi, rfl⟩, hinside hxi ⟨y, hj, he.symm⟩⟩ ?_
    rintro _ ⟨hm, z, hz, rfl⟩
    exact hinside hz (closure_minimal interior_subset hc hm)
  have hcontain : G '' tile i ⊆ G '' tile j := by
    rw [← tile_regular i]
    exact (image_closure_subset_closure_image hp.continuous).trans
      (closure_minimal (hsub.trans interior_subset) hc)
  have keep {u : ℂ} (hw : u ∈ wire) (hu : u ∈ tile i) : u ∈ tile j :=
    hwire hw (hcontain (mem_image_of_mem _ hu))
  have h₁ := keep (u := grid i) (wire_iff.mpr (.inl ⟨i.1, by simp [grid]⟩))
    (tile_mem.mpr (by simp [grid]))
  have h₂ := keep (u := grid i + (1 + Complex.I)) (wire_iff.mpr (.inl ⟨i.1 + 1, by simp [grid]⟩))
    (tile_mem.mpr (by simp [grid]))
  rw [tile_mem] at h₁ h₂
  have hij : i = j := by
    have h₃ : j.1 ≤ i.1 ∧ j.2 ≤ i.2 := by
      simpa [grid] using And.intro h₁.1.1 h₁.2.1
    have h₄ : (i.1 : ℝ) + 1 ≤ 1 + j.1 ∧ (i.2 : ℝ) + 1 ≤ 1 + j.2 := by
      simpa [grid] using And.intro h₂.1.2 h₂.2.2
    apply Prod.ext
    · exact le_antisymm (Int.cast_le (R := ℝ) |>.mp (by linarith only [h₄.1])) h₃.1
    · exact le_antisymm (Int.cast_le (R := ℝ) |>.mp (by linarith only [h₄.2])) h₃.2
  subst j
  exact hlocal i hi hj he

private theorem assemble {H : ℂ → ℂ} {A B : ℝ≥0} (hH : InjOn H wire)
    (F : ℤ × ℤ → ℂ → ℂ) (hF : ∀ i, Chart square (F i) ∧ Control A B (F i) ∧
      EqOn (F i) (traceAt H i) (frontier square)) :
    ∃ G : ℂ → ℂ, EqOn G H wire ∧ InjOn G wire ∧ LipschitzWith A G ∧
      (∀ i, InjOn G (tile i)) ∧ (∀ i, frontier (G '' tile i) = G '' frontier (tile i)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, dist x y ≤ B * dist (G x) (G y) := by
  let P (i : ℤ × ℤ) (x : ℂ) := H (grid i) + F i (-grid i + x)
  have shift (i) : MapsTo (fun x ↦ -grid i + x) (tile i) square := by
    rintro _ ⟨p, hp, rfl⟩
    simpa
  have tr (s : Set ℂ) (c : ℂ) : Chart s (fun x ↦ c + x) := by
    refine ⟨(continuous_const.add continuous_id).continuousOn,
      fun _ _ _ _ h ↦ add_left_cancel h, 1, zero_le_one, fun x _ ↦ ?_⟩
    exact Eventually.of_forall (by simp)
  have hP (i) : Chart (tile i) (P i) := (tr univ _).comp
    ((hF i).1.comp (tr _ _) (shift i)) (fun _ _ ↦ mem_univ _)
  have val (i : ℤ × ℤ) (x : ℂ) : P i x = H (grid i) + F i (-grid i + x) := rfl
  have pfr (i) : EqOn (P i) H (frontier (tile i)) := by
    rw [tile_frontier]
    rintro _ ⟨p, hp, rfl⟩
    change P i (grid i + p) = H (grid i + p)
    rw [val, neg_add_cancel_left, (hF i).2.2 hp]
    unfold traceAt
    ring
  choose idx hidx using tile_cover
  let G (x : ℂ) := P (idx x) x
  have he (i) : EqOn G (P i) (tile i) := by
    intro x hx
    by_cases h : idx x = i
    · simp [G, h]
    have rim {j k} (hj : x ∈ tile j) (hk : x ∈ tile k) (hne : j ≠ k) : x ∈ frontier (tile j) := by
      rw [(tile_compact j).isClosed.frontier_eq]
      exact ⟨hj, fun hn ↦ hne (tile_unique hn hk)⟩
    exact (pfr _ (rim (hidx x) hx h)).trans (pfr _ (rim hx (hidx x) (Ne.symm h))).symm
  have eh : EqOn G H wire := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [← tile_frontier] at hi
    exact (he _ ((tile_compact i).isClosed.frontier_subset hi)).trans (pfr i hi)
  have local_chart (i) : Chart (tile i) G := (hP i).congr (he i).symm
  have cover : ⋃ i, tile i = univ := iUnion_eq_univ_iff.mpr tile_cover
  have cont : Continuous G := tile_lf.continuous cover (fun i ↦ (tile_compact i).isClosed)
    (fun i ↦ (local_chart i).cont)
  have both (x : ℂ) : ∀ᶠ y in 𝓝 x, dist (G x) (G y) ≤ A * dist x y ∧
      dist x y ≤ B * dist (G x) (G y) := by
    rw [← nhdsWithin_univ, ← cover, tile_lf.nhdsWithin_iUnion, eventually_iSup]
    intro i
    by_cases hx : x ∈ tile i
    · have hc : Continuous (fun y ↦ -grid i + y) := continuous_const.add continuous_id
      have ht := hc.continuousWithinAt.tendsto_nhdsWithin (shift i) (x := x)
      filter_upwards [self_mem_nhdsWithin, ht.eventually ((hF i).2.1 _ (shift i hx))] with y hy hd
      rw [he i hx, he i hy, val, val, dist_add_left]
      simpa only [dist_add_left] using hd
    · rw [show 𝓝[tile i] x = ⊥ from notMem_closure_iff_nhdsWithin_eq_bot.mp
        (by rwa [(tile_compact i).isClosed.closure_eq])]; simp
  exact ⟨G, eh, fun x hx y hy h ↦ hH hx hy ((eh hx).symm.trans (h.trans (eh hy))),
    global_bound cont (fun x ↦ (both x).mono fun _ h ↦ h.1), fun i ↦ (local_chart i).inj,
    fun i ↦ ((local_chart i).image_frontier (tile_compact i)).symm,
    fun x ↦ (both x).mono fun _ h ↦ h.2⟩

private theorem glue {g : ℤ × ℤ → ℂ} {H : ℂ → ℂ} {n : ℕ} (d : Drawing g H n)
    {A B C : ℝ≥0} (ha : ∀ i j, dist (grid i) (grid j) ≤ C * dist (g i) (g j))
    (F : ℤ × ℤ → ℂ → ℂ) (hF : ∀ i, Chart square (F i) ∧ Control A B (F i) ∧
      EqOn (F i) (traceAt H i) (frontier square)) :
    ∃ G : ℂ ≃ ℂ, LipschitzWith A G ∧ LipschitzWith B G.symm ∧ EqOn G H wire := by
  obtain ⟨G, e, hG, hL, hi, hfr, hback⟩ := assemble d.inj F hF
  have hproper : IsProperMap G := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨hL.continuous, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := (show IsCompact square from
      isCompact_Icc.reProdIm isCompact_Icc).isBounded.exists_norm_le
    obtain ⟨M, hM⟩ := d.near
    obtain ⟨S, hS⟩ := hK.isBounded.subset_closedBall (g 0)
    refine (isCompact_closedBall (0 : ℂ) (C * (M + A * R + S) + R)).of_isClosed_subset
      (hK.isClosed.preimage hL.continuous) ?_
    intro x hx
    obtain ⟨i, p, hp, rfl⟩ := tile_cover x
    have hwi : grid i ∈ wire := wire_iff.mpr (.inl ⟨i.1, by simp [grid]⟩)
    have hgi : dist (g (n • i)) (g 0) ≤ M + A * R + S := by
      refine (dist_triangle4 _ (G (grid i)) (G (grid i + p)) _).trans
        (add_le_add (add_le_add ?_ ?_) (hS hx))
      · rw [e hwi, dist_comm]; exact hM i
      · refine (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ A.coe_nonneg)
        simpa using hR p hp
    have hnorm : ‖grid i‖ ≤ C * (M + A * R + S) := by
      have h₀ : grid 0 = 0 := by simp [grid]
      have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast d.pos
      have h₂ := (ha (n • i) 0).trans (mul_le_mul_of_nonneg_left hgi C.coe_nonneg)
      rw [h₀, dist_zero_right, grid_smul, norm_mul, Complex.norm_natCast] at h₂
      exact (le_mul_of_one_le_left (norm_nonneg _) h₁).trans h₂
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add hnorm (hR p hp))
  have hg := tile_inj hproper hG hi hfr
  have ho : IsOpenMap G :=
    Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace
      𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) rfl rfl G hL.continuous hg
  have hcl : IsClopen (range G) := ⟨hproper.isClosed_range, ho.isOpen_range⟩
  have hs : Surjective G := range_eq_univ.mp (hcl.eq_univ (range_nonempty _))
  let E := Equiv.ofBijective G ⟨hg, hs⟩
  have he : Continuous E.symm := E.continuous_symm_iff.mpr ho
  refine ⟨E, hL, global_bound he ?_, e⟩
  intro x
  filter_upwards [(he.tendsto x).eventually (hback (E.symm x))] with y hy
  have h : dist (E.symm x) (E.symm y) ≤ B * dist (E (E.symm x)) (E (E.symm y)) := hy
  simpa only [Equiv.apply_symm_apply] using h

private theorem grid_near (n : ℕ) (hn : 0 < n) (i : ℤ × ℤ) :
    ∃ j, dist (grid i) (grid (n • j)) ≤ 2 * n := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have he (a : ℤ) : |(a : ℝ) - n * ((a / n : ℤ) : ℝ)| ≤ (n : ℝ) := by
    have eq : (a : ℝ) - n * ((a / n : ℤ) : ℝ) = ((a % n : ℤ) : ℝ) := by
      exact_mod_cast (sub_eq_of_eq_add (Int.emod_add_mul_ediv a n).symm)
    rw [eq, ← Int.cast_abs, abs_of_nonneg (Int.emod_nonneg a hn'.ne')]
    exact_mod_cast (Int.emod_lt_of_pos a hn').le
  refine ⟨(i.1 / n, i.2 / n), ?_⟩
  rw [dist_eq_norm, grid_smul]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa [grid, two_mul] using add_le_add (he i.1) (he i.2)

private theorem zero_frontier : 0 ∈ frontier square := by
  change (0 : ℂ) ∈ frontier (Complex.reProdIm (Icc 0 1) (Icc 0 1))
  rw [Complex.frontier_reProdIm, frontier_Icc zero_le_one, isClosed_Icc.closure_eq]
  simp [Complex.reProdIm]

private theorem approximate (g : ℤ × ℤ → ℂ) {A B : ℝ≥0}
    (ha : ∀ i j, dist (grid i) (grid j) ≤ A * dist (g i) (g j))
    (hl : ∀ i j, dist (g i) (g j) ≤ B * dist (grid i) (grid j)) :
    ∃ (F : ℂ → ℂ) (C E : ℝ≥0) (M : ℝ), AntilipschitzWith C F ∧ LipschitzWith E F ∧
      ∀ i, dist (F (g i)) (grid i) ≤ M := by
  obtain ⟨H, n, d⟩ := draw g ha hl
  obtain ⟨F, C, E, hF⟩ := uniform_fill d
  obtain ⟨G, hc, he, heq⟩ := glue d ha F hF
  obtain ⟨M, hM⟩ := d.near
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast d.pos.ne'
  let T := fun z : ℂ ↦ (n : ℂ) * G.symm z
  have ht : LipschitzWith ‖(n : ℂ)‖₊ (fun z : ℂ ↦ (n : ℂ) * z) := lipschitzWith_smul _
  have hi : LipschitzWith ‖(n : ℂ)⁻¹‖₊ (fun z : ℂ ↦ (n : ℂ)⁻¹ * z) := lipschitzWith_smul _
  have hanti := hi.to_rightInverse (g := fun z : ℂ ↦ (n : ℂ) * z)
    (fun z ↦ inv_mul_cancel_left₀ hn z)
  have hG := hc.to_rightInverse (g := G.symm) (fun z ↦ G.apply_symm_apply z)
  refine ⟨T, _, _, (n : ℝ) * (E * (B * (2 * n) + M)) + 2 * n,
    hanti.comp hG, ht.comp he, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := grid_near n d.pos i
  have hjw : grid j ∈ wire := mem_iUnion.mpr ⟨j, 0, zero_frontier, add_zero _⟩
  have heq' : G.symm (H (grid j)) = grid j := by rw [← heq hjw, G.symm_apply_apply]
  have hdist : dist (g i) (H (grid j)) ≤ B * (2 * n) + M := by
    refine (dist_triangle _ (g (n • j)) _).trans (add_le_add ((hl _ _).trans ?_) ?_)
    · exact mul_le_mul_of_nonneg_left hj B.coe_nonneg
    · rw [dist_comm]; exact hM j
  refine (dist_triangle _ (grid (n • j)) _).trans (add_le_add ?_ (by rwa [dist_comm]))
  rw [grid_smul]
  have h := (ht.comp he).dist_le_mul (g i) (H (grid j))
  simp only [comp_apply, heq', NNReal.coe_mul, coe_nnNorm, Complex.norm_natCast] at h
  exact h.trans (by rw [mul_assoc]; gcongr)

private theorem rectify (g : ℤ × ℤ → ℂ) {A B : ℝ≥0}
    (ha : ∀ i j, dist (grid i) (grid j) ≤ A * dist (g i) (g j))
    (hl : ∀ i j, dist (g i) (g j) ≤ B * dist (grid i) (grid j)) :
    ∃ (F : ℂ → ℂ) (C E : ℝ≥0), AntilipschitzWith C F ∧ LipschitzWith E F ∧
      ∀ i, F (g i) = grid i := by
  obtain ⟨F, C, E, M, hc, he, hnear⟩ := approximate g ha hl
  have hpos : 0 < (A : ℝ) * C + 1 := by positivity
  have hsep : Pairwise fun i j ↦ 1 / ((A : ℝ) * C + 1) ≤ dist (F (g i)) (F (g j)) := by
    intro i j hij
    rw [div_le_iff₀ hpos, mul_comm]
    calc
      1 ≤ dist (grid i) (grid j) := grid_sep hij
      _ ≤ A * dist (g i) (g j) := ha i j
      _ ≤ A * (C * dist (F (g i)) (F (g j))) :=
        mul_le_mul_of_nonneg_left (hc.le_mul_dist _ _) A.coe_nonneg
      _ ≤ _ := by rw [← mul_assoc]; gcongr; simp
  obtain ⟨G, _, _, hg, lg, eg⟩ := PlanarDisplacement.correct grid_inj grid_diff
    (div_pos zero_lt_one hpos) hsep hnear
  exact ⟨G ∘ F, _, _, hg.comp hc, lg.comp he, eg⟩

/--
Resolved true: Dymond and Kaluža proved that every bi-Lipschitz map `ℤ² → ℝ²` extends to a
bi-Lipschitz map of `ℝ²` (Theorem 1.1) and state that this completely solves Navas' problem:
extending the inverse of a bi-Lipschitz bijection `D → ℤ²` and inverting gives `L`. Source: F.
Adiceam, D. Damanik, F. Gähler, U. Grimm, A. Haynes, A. Julien, A. Navas, L. Sadun and B. Weiss,
Open Problems and Conjectures Related to the Theory of Mathematical Quasicrystals (2016),
arXiv:1604.06280, Problem 2.6.1 (A. Navas); resolution: M. Dymond and V. Kaluža, Planar bilipschitz
extension from separated nets, J. London Math. Soc. 113 (2026), e70540, arXiv:2410.22294, Theorem
1.1: every L-bilipschitz f : ℤ² → ℝ² extends to a p(L)-bilipschitz F : ℝ² → ℝ²,
https://arxiv.org/abs/2410.22294.
-/
public theorem deloneBilipschitzRectification_holds : deloneBilipschitzRectification := by
  rintro D ⟨f, A, B, hf, _, ha, hl⟩
  let e := Complex.orthonormalBasisOneI.repr
  let b := hf.equiv f
  have hm (i : ℤ × ℤ) : e (grid i) ∈ integerLattice := by
    rw [← grid_range]
    exact ⟨i, rfl⟩
  let p (i : ℤ × ℤ) := b.symm ⟨e (grid i), hm i⟩
  let g (i : ℤ × ℤ) := e.symm (p i)
  have hp (i : ℤ × ℤ) : f (p i) = e (grid i) :=
    congrArg Subtype.val (b.apply_symm_apply ⟨e (grid i), hm i⟩)
  have hdist (i j : ℤ × ℤ) : dist (g i) (g j) = dist (p i) (p j) := e.symm.isometry.dist_eq _ _
  have hfd (i j : ℤ × ℤ) : dist (f (p i)) (f (p j)) = dist (grid i) (grid j) := by
    rw [hp, hp, e.isometry.dist_eq]
  obtain ⟨F, C, E, hC, hE, hF⟩ := rectify g (A := B) (B := A) (by
    intro i j
    rw [hdist, ← hfd]
    exact hl.dist_le_mul (p i) (p j)) (by
    intro i j
    rw [hdist, ← hfd]
    exact ha.le_mul_dist (p i) (p j))
  let L := e ∘ F ∘ e.symm
  have haL : AntilipschitzWith (C + 1) L := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simp only [L, comp_apply, e.isometry.dist_eq, NNReal.coe_add, NNReal.coe_one]
    have h := hC.le_mul_dist (e.symm x) (e.symm y)
    rw [e.symm.isometry.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  refine ⟨L, C + 1, _, by positivity, haL,
    e.lipschitzWith.comp (hE.comp e.symm.lipschitzWith), ?_⟩
  refine (Set.image_congr ?_).trans hf.image_eq
  intro x hx
  have hmem : f x ∈ range (e ∘ grid) := by
    change f x ∈ range (Complex.orthonormalBasisOneI.repr ∘ grid)
    rw [grid_range]
    exact hf.mapsTo hx
  obtain ⟨i, hi⟩ := hmem
  change e (grid i) = f x at hi
  have hx' : (p i).val = x := hf.injOn (p i).property hx ((hp i).trans hi)
  change e (F (e.symm x)) = f x
  rw [← hx']
  exact (congrArg e (hF i)).trans (hp i).symm

end MathlibExt.Geometry.DeloneSetBilipschitzRectificationAMR65Problem0014Wanted
