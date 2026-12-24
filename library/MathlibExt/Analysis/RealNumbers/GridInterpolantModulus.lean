/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Translation bounds for linear interpolation on the integer grid

With a fixed shift, the increment of an interpolant is affine until either endpoint
crosses an integer. Thus the worst increment can be tested at these two sets of breakpoints.
This yields an exact worst-case modulus on the whole line from a discrete modulus on the grid.
-/

public section

open Set Metric AffineMap

namespace Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Linear interpolation on the integer grid.**
On each unit interval $[j,j+1]$, interpolate affinely between the samples $a_j$ and
$a_{j+1}$ in a real normed space.

Source: defined here. -/
@[expose] noncomputable def gridInterpolant (a : ℤ → E) (x : ℝ) : E :=
  lineMap (a ⌊x⌋) (a (⌊x⌋ + 1)) (Int.fract x)

private lemma cell {u : ℝ} (a : ℤ → E) (j : ℤ) (hu : u ∈ Icc 0 1) :
    gridInterpolant a (j + u) = lineMap (a j) (a (j + 1)) u := by
  rcases hu.2.eq_or_lt with rfl | h
  · rw [← Int.cast_one (R := ℝ), ← Int.cast_add]; simp [gridInterpolant]
  · have he : ⌊(j : ℝ) + u⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith⟩
    simp [gridInterpolant, Int.fract, he]

private lemma at_int (a : ℤ → E) (j : ℤ) : gridInterpolant a j = a j := by simp [gridInterpolant]

private noncomputable def branch (a : ℤ → E) (j : ℤ) : ℝ →ᵃ[ℝ] E :=
  (lineMap (a j) (a (j + 1))).comp (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ (j : ℝ))

private lemma on_branch {x : ℝ} {j : ℤ} (a : ℤ → E) (hx : x ∈ Icc (j : ℝ) (j + 1)) :
    gridInterpolant a x = branch a j x := by
  have h := cell (u := x-j) a j (by constructor <;> linarith [hx.1, hx.2])
  rwa [show (j : ℝ) + (x-j) = x by ring] at h

/-- **Continuity of the integer-grid interpolant.**
Linear interpolation of any sequence of samples indexed by all integers is continuous
on the real line. No global bound on the samples or their increments is required.

Source: proved here. -/
theorem continuous_gridInterpolant (a : ℤ → E) : Continuous (gridInterpolant a) := by
  have hc (j : ℤ) : ContinuousOn (gridInterpolant a) (Icc (j : ℝ) (j + 1)) := by
    have h : Continuous (fun x : ℝ ↦ lineMap (a j) (a (j + 1)) (x - j)) :=
      lineMap_continuous.comp (continuous_id.sub continuous_const)
    exact h.continuousOn.congr (fun x hx ↦ on_branch a hx)
  apply continuous_iff_continuousAt.mpr; intro x
  let j := ⌊x⌋
  have h := (hc (j-1)).union_of_isClosed (hc j) isClosed_Icc isClosed_Icc
  apply h.continuousAt
  apply Filter.mem_of_superset (Ioo_mem_nhds (a := (j : ℝ) - 1) (b := (j : ℝ) + 1)
    (by linarith [Int.floor_le x] : (j : ℝ) - 1 < x) (Int.lt_floor_add_one x))
  intro y hy; rcases le_or_gt y (j : ℝ) with h | h
  · left; simp only [Int.cast_sub, Int.cast_one]; exact ⟨hy.1.le, by linarith⟩
  · exact Or.inr ⟨h.le, hy.2.le⟩

private lemma endpoints {f : ℝ →ᵃ[ℝ] E} {L U s M : ℝ} (hs : s ∈ Icc L U)
    (hL : ‖f L‖ ≤ M) (hU : ‖f U‖ ≤ M) : ‖f s‖ ≤ M := by
  have hc := (Convex.affine_preimage f (convex_closedBall (0 : E) M)).ordConnected
  exact mem_closedBall_zero_iff.mp (hc.out (mem_closedBall_zero_iff.mpr hL)
    (mem_closedBall_zero_iff.mpr hU) hs : f s ∈ closedBall 0 M)

/-- **Two sets of knots suffice to test every increment at a fixed real shift.**
Write $F$ for the integer-grid interpolant of samples in a real normed space. At any real
shift $h$, $\|F(x+h)-F(x)\|\le M$ holds for every real $x$ if and only if it holds at
each $x$ for which $x$ or $x+h$ is an integer.

Source: proved here. -/
theorem gridInterpolant_shift_bound_iff (a : ℤ → E) (h M : ℝ) :
    (∀ x : ℝ, ‖gridInterpolant a (x+h) - gridInterpolant a x‖ ≤ M) ↔
      ∀ x : ℝ, (∃ j : ℤ, x = j ∨ x + h = j) →
        ‖gridInterpolant a (x + h) - gridInterpolant a x‖ ≤ M := by
  refine ⟨fun H x _ ↦ H x, fun H x ↦ ?_⟩
  let j := ⌊x⌋
  let k := ⌊x+h⌋
  let L := max (j : ℝ) (k-h)
  let U := min ((j : ℝ)+1) ((k : ℝ)+1-h)
  have hx : x ∈ Icc L U := ⟨max_le (Int.floor_le x) (by linarith [Int.floor_le (x+h)]),
    le_min (Int.lt_floor_add_one x).le (by linarith [(Int.lt_floor_add_one (x+h)).le])⟩
  let g := (branch a k).comp (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ h) - branch a j
  have hg (t : ℝ) (ht : t ∈ Icc L U) : gridInterpolant a (t+h) - gridInterpolant a t = g t := by
    have htj : t ∈ Icc (j : ℝ) (j + 1) := ⟨(le_max_left ..).trans ht.1, ht.2.trans (min_le_left ..)⟩
    have htk : t+h ∈ Icc (k : ℝ) (k+1) := by
      have h₁ := (le_max_right ..).trans ht.1; have h₂ := ht.2.trans (min_le_right ..)
      constructor <;> linarith only [h₁,h₂]
    rw [on_branch a htk, on_branch a htj]; rfl
  have hL : ∃ m : ℤ, L = m ∨ L+h = m := by
    rcases le_total (j : ℝ) (k-h) with h' | h'
    · exact ⟨k, Or.inr (by simp [L, max_eq_right h'])⟩
    · exact ⟨j, Or.inl (max_eq_left h')⟩
  have hU : ∃ m : ℤ, U = m ∨ U+h = m := by
    rcases le_total ((j : ℝ)+1) ((k : ℝ)+1-h) with h' | h'
    · exact ⟨j+1, Or.inl (by simp [U, min_eq_left h'])⟩
    · exact ⟨k+1, Or.inr (by simp [U, min_eq_right h'])⟩
  have hLU := hx.1.trans hx.2
  rw [hg x hx]; apply endpoints hx
  · rw [← hg L ⟨le_rfl, hLU⟩]; exact H L hL
  · rw [← hg U ⟨hLU, le_rfl⟩]; exact H U hU

private lemma blend_bound (a b : E) {u A B : ℝ} (hu : u ∈ Icc 0 1) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖lineMap a b u‖ ≤ (1-u)*A + u*B := by
  rw [lineMap_apply_module]; apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu.2), Real.norm_of_nonneg hu.1]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left hb hu.1)

/-- **Real-lag bound from two neighboring integer-lag bounds.**
Let $k$ be a nonnegative integer. If all discrete increments at lags $k$ and $k+1$ have norms
bounded by $A$ and $B$, respectively, then every increment of the linear interpolant at lag
$k+u$, $0\le u\le1$, has norm at most $(1-u)A+uB$.

Source: proved here. -/
theorem norm_gridInterpolant_shift_le (a : ℤ → E) (k : ℕ) {u A B : ℝ} (hu : u ∈ Icc 0 1)
    (ha : ∀ j : ℤ, ‖a (j + k) - a j‖ ≤ A) (hb : ∀ j : ℤ, ‖a (j + (k+1 : ℕ)) - a j‖ ≤ B) :
    ∀ x : ℝ, ‖gridInterpolant a (x + (k+u)) - gridInterpolant a x‖ ≤ (1-u)*A + u*B := by
  apply (gridInterpolant_shift_bound_iff ..).mpr; rintro x ⟨j,hx | hx⟩
  · subst x
    rw [show (j : ℝ) + (k+u) = ((j + k : ℤ) : ℝ) + u by simp [add_assoc], cell a _ hu, at_int]
    have H := blend_bound _ _ hu (ha j) (hb j)
    have hj : j + (k+1 : ℕ) = (j + k) + 1 := by omega
    rw [hj] at H
    calc ‖lineMap (a (j + k)) (a ((j + k) + 1)) u - a j‖ =
        ‖lineMap (a (j + k) - a j) (a ((j + k) + 1) - a j) u‖ := by
          congr 1; simp only [lineMap_apply_module]; module
      _ ≤ _ := H
  · let i : ℤ := j-k-1
    have hi : i + (k+1 : ℕ) = j := by dsimp [i]; omega
    have hi' : i+1+k = j := by dsimp [i]; omega
    have ht : 1-u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have he : x = (i : ℝ) + (1-u) := by dsimp [i]; push_cast; linarith
    rw [hx, at_int, he, cell a i ht]
    have H := blend_bound _ _ ht (hb i) (ha (i+1))
    rw [hi,hi'] at H
    calc ‖a j - lineMap (a i) (a (i+1)) (1-u)‖ =
        ‖lineMap (a j - a i) (a j - a (i+1)) (1-u)‖ := by
          congr 1; simp only [lineMap_apply_module]; module
      _ ≤ _ := by linarith only [H]

private lemma radial_samples {w : ℕ → ℝ} (hw : Monotone w)
    (hs : ∀ i j, w (i + j) ≤ w i + w j) (j : ℤ) (m : ℕ) :
    |w (j + (m : ℤ)).natAbs - w j.natAbs| ≤ w m := by
  have h₁ : (j + (m : ℤ)).natAbs ≤ j.natAbs + m := by simpa using Int.natAbs_add_le j (m : ℤ)
  have h₂ : j.natAbs ≤ (j + (m : ℤ)).natAbs + m := by
    simpa using Int.natAbs_add_le (j + (m : ℤ)) (-(m : ℤ))
  exact abs_le.mpr ⟨by linarith [(hw h₂).trans (hs _ _)], by linarith [(hw h₁).trans (hs _ _)]⟩

/-- **Sharp real-lag modulus for linear interpolation of integer samples.**
Suppose $w:\mathbb N\to\mathbb R$ is nondecreasing and subadditive with $w(0)=0$. Among
all real sequences on the integer grid satisfying $|a_{j+m}-a_j|\le w(m)$ at every
integer lag $m\ge0$, the greatest absolute increment of the interpolant at lag $k+u$,
where $k$ is a nonnegative integer and $0\le u\le1$, is $(1-u)w(k)+u w(k+1)$; the bound is attained.

Source: proved here. -/
theorem isGreatest_gridInterpolant_shift {w : ℕ → ℝ} (hw₀ : w 0 = 0) (hw : Monotone w)
    (hs : ∀ i j, w (i + j) ≤ w i + w j) (k : ℕ) {u : ℝ} (hu : u ∈ Icc 0 1) :
    IsGreatest {v : ℝ | ∃ a : ℤ → ℝ, (∀ j : ℤ, ∀ m : ℕ, |a (j + m) - a j| ≤ w m) ∧
      ∃ x : ℝ, v = |gridInterpolant a (x + (k + u)) - gridInterpolant a x|}
      ((1 - u) * w k + u * w (k + 1)) := by
  constructor
  · let a (j : ℤ) := w j.natAbs
    refine ⟨a, radial_samples hw hs, 0, ?_⟩
    have h₀ : gridInterpolant a 0 = 0 := by simpa [a, hw₀] using at_int a 0
    have hc := cell (u := u) a (k : ℤ) hu
    simp only [Int.cast_natCast] at hc
    rw [zero_add, hc, lineMap_apply_ring, h₀, sub_zero]
    have hk : 0 ≤ w k := hw₀ ▸ hw (Nat.zero_le k)
    have hk' : 0 ≤ w (k+1) := hw₀ ▸ hw (Nat.zero_le _)
    simp only [a, Int.natAbs_natCast, ← Nat.cast_add_one (R := ℤ)]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hk) (mul_nonneg hu.1 hk'))]
  · rintro v ⟨a,ha,x,rfl⟩
    exact norm_gridInterpolant_shift_le a k hu (fun j ↦ ha j k) (fun j ↦ ha j (k+1)) x

end Real
