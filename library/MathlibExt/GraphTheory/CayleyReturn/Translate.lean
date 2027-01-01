/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Smoothing
import MathlibExt.GraphTheory.CayleyReturn.Samples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Comparing translations on smoothed functions

For finite sets with `Steps A`, `Steps T`, `T * U ⊆ B`, and `T * B ⊆ A`, the translation
estimate uses two samples, one of inputs and one of evaluation points. Under `n, m > 0`,
`L ≥ 0`, `b > 0`, `b² ≤ d!`, and `d! * (2 * L)^d / b^n < (1 / m)^d`, there is a function from
the group to `d × d` arrays with entries in `Fin (2 * m + 1)`. For every pair `g, l ∈ T` with
equal codes it gives `Moves A n U L (5^d * 5^d / m) (g * l⁻¹)`.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

noncomputable section

variable {G : Type*} [Group G] {g : G}

/-- The left translate of `f` by `g` takes the value `f (g⁻¹ * x)` at `x`. -/
def shift (g : G) (f : G → ℝ) (x : G) : ℝ := f (g⁻¹ * x)

/-- The function `f` satisfies `|f x| ≤ L` everywhere and vanishes outside `A`. -/
structure Input (A : Finset G) (L : ℝ) (f : G → ℝ) : Prop where
  bound : ∀ x, |f x| ≤ L
  outside : ∀ x ∉ A, f x = 0

variable [DecidableEq G] {A B T : Finset G} {L : ℝ} {f : G → ℝ} {d n : ℕ}

/-- **Translating a bounded input.** If `|f| ≤ L` everywhere and `f` vanishes outside `B`, then
for `g ∈ T` with `T * B ⊆ A` the left translate by `g` has the same bound and vanishes outside
`A`. -/
theorem Input.shift_of_mem (h : Input B L f) (hg : g ∈ T) (hB : T * B ⊆ A) :
    Input A L (shift g f) := by
  refine ⟨fun x ↦ h.bound _, fun x hx ↦ h.outside _ fun he ↦ hx (hB ?_)⟩
  simpa using mul_mem_mul hg he

/-- **Left translations and smoothing.** For any finite averaging set `A`, smoothing for `n`
rounds commutes with left translation by any group element. -/
theorem smooth_shift (A : Finset G) (n : ℕ) (g : G) (f : G → ℝ) :
    smooth A (shift g f) n = shift g (smooth A f n) := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp [smooth, ih, shift, avg, mul_assoc]

/-- **Smoothing a difference.** For any finite averaging set `A`, smoothing a difference of real
functions for `n` rounds gives the difference of their smoothed values. -/
theorem smooth_sub (A : Finset G) (n : ℕ) (f h : G → ℝ) :
    smooth A (f - h) n = smooth A f n - smooth A h n := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp [smooth, ih, avg, sum_sub_distrib, sub_div]

/-- **Homogeneity of smoothing.** For any finite averaging set `A`, smoothing for `n` rounds
commutes with multiplication by a real scalar. -/
theorem smooth_smul (A : Finset G) (n : ℕ) (c : ℝ) (f : G → ℝ) :
    smooth A (c • f) n = c • smooth A f n := by
  induction n with
  | zero => rfl
  | succ n ih => funext x; simp [smooth, ih, avg, ← mul_sum, mul_div_assoc]

/-- For every real function `f` supported on `B` with `|f| ≤ L` and `|smooth A f n| ≤ 1`
everywhere, the left translate of `smooth A f n` by `g` differs from it by at most `ε` in
absolute value at every point. -/
def Moves (A : Finset G) (n : ℕ) (B : Finset G) (L ε : ℝ) (g : G) : Prop :=
  ∀ f, Input B L f → (∀ x, |smooth A f n x| ≤ 1) →
    ∀ x, |shift g (smooth A f n) x - smooth A f n x| ≤ ε

private lemma mesh (m : ℕ) (hm : 0 < m) :
    ∃ c : ℝ → Fin (2 * m + 1), ∀ x y, |x| ≤ 1 → |y| ≤ 1 → c x = c y →
      |x - y| ≤ 1 / (m : ℝ) := by
  let w := fun x : ℝ ↦ (x + 1) * m
  let c := fun x ↦ (⟨min ⌊w x⌋₊ (2 * m), Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (2*m+1))
  have hc (x) (hx : |x| ≤ 1) : (c x : ℝ) ≤ w x ∧ w x < (c x : ℝ) + 1 := by
    have hw : w x ≤ ((2 * m : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hx).2]) (Nat.cast_nonneg _)
    have h0 : 0 ≤ w x := mul_nonneg (by linarith [(abs_le.mp hx).1]) (Nat.cast_nonneg _)
    have hf : ⌊w x⌋₊ ≤ 2 * m := by exact_mod_cast (Nat.floor_le h0).trans hw
    change ((min ⌊w x⌋₊ (2*m) : ℕ) : ℝ) ≤ _ ∧ _ < ((min ⌊w x⌋₊ (2*m) : ℕ) : ℝ) + 1
    rw [min_eq_left hf]
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
  refine ⟨c, ?_⟩
  intro x y hx hy he
  have h := hc x hx
  rw [he] at h
  have h' := hc y hy
  unfold w at h h'
  rw [abs_sub_le_iff]
  constructor <;> apply (le_div_iff₀ (by positivity : 0 < (m : ℝ))).mpr <;> linarith

private lemma two_samples (hA : Steps A) (hn : 0 < n) (hT : T * B ⊆ A) (h1 : 1 ∈ T)
    (hL : 0 ≤ L) {b δ : ℝ} (hb : 0 < b) (hbd : b ^ 2 ≤ d.factorial) (hδ : 0 < δ)
    (hsmall : d.factorial * (2 * L) ^ d / b ^ n < δ ^ d) :
    ∃ v : Fin d → Fin d → G → ℝ, (∀ i j g, |v i j g| ≤ 1) ∧ ∀ g ∈ T, ∀ l ∈ T,
      (∀ i j, |v i j g - v i j l| ≤ δ) →
      ∀ f, Input B L f → (∀ x, |smooth A f n x| ≤ 1) →
      ∀ x, |shift g (smooth A f n) x - shift l (smooth A f n) x| ≤ 5^d * (5^d * δ) := by
  let X := {a : G → ℝ // Input B L a ∧ ∀ x, |smooth A a n x| ≤ 1}
  have hz : smooth A (0 : G → ℝ) n = 0 := by
    simpa using smooth_sub A n (0 : G → ℝ) 0
  have : Nonempty X := ⟨⟨0, ⟨fun _ ↦ by simpa using hL, fun _ _ ↦ rfl⟩, by simp [hz]⟩⟩
  let F := fun (a : X) (p : G × G) ↦ smooth A a.1 n p.1 - smooth A a.1 n p.2
  have hF : ∃ M, ∀ a p, |F a p| ≤ M :=
    ⟨2, fun a p ↦ (abs_sub ..).trans (by linarith [a.2.2 p.1, a.2.2 p.2])⟩
  have hm (u : Fin d → X) (v : Fin d → G × G) :
      |(Matrix.of fun i j ↦ F (u i) (v j)).det| < δ ^ d := by
    rw [← Matrix.det_transpose]
    have ho (j) (x : G) (hx : x ∉ A) := (u j).2.1.outside x (fun he ↦
      hx (hT (by simpa using mul_mem_mul h1 he)))
    exact (smooth_det_le hA (fun j ↦ (u j).1) ho (by positivity : 0 ≤ 2*L)
      (fun j x ↦ ((u j).2.1.bound x).trans (by linarith)) hb hbd hn
      (fun i ↦ (v i).1) (some fun i ↦ (v i).2)).trans_lt hsmall
  obtain ⟨a, ha⟩ := exists_samples F hδ hF hm
  let Y := Fin d × T × T
  let W := fun (y : Y) ↦ shift y.2.1.1 (a y.1).1 - shift y.2.2.1 (a y.1).1
  have hw (y : Y) : Input A (2*L) (W y) := by
    have u := (a y.1).2.1.shift_of_mem y.2.1.2 hT
    have v := (a y.1).2.1.shift_of_mem y.2.2.2 hT
    refine ⟨fun x ↦ (abs_sub ..).trans ?_, fun x hx ↦ ?_⟩
    · linarith [u.bound x, v.bound x]
    · exact sub_eq_zero.mpr ((u.outside x hx).trans (v.outside x hx).symm)
  let H := fun x y ↦ smooth A (W y) n x
  have hh (x y) : H x y = F (a y.1) (y.2.1.1⁻¹ * x, y.2.2.1⁻¹ * x) := by
    simp [H, W, F, smooth_sub, smooth_shift, shift]
  have hH : ∃ M, ∀ x y, |H x y| ≤ M := by
    obtain ⟨M, hM⟩ := hF
    exact ⟨M, fun x y ↦ by rw [hh]; apply hM⟩
  have hdet (u : Fin d → G) (v : Fin d → Y) :
      |(Matrix.of fun i j ↦ H (u i) (v j)).det| < δ ^ d := by
    simpa only [Option.elim, sub_zero, H] using
      (smooth_det_le hA (fun j ↦ W (v j)) (fun j ↦ (hw (v j)).outside) (by positivity)
        (fun j ↦ (hw (v j)).bound) hb hbd hn u none).trans_lt hsmall
  obtain ⟨s, hs⟩ := exists_samples H hδ hH hdet
  refine ⟨fun i j g ↦ shift g (smooth A (a i).1 n) (s j), fun i _ _ ↦ (a i).2.2 _, ?_⟩
  intro g hg l hl hgl f hf hout x
  refine ha (g⁻¹*x,l⁻¹*x) _ (le_mul_of_one_le_left hδ.le (one_le_pow₀ (by norm_num))) ?_
    ⟨f,hf,hout⟩
  intro i
  have htest := hs (i,⟨g,hg⟩,⟨l,hl⟩) δ le_rfl
  simp only [hh] at htest
  exact htest (hgl i) x

/-- Let `A, T, U, B` be finite sets. Suppose `A` and `T` contain the identity and are
inverse-closed, `T * U ⊆ B`, and `T * B ⊆ A`. Assume `n, m > 0`, `L ≥ 0`, `b > 0`, `b² ≤ d!`,
and `d! * (2 * L)^d / b^n < (1 / m)^d`. There is a function assigning each group element a
`d × d` array of labels from `Fin (2 * m + 1)`. For all `g, l ∈ T` with equal arrays and every
`f` supported on `U` with `|f| ≤ L` and `|smooth A f n| ≤ 1` everywhere, left translation by
`g * l⁻¹` changes `smooth A f n` by at most `5^d * 5^d / m` pointwise in absolute value. -/
theorem translation_code (hA : Steps A) (hn : 0 < n) (hT : T * B ⊆ A) (ht : Steps T)
    {U : Finset G} (hu : T * U ⊆ B) (hL : 0 ≤ L) {b : ℝ} (hb : 0 < b)
    (hbd : b ^ 2 ≤ d.factorial) {m : ℕ} (hm : 0 < m)
    (hsmall : d.factorial * (2 * L) ^ d / b ^ n < (1 / (m : ℝ)) ^ d) :
    ∃ code : G → Fin d → Fin d → Fin (2 * m + 1), ∀ g ∈ T, ∀ l ∈ T, code g = code l →
      Moves A n U L (5^d * (5^d * (1 / (m : ℝ)))) (g * l⁻¹) := by
  obtain ⟨v, hv, h⟩ := two_samples hA hn hT ht.one hL hb hbd (by positivity) hsmall
  obtain ⟨c, hc⟩ := mesh m hm
  refine ⟨fun g i j ↦ c (v i j g), ?_⟩
  intro g hg l hl he f hf hbound x
  have htst (i j) := hc (v i j g) (v i j l) (hv ..) (hv ..) (congrFun (congrFun he i) j)
  have hz : ∀ y, |smooth A (shift l⁻¹ f) n y| ≤ 1 := by
    rw [smooth_shift]; exact fun y ↦ hbound _
  have hw := h g hg l hl htst _ (hf.shift_of_mem (ht.inv hl) hu) hz x
  simpa [smooth_shift, shift, mul_assoc] using hw

end

end MathlibExt.GraphTheory.CayleyReturn
