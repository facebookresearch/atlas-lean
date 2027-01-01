/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The moment equations for two-scale selection

The list `[a, b, …]` indexes the product of moments of orders `a + 1, b + 1, …`.
Neutral mutation lowers the degree and resampling preserves degree but shortens the list.
Thus the sum of degree and length orders the neutral terms triangularly. Comparing against
one barrier in this order leaves only the selection terms in the iteration constant.
-/

open Filter Set Topology

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Sum the values of `F` obtained by merging the extra exponent `a + 1` into each
successive exponent of the list, whose entries encode exponents minus one. -/
@[expose] public def mergeSum (a : ℕ) : List ℕ → (List ℕ → ℝ) → ℝ
  | [], _ => 0
  | b :: l, F => F ((a + b + 1) :: l) + mergeSum a l (fun u => F (b :: u))

/-- Moment generator with individual selection coefficient `σ`, group selection strength `γ`,
and pair resampling rate `β`. Each entry `a` represents a power `a + 1`. The head contributes
its own mutation and selection terms and all pairs with the tail. -/
@[expose] public def momentRow (σ γ β : ℝ) : List ℕ → (List ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: l, F =>
    (a + 1 : ℝ) * a * (F ((a - 1) :: l) - F (a :: l)) +
    σ * (a + 1 : ℝ) * (F ((a + 1) :: l) - F (a :: l)) +
    γ * (F ((a + 1) :: l) - F (0 :: a :: l)) +
    β * (mergeSum a l F - l.length * F (a :: l)) +
    momentRow σ γ β l (fun u => F (a :: u))

private def degree : List ℕ → ℕ
  | [] => 0
  | a :: l => degree l + (a + 1)

private lemma mergeSum_le (a : ℕ) (l : List ℕ) (F : List ℕ → ℝ) (k M : ℝ)
    (h : ∀ u, degree u ≤ degree (a :: l) → u.length ≤ l.length → k * F u ≤ M) :
    k * mergeSum a l F ≤ l.length * M := by
  induction l generalizing F with
  | nil => simp [mergeSum]
  | cons b l ih =>
    have h₁ := h ((a + b + 1) :: l) (by simp only [degree]; omega) (by simp)
    have h₂ := ih (fun u => F (b :: u)) (fun u hu hlen => h (b :: u)
      (by simp only [degree] at hu ⊢; omega) (by simpa using hlen))
    simp only [mergeSum, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add]
    linarith

variable {σ γ β s B : ℝ} {f : ℝ → List ℕ → ℝ}

private lemma momentRow_le (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (l : List ℕ) (F : List ℕ → ℝ) (k : ℝ)
    (hmax : ∀ u, degree u ≤ degree l → degree u + u.length < degree l + l.length →
      k * F u ≤ k * F l)
    (hbound : ∀ u, degree u ≤ degree l + 1 → |k * F u| ≤ B) :
    k * momentRow σ γ β l F ≤ 2 * (σ + γ) * degree l * B := by
  induction l generalizing F with
  | nil => simp [momentRow, degree]
  | cons a l ih =>
    have htail := ih (fun u => F (a :: u)) (fun u hu hr => hmax (a :: u)
      (by simp only [degree]; omega) (by simp only [degree, List.length_cons]; omega))
      (fun u hu => hbound (a :: u) (by simp only [degree]; omega))
    have hpair := mergeSum_le a l F k (k * F (a :: l)) fun u hu hlen =>
      hmax u hu (by rw [List.length_cons]; omega)
    have hp := mul_nonpos_of_nonneg_of_nonpos hβ (sub_nonpos.mpr hpair)
    have ha : k * F ((a - 1) :: l) ≤ k * F (a :: l) := by
      by_cases h : a = 0
      · simp [h]
      exact hmax _ (by simp only [degree]; omega) (by simp only [degree, List.length_cons]; omega)
    have hn := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (a + 1 : ℝ) * a)
      (sub_nonpos.mpr ha)
    have hu := (abs_le.mp (hbound ((a + 1) :: l) (by simp only [degree]; omega))).2
    have hd := (abs_le.mp (hbound (a :: l) (by omega))).1
    have hg := (abs_le.mp (hbound (0 :: a :: l) (by simp only [degree]; omega))).1
    have hs := mul_le_mul_of_nonneg_left (by linarith :
      k * F ((a + 1) :: l) - k * F (a :: l) ≤ 2 * B) (by positivity : 0 ≤ σ * (a + 1 : ℝ))
    have ht := mul_le_mul_of_nonneg_left (by linarith :
      k * F ((a + 1) :: l) - k * F (0 :: a :: l) ≤ 2 * B) hγ
    simp only [momentRow, degree, Nat.cast_add, Nat.cast_one]
    linarith only [htail, hp, hn, hs, ht, (by positivity : 0 ≤ γ * a * B)]

private def majorant (C B s : ℝ) (N r : ℕ) (t : ℝ) : ℝ :=
  B * (N + r).choose r * (C * (t - s)) ^ r

private lemma majorant_deriv (C B s : ℝ) (N r : ℕ) (t : ℝ) :
    HasDerivAt (majorant C B s N (r + 1))
      (C * (N + 1 : ℝ) * majorant C B s (N + 1) r t) t := by
  have h := Nat.choose_succ_right_eq (N + (r + 1)) r
  rw [show N + (r + 1) - r = N + 1 by omega,
    show N + (r + 1) = N + 1 + r by omega] at h
  have h' : ((N + 1 + r).choose (r + 1) : ℝ) * (r + 1 : ℝ) =
      ((N + 1 + r).choose r : ℝ) * (N + 1 : ℝ) := by exact_mod_cast h
  have hpow := (((hasDerivAt_id' t).sub_const s).const_mul C).pow (r + 1)
  unfold majorant
  rw [show N + (r + 1) = N + 1 + r by omega]
  convert hpow.const_mul (B * ((N + 1 + r).choose (r + 1) : ℝ)) using 1
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination -B * (C * (t - s)) ^ r * C * h'

variable (hσ : 0 ≤ σ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hc : ∀ l, Continuous (fun t => f t l)) (hi : ∀ l, f s l = 0)
    (hd : ∀ l t, s ≤ t → HasDerivWithinAt (fun x => f x l) (momentRow σ γ β l (f t)) (Ici t) t)
    (hb : ∀ l t, s ≤ t → |f t l| ≤ B)

include hσ hγ hβ hc hi hd in
private lemma compare_row (N r : ℕ) (k : ℝ) (hk : |k| = 1)
    (hprev : ∀ u, degree u ≤ N + 2 → ∀ t, s ≤ t →
      |f t u| ≤ majorant (2 * (σ + γ)) B s (N + 1) r t) :
    ∀ l, degree l ≤ N + 1 → ∀ t, s ≤ t →
      k * f t l ≤ majorant (2 * (σ + γ)) B s N (r + 1) t := by
  let C := 2 * (σ + γ)
  let A := majorant C B s N (r + 1)
  let D := majorant C B s (N + 1) r
  have hC : 0 ≤ C := by unfold C; positivity
  intro l
  induction l using WellFounded.induction (measure (fun u : List ℕ => degree u + u.length)).wf with
  | h l ih =>
    intro hl t ht
    have hlim : Tendsto (fun ε : ℝ => A t + ε * (t - s)) (𝓝[>] 0) (𝓝 (A t)) := by
      have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (tendsto_const_nhds (x := A t)).add (hε.mul_const (t - s))
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    have hA (x : ℝ) : HasDerivAt (fun y => A y + ε * (y - s))
        (C * (N + 1 : ℝ) * D x + ε) x := by
      simpa only [mul_one] using (majorant_deriv C B s N r x).fun_add
        (((hasDerivAt_id' x).sub_const s).const_mul ε)
    refine image_le_of_deriv_right_lt_deriv_boundary
      (f := fun x => k * f x l) (f' := fun x => k * momentRow σ γ β l (f x))
      (continuous_const.mul (hc l)).continuousOn (fun x hx => (hd l x hx.1).const_mul k)
      (by simp [hi l, A, majorant]) hA ?_ (show t ∈ Icc s t from ⟨ht, le_rfl⟩)
    intro x hx heq
    have hD : 0 ≤ D x := (abs_nonneg _).trans (hprev l (by omega) x hx.1)
    have hrow := momentRow_le hσ hγ hβ hD l (f x) k (fun u hu hr => by
      rw [heq]
      exact (ih u hr (hu.trans hl) x hx.1).trans
        (le_add_of_nonneg_right (mul_nonneg hε.le (sub_nonneg.mpr hx.1)))) (fun u hu => by
          rw [abs_mul, hk, one_mul]
          exact hprev u (by omega) x hx.1)
    have hdeg : (degree l : ℝ) ≤ N + 1 := by exact_mod_cast hl
    exact lt_of_le_of_lt (hrow.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdeg hC) hD)) (lt_add_of_pos_right _ hε)

include hσ hγ hβ hc hi hd hb in
private lemma iterated_bound (r N : ℕ) (l : List ℕ) (hl : degree l ≤ N + 1) (t : ℝ) (ht : s ≤ t) :
    |f t l| ≤ majorant (2 * (σ + γ)) B s N r t := by
  induction r generalizing N l t with
  | zero => simpa [majorant] using hb l t ht
  | succ r ih =>
    have h := fun k hk => compare_row hσ hγ hβ hc hi hd N r k hk (ih (N + 1)) l hl t ht
    exact abs_le.mpr ⟨neg_le.mp (by simpa using h (-1) (by norm_num)),
      by simpa using h 1 (by norm_num)⟩

include hσ hγ hβ hB hc hi hd hb in
private lemma short_time {t : ℝ} (ht : s ≤ t) (hsmall : 2 * (2 * (σ + γ) * (t - s)) < 1) :
    ∀ l, f t l = 0 := by
  intro l
  let q := 2 * (σ + γ) * (t - s)
  have hq : 0 ≤ q := mul_nonneg (by positivity) (sub_nonneg.mpr ht)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2 * q by positivity) hsmall).const_mul (B * 2 ^ degree l)
  rw [mul_zero] at hlim
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hlim (Eventually.of_forall fun r => ?_)
  refine (iterated_bound hσ hγ hβ hc hi hd hb r (degree l) l (by omega) t ht).trans ?_
  have hchoose : ((degree l + r).choose r : ℝ) ≤ 2 ^ (degree l + r) := by
    exact_mod_cast Nat.choose_le_two_pow (degree l + r) r
  change B * _ * q ^ r ≤ B * 2 ^ degree l * (2 * q) ^ r
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchoose hB)
    (pow_nonneg hq r)).trans_eq ?_
  rw [pow_add, mul_pow 2 q, mul_assoc B, mul_assoc B, mul_assoc]

include hσ hγ hβ hB hc hi hd hb in
/-- For nonnegative individual and group selection coefficients `σ, γ` and pair rate `β`,
a coordinatewise continuous family, uniformly bounded in absolute value by `B ≥ 0` from
`s` on, with zero initial values at `s` and right derivatives given by the moment rows
at every `t ≥ s`, vanishes at all such times. -/
public theorem momentRow_zero {t : ℝ} (ht : s ≤ t) : ∀ l, f t l = 0 := by
  let S := {x : ℝ | ∀ l, f x l = 0}
  have hclosed : IsClosed S := by
    unfold S
    rw [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_eq (hc l) continuous_const
  refine (hclosed.inter isClosed_Icc).mem_of_ge_of_forall_exists_gt hi ht ?_
  rintro x ⟨hx, hsx, hxt⟩
  have hnear : ∀ᶠ y in 𝓝[>] x, 2 * (2 * (σ + γ) * (y - x)) < 1 := by
    have h : Continuous (fun y : ℝ => 2 * (2 * (σ + γ) * (y - x))) := by fun_prop
    exact (h.continuousWithinAt.eventually (gt_mem_nhds (by simp)))
  have hI : ∀ᶠ y in 𝓝[>] x, x < y ∧ y < t := Ioo_mem_nhdsGT hxt
  obtain ⟨y, hy, hxy, hyt⟩ := (hnear.and hI).exists
  exact ⟨y, short_time hσ hγ hβ hB hc hx (fun l u hu => hd l u (hsx.trans hu))
    (fun l u hu => hb l u (hsx.trans hu)) (le_of_lt hxy) hy, hxy, le_of_lt hyt⟩

end Domains.Biology.PopulationGenetics.TwoScaleSelection
