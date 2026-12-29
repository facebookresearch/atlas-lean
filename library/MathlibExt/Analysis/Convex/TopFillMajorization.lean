/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Top-filling bounds for convex functions of capped loads

Levels `0, …, n - 1` carry caps `c v` and share a budget `Q`. The top-filled profile
`topFill c n Q` fills them from the top level down, each level taking the smaller of its cap and
what is left of the budget (`topFill_eq_min`). Let the load of a profile `s` at level `v` be
`a v + w v * s v`, where `a`, `w` and `v ↦ w v * c v` are nondecreasing on the levels and
`w ≥ 0`, and let `h` be convex and nondecreasing on a convex set `I` that holds `a v` and
`a v + w v * c v` for every level `v`. For every feasible profile `s`, that is `0 ≤ s ≤ c` on the
levels with total at most `Q`, the sum of `h` over the loads of `s` is at most its value at the
top-filled profile. This case of the weak majorization inequality of Tomić and Weyl, the weak
form of Karamata's inequality, is formalized here.

## Main definitions

* `topFill`: the top-filled profile.

## Main results

* `topFill_le`, `topFill_nonneg`, `sum_topFill_le`: the top-filled profile stays below the caps,
  is at least `0` when the caps and the budget are, and spends at most a budget `Q ≥ 0`.
* `topFill_eq_min`: each level takes the smaller of its cap and the budget the levels above it
  leave.
* `ConvexOn.sum_le_sum_topFill`: the bound on the sum of `h` over the loads.
* `prod_div_sub_le_prod_div_sub_topFill`: for `p > 0` and `a v + w v * c v < p` on every level,
  the same bound on the product of `p / (p - m)` over the loads `m`.

## Implementation notes

The proof moves mass from lower levels to the top level, one level at a time: by convexity,
moving mass between two loads so that the larger one grows does not lower the sum of `h`. The
product bound is the sum bound for `m ↦ -log (1 - m / p)`, convex and nondecreasing below `p`.
-/

@[expose] public section

open Finset

/-- Top filling of levels `v < n` with caps `c` and budget `Q`, from the top down; `0` elsewhere. -/
noncomputable def topFill (c : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, _, _ => 0
  | n + 1, Q, v => if v = n then min (c n) Q else topFill c n (Q - min (c n) Q) v

/-- Top filling never exceeds the cap of a level `v < n`. -/
theorem topFill_le (c : ℕ → ℝ) {n v : ℕ} (hv : v < n) (Q : ℝ) : topFill c n Q v ≤ c v := by
  induction n generalizing Q with
  | zero => exact absurd hv (Nat.not_lt_zero v)
  | succ n ih =>
      by_cases hvn : v = n
      · subst hvn
        simp only [topFill, ↓reduceIte]
        exact min_le_left _ _
      · simp only [topFill, hvn, ↓reduceIte]
        exact ih (by omega) _

/-- With caps and budget at least `0`, top filling is at least `0`. -/
theorem topFill_nonneg {c : ℕ → ℝ} {n : ℕ} (hc : ∀ v < n, 0 ≤ c v) {Q : ℝ} (hQ : 0 ≤ Q)
    (v : ℕ) : 0 ≤ topFill c n Q v := by
  induction n generalizing Q with
  | zero => simp [topFill]
  | succ n ih =>
      by_cases hvn : v = n
      · subst hvn
        simp only [topFill, ↓reduceIte]
        exact le_min (hc v (by omega)) hQ
      · simp only [topFill, hvn, ↓reduceIte]
        exact ih (fun u hu => hc u (by omega)) (sub_nonneg.mpr (min_le_right _ _))

/-- With a budget at least `0`, top filling spends at most the budget. -/
theorem sum_topFill_le (c : ℕ → ℝ) (n : ℕ) {Q : ℝ} (hQ : 0 ≤ Q) :
    ∑ v ∈ range n, topFill c n Q v ≤ Q := by
  induction n generalizing Q with
  | zero => simpa using hQ
  | succ n ih =>
      rw [sum_range_succ]
      have htop : topFill c (n + 1) Q n = min (c n) Q := by simp [topFill]
      have hrest : ∑ x ∈ range n, topFill c (n + 1) Q x
          = ∑ x ∈ range n, topFill c n (Q - min (c n) Q) x :=
        sum_congr rfl fun x hx => by
          have : x ≠ n := by have := mem_range.mp hx; omega
          simp [topFill, this]
      have := ih (sub_nonneg.mpr (min_le_right (c n) Q))
      rw [htop, hrest]
      linarith

/-- At `v < n`, top filling takes the smaller of the cap and the budget the levels above leave. -/
theorem topFill_eq_min (c : ℕ → ℝ) {n v : ℕ} (hv : v < n) (Q : ℝ) :
    topFill c n Q v = min (c v) (Q - ∑ u ∈ Ico (v + 1) n, topFill c n Q u) := by
  induction n generalizing Q with
  | zero => exact absurd hv (Nat.not_lt_zero v)
  | succ n ih =>
      by_cases hvn : v = n
      · subst hvn
        simp [topFill]
      · have hv' : v < n := by omega
        have hrest : ∑ u ∈ Ico (v + 1) n, topFill c (n + 1) Q u
            = ∑ u ∈ Ico (v + 1) n, topFill c n (Q - min (c n) Q) u :=
          sum_congr rfl fun u hu => by
            have : u ≠ n := by have := (mem_Ico.mp hu).2; omega
            simp [topFill, this]
        have htop : topFill c (n + 1) Q n = min (c n) Q := by simp [topFill]
        have hl : topFill c (n + 1) Q v = topFill c n (Q - min (c n) Q) v := by
          simp [topFill, hvn]
        rw [hl, ih hv' (Q - min (c n) Q), sum_Ico_succ_top (show v + 1 ≤ n by omega), htop,
          hrest]
        congr 1
        ring

namespace TopFill.Internal

/-- Moving mass between two points so that the larger one grows does not lower a convex sum. -/
private theorem two_point {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h) {x y x' y' : ℝ}
    (hx' : x' ∈ I) (hy' : y' ∈ I) (hsum : x + y = x' + y')
    (hxx : x ≤ x') (hyx : y ≤ x') : h x + h y ≤ h x' + h y' := by
  rcases eq_or_lt_of_le (show y' ≤ x' by linarith) with heq | hlt
  · have h1 : x = x' := by linarith
    have h2 : y = x' := by linarith
    rw [h1, h2, ← heq]
  · have hD : 0 < x' - y' := sub_pos.mpr hlt
    have hD' : x' - y' ≠ 0 := hD.ne'
    have key : ∀ z, y' ≤ z → z ≤ x' →
        h z ≤ (z - y') / (x' - y') * h x' + (x' - z) / (x' - y') * h y' := by
      intro z hz1 hz2
      have hz : ((z - y') / (x' - y')) • x' + ((x' - z) / (x' - y')) • y' = z := by
        simp only [smul_eq_mul]
        field_simp
        ring
      have hw : (z - y') / (x' - y') + (x' - z) / (x' - y') = 1 := by
        rw [← add_div, div_eq_one_iff_eq hD']
        ring
      have := hh.2 hx' hy' (div_nonneg (by linarith) hD.le) (div_nonneg (by linarith) hD.le) hw
      rw [hz] at this
      simpa [smul_eq_mul] using this
    have e1 := key x (by linarith) hxx
    have e2 := key y (by linarith) hyx
    have c1 : (x - y') / (x' - y') * h x' + (y - y') / (x' - y') * h x' = h x' := by
      rw [← add_mul, ← add_div, (div_eq_one_iff_eq hD').mpr (by linarith), one_mul]
    have c2 : (x' - x) / (x' - y') * h y' + (x' - y) / (x' - y') * h y' = h y' := by
      rw [← add_mul, ← add_div, (div_eq_one_iff_eq hD').mpr (by linarith), one_mul]
    linarith

/-- Replacing the term at `i ∈ s` of a sum over `s` by `b` adds `b - f i` to the sum. -/
private theorem sum_update_eq {s : Finset ℕ} {i : ℕ} (hi : i ∈ s) (f : ℕ → ℝ) (b : ℝ) :
    ∑ x ∈ s, Function.update f i b x = ∑ x ∈ s, f x - f i + b := by
  rw [sum_update_of_mem hi, sdiff_singleton_eq_erase, ← add_sum_erase s f hi]
  ring

/-- One step of top filling: the lower levels feed the top level until it holds `min (c n) Q`. -/
private theorem lift {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h) (hm : MonotoneOn h I)
    {a w c : ℕ → ℝ} {n : ℕ} (ha : ∀ u ≤ n, a u ≤ a n) (hw : ∀ u ≤ n, w u ≤ w n)
    (hw0 : ∀ v ≤ n, 0 ≤ w v) (hwc : ∀ u ≤ n, w u * c u ≤ w n * c n)
    (hI : ∀ v ≤ n, ∀ x, 0 ≤ x → x ≤ c v → a v + w v * x ∈ I)
    {Q : ℝ} (hQ : 0 ≤ Q) {s : ℕ → ℝ} (hs : ∀ v ≤ n, 0 ≤ s v ∧ s v ≤ c v)
    (hsQ : ∑ v ∈ range (n + 1), s v ≤ Q) :
    ∃ r : ℕ → ℝ, (∀ v < n, 0 ≤ r v ∧ r v ≤ c v) ∧ ∑ v ∈ range n, r v ≤ Q - min (c n) Q ∧
      ∑ v ∈ range (n + 1), h (a v + w v * s v)
        ≤ h (a n + w n * min (c n) Q) + ∑ v ∈ range n, h (a v + w v * r v) := by
  set t := min (c n) Q with ht
  have hcn : 0 ≤ c n := (hs n le_rfl).1.trans (hs n le_rfl).2
  have hsQ' : s n + ∑ v ∈ range n, s v ≤ Q := by
    rw [sum_range_succ] at hsQ
    linarith
  have hsn : s n ≤ t := le_min (hs n le_rfl).2 (by
    have : 0 ≤ ∑ v ∈ range n, s v := sum_nonneg fun v hv => (hs v (mem_range.mp hv).le).1
    linarith)
  have hsn0 : 0 ≤ s n := (hs n le_rfl).1
  set Φ0 := ∑ v ∈ range (n + 1), h (a v + w v * s v) with hΦ0
  have hP : ∀ k ≤ n, ∃ σ : ℝ, ∃ r : ℕ → ℝ, s n ≤ σ ∧ σ ≤ t ∧ (∀ v < n, 0 ≤ r v ∧ r v ≤ c v) ∧
      σ + ∑ v ∈ range n, r v ≤ Q ∧
      Φ0 ≤ h (a n + w n * σ) + ∑ v ∈ range n, h (a v + w v * r v) ∧
      ∀ v < k, r v = 0 ∨ σ = t := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨s n, s, le_rfl, hsn, fun v hv => hs v hv.le, hsQ', ?_, fun v hv => absurd hv
          (Nat.not_lt_zero v)⟩
        rw [hΦ0, sum_range_succ, add_comm]
    | succ k ihk =>
        obtain ⟨σ, r, hσ1, hσ2, hr, hrQ, hΦ, hinv⟩ := ihk (by omega)
        have hkn : k < n := by omega
        by_cases hdone : r k = 0 ∨ σ = t
        · refine ⟨σ, r, hσ1, hσ2, hr, hrQ, hΦ, fun v hv => ?_⟩
          rcases Nat.lt_or_ge v k with h1 | h1
          · exact hinv v h1
          · have : v = k := by omega
            subst this
            exact hdone
        · rw [not_or] at hdone
          obtain ⟨hrk, hσt⟩ := hdone
          have hrk0 : 0 < r k := lt_of_le_of_ne (hr k hkn).1 (Ne.symm hrk)
          have hσt' : σ < t := lt_of_le_of_ne hσ2 hσt
          have hold : ∀ v < k, r v = 0 := fun v hv => (hinv v hv).resolve_right hσt
          have hσ0 : 0 ≤ σ := hsn0.trans hσ1
          have hkmem : k ∈ range n := mem_range.mpr hkn
          by_cases hwk : w k = 0
          · refine ⟨σ, Function.update r k 0, hσ1, hσ2, fun v hv => ?_, ?_, ?_, fun v hv => ?_⟩
            · by_cases hvk : v = k
              · subst hvk
                simp only [Function.update_self]
                exact ⟨le_rfl, (hr v hv).1.trans (hr v hv).2⟩
              · simp only [Function.update_of_ne hvk]
                exact hr v hv
            · rw [sum_update_eq hkmem]
              linarith
            · have hfun : (fun v => h (a v + w v * Function.update r k 0 v))
                  = fun v => h (a v + w v * r v) := by
                funext v
                by_cases hvk : v = k
                · subst hvk
                  simp [hwk]
                · simp [Function.update_of_ne hvk]
              simp only [hfun]
              exact hΦ
            · by_cases hvk : v = k
              · subst hvk
                left
                simp
              · left
                rw [Function.update_of_ne hvk]
                exact hold v (by omega)
          · have hwk0 : 0 < w k := lt_of_le_of_ne (hw0 k hkn.le) (Ne.symm hwk)
            have hwn0 : 0 < w n := lt_of_lt_of_le hwk0 (hw k hkn.le)
            set ℓ := min (w k * r k) (w n * (t - σ)) with hℓ
            have hℓ0 : 0 ≤ ℓ := le_min (by positivity) (by nlinarith)
            have hℓ1 : ℓ ≤ w k * r k := min_le_left _ _
            have hℓ2 : ℓ ≤ w n * (t - σ) := min_le_right _ _
            have hq1 : ℓ / w k ≤ r k := (div_le_iff₀ hwk0).mpr (by linarith)
            have hq2 : ℓ / w n ≤ t - σ := (div_le_iff₀ hwn0).mpr (by linarith)
            have hq3 : ℓ / w n ≤ ℓ / w k :=
              div_le_div_of_nonneg_left hℓ0 hwk0 (hw k hkn.le)
            have hrkQ : r k ≤ Q := by
              have := single_le_sum (f := r) (fun v hv => (hr v
                (mem_range.mp hv)).1) hkmem
              linarith
            have hxy : a k + w k * r k ≤ a n + w n * σ + ℓ := by
              have h1 : a k + w k * r k ≤ a n + w n * σ + w k * r k := by
                have := ha k hkn.le
                nlinarith
              have h2 : a k + w k * r k ≤ a n + w n * σ + w n * (t - σ) := by
                have e1 : w k * r k ≤ w k * c k :=
                  mul_le_mul_of_nonneg_left (hr k hkn).2 (hw0 k hkn.le)
                have e2 : w k * r k ≤ w n * Q :=
                  (mul_le_mul_of_nonneg_left hrkQ (hw0 k hkn.le)).trans
                    (mul_le_mul_of_nonneg_right (hw k hkn.le) hQ)
                have e3 : w k * r k ≤ w n * t := by
                  rw [ht, mul_min_of_nonneg _ _ (hw0 n le_rfl)]
                  exact le_min (e1.trans (hwc k hkn.le)) e2
                have := ha k hkn.le
                nlinarith
              rw [hℓ, ← min_add_add_left]
              exact le_min h1 h2
            refine ⟨σ + ℓ / w n, Function.update r k (r k - ℓ / w k), by
              have : 0 ≤ ℓ / w n := div_nonneg hℓ0 hwn0.le
              linarith, by linarith, fun v hv => ?_, ?_, ?_, fun v hv => ?_⟩
            · by_cases hvk : v = k
              · subst hvk
                simp only [Function.update_self]
                exact ⟨by linarith, by linarith [(hr v hv).2, div_nonneg hℓ0 hwk0.le]⟩
              · simp only [Function.update_of_ne hvk]
                exact hr v hv
            · rw [sum_update_eq hkmem]
              linarith
            · have hfun : (fun v => h (a v + w v * Function.update r k (r k - ℓ / w k) v))
                  = Function.update (fun v => h (a v + w v * r v)) k
                    (h (a k + w k * (r k - ℓ / w k))) := by
                funext v
                by_cases hvk : v = k
                · subst hvk
                  simp
                · simp [Function.update_of_ne hvk]
              have hsum := sum_update_eq hkmem (fun v => h (a v + w v * r v))
                (h (a k + w k * (r k - ℓ / w k)))
              rw [hfun] at *
              rw [hsum]
              have hx' : a n + w n * (σ + ℓ / w n) ∈ I :=
                hI n le_rfl _ (by positivity) (by
                  have : ℓ / w n ≤ t - σ := hq2
                  have : t ≤ c n := min_le_left _ _
                  linarith)
              have hy' : a k + w k * (r k - ℓ / w k) ∈ I :=
                hI k hkn.le _ (by linarith) (by linarith [(hr k hkn).2, div_nonneg hℓ0 hwk0.le])
              have e1 : w n * (σ + ℓ / w n) = w n * σ + ℓ := by field_simp
              have e2 : w k * (r k - ℓ / w k) = w k * r k - ℓ := by field_simp
              have h2 := two_point hh hx' hy'
                (x := a n + w n * σ) (y := a k + w k * r k) (by rw [e1, e2]; ring)
                (by rw [e1]; linarith) (by rw [e1]; linarith)
              linarith
            · by_cases hvk : v = k
              · subst hvk
                rcases min_choice (w v * r v) (w n * (t - σ)) with hm' | hm'
                · left
                  simp only [Function.update_self]
                  rw [← hℓ] at hm'
                  rw [hm']
                  field_simp
                  ring
                · right
                  rw [← hℓ] at hm'
                  rw [hm']
                  field_simp
                  ring
              · left
                rw [Function.update_of_ne hvk]
                exact hold v (by omega)
  obtain ⟨σ, r, hσ1, hσ2, hr, hrQ, hΦ, hinv⟩ := hP n le_rfl
  by_cases hσt : σ = t
  · refine ⟨r, hr, by rw [← hσt]; linarith, ?_⟩
    rw [← hσt]
    exact hΦ
  · have hzero : ∀ v < n, r v = 0 := fun v hv => (hinv v hv).resolve_right hσt
    refine ⟨fun _ => 0, fun v hv => ⟨le_rfl, (hs v hv.le).1.trans (hs v hv.le).2⟩, ?_, ?_⟩
    · simp only [sum_const_zero, sub_nonneg]
      exact min_le_right _ _
    · have hrr : ∑ v ∈ range n, h (a v + w v * r v) = ∑ v ∈ range n, h (a v + w v * 0) :=
        sum_congr rfl fun v hv => by rw [hzero v (mem_range.mp hv)]
      have hmono : h (a n + w n * σ) ≤ h (a n + w n * t) :=
        hm (hI n le_rfl σ (hsn0.trans hσ1) (hσ2.trans (min_le_left _ _)))
          (hI n le_rfl t (le_min hcn hQ) (min_le_left _ _))
          (by nlinarith [hw0 n le_rfl])
      rw [hrr] at hΦ
      linarith

/-- The bound of `ConvexOn.sum_le_sum_topFill`, with its hypotheses in the form of the induction. -/
private theorem sum_le_sum_topFill_aux {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h)
    (hm : MonotoneOn h I) {a w c : ℕ → ℝ} (n : ℕ) (ha : ∀ u v, u ≤ v → v < n → a u ≤ a v)
    (hw : ∀ u v, u ≤ v → v < n → w u ≤ w v) (hw0 : ∀ v < n, 0 ≤ w v)
    (hwc : ∀ u v, u ≤ v → v < n → w u * c u ≤ w v * c v)
    (hI : ∀ v < n, ∀ x, 0 ≤ x → x ≤ c v → a v + w v * x ∈ I)
    {Q : ℝ} (hQ : 0 ≤ Q) {s : ℕ → ℝ} (hs : ∀ v < n, 0 ≤ s v ∧ s v ≤ c v)
    (hsQ : ∑ v ∈ range n, s v ≤ Q) :
    ∑ v ∈ range n, h (a v + w v * s v) ≤ ∑ v ∈ range n, h (a v + w v * topFill c n Q v) := by
  induction n generalizing Q s with
  | zero => simp
  | succ n ih =>
      obtain ⟨r, hr, hrQ, hΦ⟩ := lift (n := n) hh hm (fun u hu => ha u n hu (by omega))
        (fun u hu => hw u n hu (by omega)) (fun v hv => hw0 v (by omega))
        (fun u hu => hwc u n hu (by omega)) (fun v hv => hI v (by omega)) hQ
        (fun v hv => hs v (by omega)) hsQ
      have hQ' : 0 ≤ Q - min (c n) Q := sub_nonneg.mpr (min_le_right _ _)
      have hih := ih (fun u v huv hv => ha u v huv (by omega))
        (fun u v huv hv => hw u v huv (by omega)) (fun v hv => hw0 v (by omega))
        (fun u v huv hv => hwc u v huv (by omega)) (fun v hv => hI v (by omega)) hQ' hr hrQ
      have htop : topFill c (n + 1) Q n = min (c n) Q := by simp [topFill]
      have hrest : ∑ v ∈ range n, h (a v + w v * topFill c (n + 1) Q v)
          = ∑ v ∈ range n, h (a v + w v * topFill c n (Q - min (c n) Q) v) :=
        sum_congr rfl fun v hv => by
          have : v ≠ n := by have := mem_range.mp hv; omega
          simp [topFill, this]
      rw [sum_range_succ (fun v => h (a v + w v * topFill c (n + 1) Q v)) n, htop, hrest]
      linarith

/-- For `p > 0`, the function `m ↦ -log (1 - m / p)` is convex on the reals below `p`. -/
private theorem convexOn_neg_log_one_sub {p : ℝ} (hp : 0 < p) :
    ConvexOn ℝ (Set.Iio p) fun m => -Real.log (1 - m / p) := by
  refine ⟨convex_Iio p, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : (0 : ℝ) < 1 - x / p := by
    have : x / p < 1 := (div_lt_one hp).mpr hx
    linarith
  have hy' : (0 : ℝ) < 1 - y / p := by
    have : y / p < 1 := (div_lt_one hp).mpr hy
    linarith
  have hcon := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr hx') (Set.mem_Ioi.mpr hy')
    ha hb hab
  have harg : a • (1 - x / p) + b • (1 - y / p) = 1 - (a • x + b • y) / p := by
    simp only [smul_eq_mul]
    field_simp
    linear_combination p * hab
  rw [harg] at hcon
  simp only [smul_eq_mul] at hcon ⊢
  linarith

/-- For `p > 0`, the function `m ↦ -log (1 - m / p)` is nondecreasing on the reals below `p`. -/
private theorem monotoneOn_neg_log_one_sub {p : ℝ} (hp : 0 < p) :
    MonotoneOn (fun m => -Real.log (1 - m / p)) (Set.Iio p) := by
  intro x _ y hy hxy
  have hy' : (0 : ℝ) < 1 - y / p := by
    have : y / p < 1 := (div_lt_one hp).mpr hy
    linarith
  have : 1 - y / p ≤ 1 - x / p := by
    have := div_le_div_of_nonneg_right hxy hp.le
    linarith
  simp only [neg_le_neg_iff]
  exact Real.log_le_log hy' this

/-- For `0 < p` and `x < p`, `p / (p - x) = exp (-log (1 - x / p))`. -/
private theorem div_sub_eq_exp {p x : ℝ} (hp : 0 < p) (hx : x < p) :
    p / (p - x) = Real.exp (-Real.log (1 - x / p)) := by
  have h1 : (0 : ℝ) < 1 - x / p := by
    have : x / p < 1 := (div_lt_one hp).mpr hx
    linarith
  rw [Real.exp_neg, Real.exp_log h1]
  field_simp

end TopFill.Internal

/-- For convex nondecreasing `h` and feasible `s`, top filling bounds `∑ h (a v + w v * s v)`. -/
theorem ConvexOn.sum_le_sum_topFill {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h)
    (hm : MonotoneOn h I) {a w c s : ℕ → ℝ} {n : ℕ} {Q : ℝ} (ha : MonotoneOn a (Set.Iio n))
    (hw : MonotoneOn w (Set.Iio n)) (hwc : MonotoneOn (fun v => w v * c v) (Set.Iio n))
    (hw0 : ∀ v < n, 0 ≤ w v) (haI : ∀ v < n, a v ∈ I) (hcI : ∀ v < n, a v + w v * c v ∈ I)
    (hs : ∀ v < n, 0 ≤ s v ∧ s v ≤ c v) (hsQ : ∑ v ∈ range n, s v ≤ Q) :
    ∑ v ∈ range n, h (a v + w v * s v) ≤ ∑ v ∈ range n, h (a v + w v * topFill c n Q v) := by
  have hI : ∀ v < n, ∀ x, 0 ≤ x → x ≤ c v → a v + w v * x ∈ I := fun v hv x hx0 hxc =>
    (convex_iff_ordConnected.mp hh.1).out (haI v hv) (hcI v hv)
      ⟨le_add_of_nonneg_right (mul_nonneg (hw0 v hv) hx0),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hxc (hw0 v hv))⟩
  have hQ : 0 ≤ Q := (sum_nonneg fun v hv => (hs v (mem_range.mp hv)).1).trans hsQ
  exact TopFill.Internal.sum_le_sum_topFill_aux hh hm n
    (fun u v huv hv => ha (huv.trans_lt hv) hv huv) (fun u v huv hv => hw (huv.trans_lt hv) hv huv)
    hw0 (fun u v huv hv => hwc (huv.trans_lt hv) hv huv) hI hQ hs hsQ

/-- For feasible `s` and loads below `p > 0`, top filling bounds `∏ p / (p - (a v + w v * s v))`. -/
theorem prod_div_sub_le_prod_div_sub_topFill {p : ℝ} (hp0 : 0 < p) {a w c s : ℕ → ℝ} {n : ℕ}
    {Q : ℝ} (ha : MonotoneOn a (Set.Iio n)) (hw : MonotoneOn w (Set.Iio n))
    (hwc : MonotoneOn (fun v => w v * c v) (Set.Iio n)) (hw0 : ∀ v < n, 0 ≤ w v)
    (hp : ∀ v < n, a v + w v * c v < p) (hs : ∀ v < n, 0 ≤ s v ∧ s v ≤ c v)
    (hsQ : ∑ v ∈ range n, s v ≤ Q) :
    ∏ v ∈ range n, p / (p - (a v + w v * s v))
      ≤ ∏ v ∈ range n, p / (p - (a v + w v * topFill c n Q v)) := by
  have hc0 : ∀ v < n, 0 ≤ c v := fun v hv => (hs v hv).1.trans (hs v hv).2
  have hQ : 0 ≤ Q := (sum_nonneg fun v hv => (hs v (mem_range.mp hv)).1).trans hsQ
  have hlt : ∀ v < n, ∀ x, 0 ≤ x → x ≤ c v → a v + w v * x < p := fun v hv x _ hxc =>
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxc (hw0 v hv))).trans_lt (hp v hv)
  have hmain := (TopFill.Internal.convexOn_neg_log_one_sub hp0).sum_le_sum_topFill
    (TopFill.Internal.monotoneOn_neg_log_one_sub hp0) ha hw hwc hw0
    (fun v hv => by simpa using hlt v hv 0 le_rfl (hc0 v hv)) hp hs hsQ
  rw [prod_congr rfl fun v hv => TopFill.Internal.div_sub_eq_exp hp0
      (hlt v (mem_range.mp hv) _ (hs v (mem_range.mp hv)).1 (hs v (mem_range.mp hv)).2),
    prod_congr rfl fun v hv => TopFill.Internal.div_sub_eq_exp hp0
      (hlt v (mem_range.mp hv) _ (topFill_nonneg hc0 hQ v) (topFill_le c (mem_range.mp hv) Q)),
    ← Real.exp_sum, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr hmain
