/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.NumberTheory.Real.GoldenRatio
public import MathlibExt.NumberTheory.ZeckendorfNewInformationZone
import Mathlib.Probability.Independence.Basic

/-!
# Counting values of the variation against the invariant measure

This file proves `zeckAdicVariation_count_le`, Lemma 26 of Yohan Hosten, *On the Variation of
the Sum of Digits in the Zeckendorf Representation: An Algorithm to Compute the Distribution and
Mixing Properties*, Journal of Integer Sequences 27 (2024), Article 24.3.2 (definitions read from
arXiv:2309.14285v2). For a `T`-invariant probability measure `ℙ` on `ℕ → Bool` with
`ℙ(𝕏ᶜ) = 0` (carried by the Zeckendorf-adic integers `𝕏`), and for all integers `r ≥ 1`,
`N ≥ 1`, `k ≥ 2` and `d, d' ∈ ℤ`, the proportion of `n < N` with `s(n + r) - s(n) = d` (and
`Δ_k^{(r)}(i(n)) = d'`) is at most `r φ³` times the `ℙ`-measure of `{Δ^{(r)} = d}` (and
`{Δ^{(r)} = d, Δ_k^{(r)} = d'}`).

The proof uses the invariance of `ℙ`, its normalisation `ℙ(univ) = 1` and `ℙ(𝕏ᶜ) = 0`, and
not the uniqueness or ergodicity of `ℙ`; the bound holds for every order `k`, so it does not use
`k ≥ 2`. Let `v_m` be the prefix value of order `m` and pick `m` with
`F_m ≤ N - 1 + r < F_{m+1}`; since `r ≥ 1`, `N - 1 + r ≥ 1` and so `m ≥ 2`.

* At a Zeckendorf-adic integer `x` inside a tower (`v_m(x) + 1 < F_{m+1}`, or
  `F_{m+1} ≤ v_m(x)` and `v_m(x) + 1 < F_{m+2}`) the odometer adds `1` to `v_m` and keeps the
  digits from index `m + 1` on. At the top of the large tower (`v_m + 1 = F_{m+1}`) it moves to
  the bottom of one of the towers (`v_m = 0` or `v_m = F_{m+1}`), and from the top of the small
  tower (`v_m + 1 = F_{m+2}`) to `v_m = 0`.
* Hence every Zeckendorf-adic orbit reaches the cylinder `{v_m = 0}` within `F_{m+2}` steps.
  Since `ℙ` is invariant, has total mass `1` and vanishes on `𝕏ᶜ`, this gives
  `1 ≤ (F_{m+2} + 1) ℙ(v_m = 0)`. For `n < F_{m+1}`, `T^n` maps the Zeckendorf-adic points of
  `{v_m = 0}` into `{v_m = n}`, so `ℙ(v_m = 0) ≤ ℙ(v_m = n)`.
* At a Zeckendorf-adic integer in `{v_m = n}` with `n + r < F_{m+1}`, adding `r` only changes
  digits below index `m + 1`, so every truncated variation equals its value at `i(n)`, and the
  variation equals `s(n + r) - s(n)`. The cylinders `{v_m = n}` for the counted `n` are disjoint
  and lie in the event up to the null set `𝕏ᶜ`.
* Finally `F_{m+2} + 1 ≤ φ³ F_m ≤ φ³ r N`, since `F_m ≤ N - 1 + r ≤ r N` for `r ≥ 1` and
  `N ≥ 1`.

## References

* Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
  An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
  (2024), Article 24.3.2, Lemma 26.
-/

namespace MetaMathlibExt

open MeasureTheory

namespace zeckAdicVariation_count_le

open Nat (fib zeckendorf)

/-- The index `k` is a stopping index of the odometer at `x`: `x_k = x_{k+1} = 0` with `k ≥ 2`. -/
private abbrev Stop (x : ℕ → Bool) (k : ℕ) : Prop := 2 ≤ k ∧ x k = false ∧ x (k + 1) = false

private theorem alt_of_not_stop {x : ℕ → Bool} {i : ℕ} (h2 : 2 ≤ i) (h : ¬Stop x i) :
    x i = true ∨ x (i + 1) = true := by
  by_contra hc
  simp only [not_or, Bool.not_eq_true] at hc
  exact h ⟨h2, hc.1, hc.2⟩

/-- Bounds on the prefix value of a Zeckendorf-adic integer `x`: the word $x_{m+1} \cdots x_2$
has value $v_m(x) < F_{m+2}$, and $v_m(x) < F_{m+1}$ when the digit $x_{m+1}$ is $0$. -/
public theorem prefixValue_bounds {x : ℕ → Bool} (hx : x ∈ zeckAdic) (m : ℕ) :
    zeckAdicPrefixValue m x < fib (m + 2) ∧
      (x (m + 1) = false → zeckAdicPrefixValue m x < fib (m + 1)) := by
  induction m with
  | zero => simp [zeckAdicPrefixValue_zero]
  | succ m ih =>
    have e : zeckAdicPrefixValue (m + 1) x = zeckAdicPrefixValue m x +
        if x (m + 2) = true then fib (m + 2) else 0 := zeckAdicPrefixValue_succ m x
    have hf : fib (m + 3) = fib (m + 1) + fib (m + 2) := Nat.fib_add_two
    have hmono : fib (m + 2) ≤ fib (m + 3) := Nat.fib_mono (by omega)
    change zeckAdicPrefixValue (m + 1) x < fib (m + 3) ∧
      (x (m + 2) = false → zeckAdicPrefixValue (m + 1) x < fib (m + 2))
    cases hd : x (m + 2)
    · simp only [hd, Bool.false_eq_true, ite_false, add_zero] at e
      exact ⟨by omega, fun _ => by omega⟩
    · have hd' : x (m + 1) = false := (hx.2.2 (m + 1)).resolve_right (by simp [hd])
      have := ih.2 hd'
      simp only [hd, ite_true] at e
      exact ⟨by omega, fun h => absurd h (by simp)⟩

/-- For a Zeckendorf-adic integer `x`, if $v_m(x) < F_{m+1}$, then the digit $x_{m+1}$ is $0$. -/
private theorem digit_eq_false {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h : zeckAdicPrefixValue m x < fib (m + 1)) : x (m + 1) = false := by
  cases m with
  | zero => exact hx.2.1
  | succ m =>
    have e : zeckAdicPrefixValue (m + 1) x = zeckAdicPrefixValue m x +
        if x (m + 2) = true then fib (m + 2) else 0 := zeckAdicPrefixValue_succ m x
    change x (m + 2) = false
    change zeckAdicPrefixValue (m + 1) x < fib (m + 2) at h
    cases hd : x (m + 2)
    · rfl
    · simp only [hd, ite_true] at e
      omega

/-- An alternating word below a zero has the largest value of its tower: for a Zeckendorf-adic
integer `x`, if $x_{q+2} = 0$ and $x_i = 1$ or $x_{i+1} = 1$ for every $2 \le i < q + 2$, then
$v_q(x) + 1 = F_{q+2}$. -/
private theorem prefixValue_add_one {x : ℕ → Bool} (hx : x ∈ zeckAdic) :
    ∀ q, x (q + 2) = false → (∀ i, 2 ≤ i → i < q + 2 → x i = true ∨ x (i + 1) = true) →
      zeckAdicPrefixValue q x + 1 = fib (q + 2)
  | 0, _, _ => by simp [zeckAdicPrefixValue_zero]
  | 1, h3, hi => by
    have h2 : x 2 = true := (hi 2 le_rfl (by omega)).resolve_right (by simp [h3])
    have e : zeckAdicPrefixValue 1 x = zeckAdicPrefixValue 0 x +
        if x 2 = true then fib 2 else 0 := zeckAdicPrefixValue_succ 0 x
    rw [e, zeckAdicPrefixValue_zero, h2]
    rfl
  | q + 2, h4, hi => by
    have h3 : x (q + 3) = true :=
      (hi (q + 3) (by omega) (by omega)).resolve_right (by
        rw [show q + 3 + 1 = q + 2 + 2 by omega, h4]
        simp)
    have h2 : x (q + 2) = false := (hx.2.2 (q + 2)).resolve_right (by simp [h3])
    have ih := prefixValue_add_one hx q h2 fun i hi1 hi2 => hi i hi1 (by omega)
    have e1 : zeckAdicPrefixValue (q + 2) x = zeckAdicPrefixValue (q + 1) x +
        if x (q + 3) = true then fib (q + 3) else 0 := zeckAdicPrefixValue_succ (q + 1) x
    have e0 : zeckAdicPrefixValue (q + 1) x = zeckAdicPrefixValue q x +
        if x (q + 2) = true then fib (q + 2) else 0 := zeckAdicPrefixValue_succ q x
    have hf : fib (q + 2 + 2) = fib (q + 2) + fib (q + 3) := Nat.fib_add_two
    simp only [h3, ite_true] at e1
    simp only [h2, Bool.false_eq_true, ite_false, add_zero] at e0
    rw [e1, e0, hf]
    omega

/-- The prefix value $v_m(y)$ vanishes when the digits $y_k$ with $k \le m + 1$ are $0$. -/
private theorem prefixValue_eq_zero {y : ℕ → Bool} {m : ℕ} (h : ∀ k ≤ m + 1, y k = false) :
    zeckAdicPrefixValue m y = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_Icc.1 hi).2]

/-- One step of the odometer at its least stopping index `p`. -/
private theorem odometer_apply_of_stop {x : ℕ → Bool} {p : ℕ} (hp : Stop x p)
    (hmin : ∀ i < p, ¬Stop x i) (k : ℕ) :
    zeckOdometer x k = if k < p then false else if k = p then true else x k := by
  apply Bool.eq_iff_iff.mpr
  rw [zeckOdometer_apply_eq_true_iff]
  rcases lt_trichotomy k p with hk | rfl | hk
  · simp only [ite_eq_left hk, Bool.false_eq_true, iff_false]
    rintro (⟨hs, _⟩ | ⟨_, i, hi, hs⟩)
    · exact hmin k hk hs
    · exact hmin i (hi.trans hk) hs
  · simp only [lt_irrefl, ite_false, ite_true, iff_true]
    exact Or.inl ⟨hp, hmin⟩
  · simp only [ite_eq_right (show ¬k < p by omega), ite_eq_right (show k ≠ p by omega)]
    constructor
    · rintro (⟨_, hm⟩ | ⟨h, _⟩)
      · exact absurd hp (hm p hk)
      · exact h
    · exact fun h => Or.inr ⟨h, p, hk, hp⟩

/-- Without a stopping index up to `K`, one step of the odometer clears the digits up to `K`. -/
private theorem odometer_apply_eq_false {x : ℕ → Bool} {K : ℕ} (h : ∀ i ≤ K, ¬Stop x i)
    {k : ℕ} (hk : k ≤ K) : zeckOdometer x k = false := by
  rw [← Bool.not_eq_true, zeckOdometer_apply_eq_true_iff]
  rintro (⟨hs, _⟩ | ⟨_, i, hi, hs⟩)
  · exact h k hk hs
  · exact h i (by omega) hs

/-- The odometer maps Zeckendorf-adic integers to Zeckendorf-adic integers. -/
public theorem odometer_mem {x : ℕ → Bool} (hx : x ∈ zeckAdic) : zeckOdometer x ∈ zeckAdic := by
  classical
  by_cases h : ∃ k, Stop x k
  · have hp := Nat.find_spec h
    have e := odometer_apply_of_stop hp fun i hi => Nat.find_min h hi
    have h2 := hp.1
    refine ⟨by rw [e, ite_eq_left (by omega)], by rw [e, ite_eq_left (by omega)], fun k => ?_⟩
    by_cases hk : k < Nat.find h
    · left
      rw [e, ite_eq_left hk]
    by_cases hk' : k = Nat.find h
    · right
      rw [e, ite_eq_right (by omega), ite_eq_right (by omega), hk']
      exact hp.2.2
    · rw [e, e, ite_eq_right hk, ite_eq_right hk', ite_eq_right (by omega), ite_eq_right (by omega)]
      exact hx.2.2 k
  · have h' : ∀ K, ∀ i ≤ K, ¬Stop x i := fun K i _ hi => h ⟨i, hi⟩
    exact ⟨odometer_apply_eq_false (h' 0) le_rfl, odometer_apply_eq_false (h' 1) le_rfl,
      fun k => Or.inl (odometer_apply_eq_false (h' k) le_rfl)⟩

/-- At a Zeckendorf-adic integer `x` whose least stopping index `p` satisfies `p ≤ m`, a step of
the odometer adds `1` to `v_m` and keeps the digits from index `m + 1` on. -/
private theorem step_of_stop {x : ℕ → Bool} (hx : x ∈ zeckAdic) {p m : ℕ} (hp : Stop x p)
    (hmin : ∀ i < p, ¬Stop x i) (hpm : p ≤ m) :
    (∀ k, m + 1 ≤ k → zeckOdometer x k = x k) ∧
      zeckAdicPrefixValue m (zeckOdometer x) = zeckAdicPrefixValue m x + 1 := by
  have e := odometer_apply_of_stop hp hmin
  refine ⟨fun k hk => by rw [e, ite_eq_right (by omega), ite_eq_right (by omega)], ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.1; omega⟩
  have halt := prefixValue_add_one hx q hp.2.1 fun i hi1 hi2 =>
    alt_of_not_stop hi1 (hmin i hi2)
  have h0 : zeckAdicPrefixValue q (zeckOdometer x) = 0 :=
    prefixValue_eq_zero fun k hk => by rw [e, ite_eq_left (by omega)]
  have base : zeckAdicPrefixValue (q + 1) (zeckOdometer x) =
      zeckAdicPrefixValue (q + 1) x + 1 := by
    have e1 : zeckAdicPrefixValue (q + 1) (zeckOdometer x) =
        zeckAdicPrefixValue q (zeckOdometer x) +
          if zeckOdometer x (q + 2) = true then fib (q + 2) else 0 :=
      zeckAdicPrefixValue_succ q _
    have e2 : zeckAdicPrefixValue (q + 1) x = zeckAdicPrefixValue q x +
        if x (q + 2) = true then fib (q + 2) else 0 := zeckAdicPrefixValue_succ q x
    rw [e (q + 2), ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl, h0] at e1
    simp only [hp.2.1, Bool.false_eq_true, ite_false, add_zero] at e2
    omega
  have key : ∀ j, zeckAdicPrefixValue (q + 1 + j) (zeckOdometer x) =
      zeckAdicPrefixValue (q + 1 + j) x + 1 := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      have e1 := zeckAdicPrefixValue_succ (q + 1 + j) (zeckOdometer x)
      have e2 := zeckAdicPrefixValue_succ (q + 1 + j) x
      rw [e (q + 1 + j + 2), ite_eq_right (show ¬q + 1 + j + 2 < q + 2 by omega),
        ite_eq_right (show q + 1 + j + 2 ≠ q + 2 by omega)] at e1
      rw [← add_assoc, e1, e2, ih]
      omega
  have := key (m - (q + 1))
  rwa [show q + 1 + (m - (q + 1)) = m by omega] at this

/-- For a Zeckendorf-adic integer `x` with `v_m(x) + 1 < F_{m+1}` (below the top of the large
tower of order `m`) there is a stopping index `p ≤ m`. -/
private theorem exists_stop {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h : zeckAdicPrefixValue m x + 1 < fib (m + 1)) : ∃ p ≤ m, Stop x p := by
  by_contra hc
  have hc' : ∀ p ≤ m, ¬Stop x p := fun p hp hs => hc ⟨p, hp, hs⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := by
    cases m with
    | zero => simp [zeckAdicPrefixValue_zero] at h
    | succ q => exact ⟨q, rfl⟩
  have hx1 : x (q + 2) = false := digit_eq_false hx (m := q + 1) (by omega)
  have halt := prefixValue_add_one hx q hx1 fun i hi1 hi2 =>
    alt_of_not_stop hi1 (hc' i (by omega))
  have e : zeckAdicPrefixValue (q + 1) x = zeckAdicPrefixValue q x +
      if x (q + 2) = true then fib (q + 2) else 0 := zeckAdicPrefixValue_succ q x
  simp only [hx1, Bool.false_eq_true, ite_false, add_zero] at e
  change zeckAdicPrefixValue (q + 1) x + 1 < fib (q + 2) at h
  omega

/-- At a Zeckendorf-adic integer `x` inside one of the two towers of order `m`
(`v_m(x) + 1 < F_{m+1}`, or `F_{m+1} ≤ v_m(x)` and `v_m(x) + 1 < F_{m+2}`), a step of the
odometer gives a Zeckendorf-adic integer, adds `1` to `v_m` and keeps the digits from index
`m + 1` on. -/
private theorem step {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h : zeckAdicPrefixValue m x + 1 < fib (m + 1) ∨
      (fib (m + 1) ≤ zeckAdicPrefixValue m x ∧ zeckAdicPrefixValue m x + 1 < fib (m + 2))) :
    zeckOdometer x ∈ zeckAdic ∧ (∀ k, m + 1 ≤ k → zeckOdometer x k = x k) ∧
      zeckAdicPrefixValue m (zeckOdometer x) = zeckAdicPrefixValue m x + 1 := by
  classical
  obtain ⟨p, hpm, hp⟩ : ∃ p ≤ m, Stop x p := by
    rcases h with h | ⟨h1, h2⟩
    · exact exists_stop hx h
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        cases m with
        | zero => simp [zeckAdicPrefixValue_zero] at h1
        | succ m' => exact ⟨m', rfl⟩
      have hd : x (m' + 2) = true := by
        by_contra hc
        have := (prefixValue_bounds hx (m' + 1)).2 (by simpa using hc)
        omega
      have e : zeckAdicPrefixValue (m' + 1) x = zeckAdicPrefixValue m' x +
          if x (m' + 2) = true then fib (m' + 2) else 0 := zeckAdicPrefixValue_succ m' x
      simp only [hd, ite_true] at e
      have hf : fib (m' + 1 + 2) = fib (m' + 1) + fib (m' + 2) := Nat.fib_add_two
      obtain ⟨p, hp1, hp2⟩ := exists_stop hx (m := m') (by omega)
      exact ⟨p, by omega, hp2⟩
  have hex : ∃ p, Stop x p := ⟨p, hp⟩
  exact ⟨odometer_mem hx, step_of_stop hx (Nat.find_spec hex)
    (fun i hi => Nat.find_min hex hi) ((Nat.find_min' hex hp).trans hpm)⟩

/-- Climbing a tower of order `m`: for a Zeckendorf-adic integer `x`, if `v_m(x) + r < F_{m+1}`,
or `F_{m+1} ≤ v_m(x)` and `v_m(x) + r < F_{m+2}`, then `T^r x` is Zeckendorf-adic, `T^r` adds `r`
to `v_m` and keeps the digits from index `m + 1` on. -/
public theorem climb {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ} :
    ∀ r, (zeckAdicPrefixValue m x + r < fib (m + 1) ∨
      (fib (m + 1) ≤ zeckAdicPrefixValue m x ∧ zeckAdicPrefixValue m x + r < fib (m + 2))) →
      zeckOdometer^[r] x ∈ zeckAdic ∧ (∀ k, m + 1 ≤ k → zeckOdometer^[r] x k = x k) ∧
        zeckAdicPrefixValue m (zeckOdometer^[r] x) = zeckAdicPrefixValue m x + r
  | 0, _ => ⟨hx, fun _ _ => rfl, rfl⟩
  | r + 1, h => by
    obtain ⟨hy, hk, hv⟩ := climb hx (m := m) r (by omega)
    obtain ⟨hy', hk', hv'⟩ := step hy (m := m) (by rw [hv]; omega)
    rw [Function.iterate_succ_apply']
    exact ⟨hy', fun k hkk => (hk' k hkk).trans (hk k hkk), by rw [hv', hv]; omega⟩

/-- For a Zeckendorf-adic integer `x` at the top of the large tower of order `m`
(`v_m(x) + 1 = F_{m+1}`), the odometer moves to the bottom of one of the two towers
(`v_m = 0` or `v_m = F_{m+1}`). -/
private theorem wrap_large {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h : zeckAdicPrefixValue m x + 1 = fib (m + 1)) :
    zeckAdicPrefixValue m (zeckOdometer x) = 0 ∨
      zeckAdicPrefixValue m (zeckOdometer x) = fib (m + 1) := by
  classical
  have hd : x (m + 1) = false := digit_eq_false hx (by omega)
  have hns : ∀ p ≤ m, ¬Stop x p := by
    intro p hpm hp
    have hex : ∃ p, Stop x p := ⟨p, hp⟩
    obtain ⟨hk, hv⟩ := step_of_stop hx (Nat.find_spec hex) (fun i hi => Nat.find_min hex hi)
      ((Nat.find_min' hex hp).trans hpm)
    have := (prefixValue_bounds (odometer_mem hx) m).2 (by rw [hk (m + 1) le_rfl, hd])
    omega
  by_cases hs : Stop x (m + 1)
  · right
    have e := odometer_apply_of_stop hs fun i hi => hns i (by omega)
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by have := hs.1; omega⟩
    have e1 : zeckAdicPrefixValue (m' + 1) (zeckOdometer x) =
        zeckAdicPrefixValue m' (zeckOdometer x) +
          if zeckOdometer x (m' + 2) = true then fib (m' + 2) else 0 :=
      zeckAdicPrefixValue_succ m' _
    have h0 : zeckAdicPrefixValue m' (zeckOdometer x) = 0 :=
      prefixValue_eq_zero fun k hk => by rw [e, ite_eq_left (by omega)]
    rw [e (m' + 2), ite_eq_right (show ¬m' + 2 < m' + 1 + 1 by omega),
      ite_eq_left (show m' + 2 = m' + 1 + 1 from rfl), ite_eq_left rfl, h0, zero_add] at e1
    exact e1
  · left
    refine prefixValue_eq_zero fun k hk => odometer_apply_eq_false (K := m + 1) ?_ hk
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
    · exact hns i (by omega)
    · rwa [show i = m + 1 by omega]

/-- For a Zeckendorf-adic integer `x` at the top of the small tower of order `m`
(`F_{m+1} ≤ v_m(x)` and `v_m(x) + 1 = F_{m+2}`), the odometer moves to the bottom of the large
tower (`v_m = 0`). -/
private theorem wrap_small {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h1 : fib (m + 1) ≤ zeckAdicPrefixValue m x)
    (h : zeckAdicPrefixValue m x + 1 = fib (m + 2)) :
    zeckAdicPrefixValue m (zeckOdometer x) = 0 := by
  classical
  have hd : x (m + 1) = true := by
    by_contra hc
    have := (prefixValue_bounds hx m).2 (by simpa using hc)
    omega
  have hns : ∀ p ≤ m, ¬Stop x p := by
    intro p hpm hp
    have hex : ∃ p, Stop x p := ⟨p, hp⟩
    obtain ⟨-, hv⟩ := step_of_stop hx (Nat.find_spec hex) (fun i hi => Nat.find_min hex hi)
      ((Nat.find_min' hex hp).trans hpm)
    have := (prefixValue_bounds (odometer_mem hx) m).1
    omega
  refine prefixValue_eq_zero fun k hk => odometer_apply_eq_false (K := m + 1) ?_ hk
  intro i hi hs
  rcases Nat.lt_or_ge i (m + 1) with hi' | hi'
  · exact hns i (by omega) hs
  · rw [show i = m + 1 by omega] at hs
    simp [hs.2.1] at hd

/-- For a Zeckendorf-adic integer `x` in the small tower of order `m` (`F_{m+1} ≤ v_m(x)`), the
orbit of `x` reaches `{v_m = 0}` within `F_m` steps. -/
private theorem hit_small {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m : ℕ}
    (h : fib (m + 1) ≤ zeckAdicPrefixValue m x) :
    ∃ j ≤ fib m, zeckAdicPrefixValue m (zeckOdometer^[j] x) = 0 := by
  have hlt := (prefixValue_bounds hx m).1
  have hf : fib (m + 2) = fib m + fib (m + 1) := Nat.fib_add_two
  obtain ⟨hy, -, hv⟩ := climb hx (m := m) (fib (m + 2) - 1 - zeckAdicPrefixValue m x)
    (Or.inr ⟨h, by omega⟩)
  refine ⟨fib (m + 2) - 1 - zeckAdicPrefixValue m x + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  exact wrap_small hy (by rw [hv]; omega) (by rw [hv]; omega)

/-- Every Zeckendorf-adic orbit reaches `{v_m = 0}` within `F_{m+2}` steps. -/
private theorem hit {x : ℕ → Bool} (hx : x ∈ zeckAdic) (m : ℕ) :
    ∃ j ≤ fib (m + 2), zeckAdicPrefixValue m (zeckOdometer^[j] x) = 0 := by
  have hf : fib (m + 2) = fib m + fib (m + 1) := Nat.fib_add_two
  by_cases h : fib (m + 1) ≤ zeckAdicPrefixValue m x
  · obtain ⟨j, hj, hv⟩ := hit_small hx h
    exact ⟨j, by omega, hv⟩
  · rw [not_le] at h
    obtain ⟨hy, -, hv⟩ :=
      climb hx (m := m) (fib (m + 1) - 1 - zeckAdicPrefixValue m x) (Or.inl (by omega))
    rcases wrap_large hy (by rw [hv]; omega) with h0 | h1
    · refine ⟨fib (m + 1) - 1 - zeckAdicPrefixValue m x + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply']
      exact h0
    · obtain ⟨j, hj, hv'⟩ := hit_small (odometer_mem hy) h1.ge
      refine ⟨j + (fib (m + 1) - 1 - zeckAdicPrefixValue m x + 1), by omega, ?_⟩
      rw [Function.iterate_add_apply, Function.iterate_succ_apply']
      exact hv'

/-- Two Zeckendorf-adic integers `x` and `y` with equal prefix values of order `m` have equal
digits $x_i = y_i$ for $2 \le i \le m + 1$. -/
public theorem digits_eq {x y : ℕ → Bool} (hx : x ∈ zeckAdic) (hy : y ∈ zeckAdic) :
    ∀ m, zeckAdicPrefixValue m x = zeckAdicPrefixValue m y →
      ∀ i, 2 ≤ i → i ≤ m + 1 → x i = y i
  | 0, _, i, h2, h1 => absurd h1 (by omega)
  | m + 1, h, i, h2, h1 => by
    have ex : zeckAdicPrefixValue (m + 1) x = zeckAdicPrefixValue m x +
        if x (m + 2) = true then fib (m + 2) else 0 := zeckAdicPrefixValue_succ m x
    have ey : zeckAdicPrefixValue (m + 1) y = zeckAdicPrefixValue m y +
        if y (m + 2) = true then fib (m + 2) else 0 := zeckAdicPrefixValue_succ m y
    have lx := (prefixValue_bounds hx m).1
    have ly := (prefixValue_bounds hy m).1
    have hd : x (m + 2) = y (m + 2) := by
      cases hxd : x (m + 2) <;> cases hyd : y (m + 2) <;>
        simp only [hxd, hyd, ite_true, Bool.false_eq_true, ite_false, add_zero] at ex ey <;>
        first | rfl | omega
    have hv : zeckAdicPrefixValue m x = zeckAdicPrefixValue m y := by
      rw [hd] at ex
      omega
    rcases Nat.lt_or_ge i (m + 2) with hi | hi
    · exact digits_eq hx hy m hv i h2 (by omega)
    · rw [show i = m + 2 by omega]
      exact hd

/-- For `n < F_{m+1}` the digit sequence `i(n)` is Zeckendorf-adic, vanishes from index `m + 1`
on, and has prefix value `n` of order `m`. -/
public theorem ofNat_facts {n m : ℕ} (hn : n < fib (m + 1)) :
    zeckAdicOfNat n ∈ zeckAdic ∧ (∀ k, m + 1 ≤ k → zeckAdicOfNat n k = false) ∧
      zeckAdicPrefixValue m (zeckAdicOfNat n) = n := by
  have h0 : zeckAdicOfNat 0 = fun _ => false := by
    funext k
    simp [zeckAdicOfNat]
  have hmem : zeckAdicOfNat 0 ∈ zeckAdic := by
    rw [h0]
    simp [zeckAdic]
  have hv0 : zeckAdicPrefixValue m (zeckAdicOfNat 0) = 0 :=
    prefixValue_eq_zero fun k _ => by rw [h0]
  obtain ⟨h1, h2, h3⟩ := climb hmem (m := m) n (Or.inl (by omega))
  rw [zeckOdometer_iterate_zeckAdicOfNat, zero_add] at h1 h2 h3
  exact ⟨h1, fun k hk => by rw [h2 k hk, h0], by rw [h3, hv0, zero_add]⟩

/-- On a cylinder `{v_m = n}` with `n + r < F_{m+1}`, every truncated variation of a
Zeckendorf-adic integer equals its value at `i(n)`. -/
private theorem truncVariation_eq {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m n r : ℕ}
    (hv : zeckAdicPrefixValue m x = n) (hnr : n + r < fib (m + 1)) (k : ℕ) :
    zeckAdicTruncVariation r k x = zeckAdicTruncVariation r k (zeckAdicOfNat n) := by
  obtain ⟨hy, hyk, hyv⟩ := climb hx (m := m) r (Or.inl (by omega))
  obtain ⟨hn, hnk, hnv⟩ := ofNat_facts (n := n) (m := m) (by omega)
  obtain ⟨hnr', hnrk, hnrv⟩ := ofNat_facts (n := n + r) (m := m) hnr
  have hd : ∀ i, 2 ≤ i → ((zeckOdometer^[r] x i).toNat : ℤ) - (x i).toNat =
      ((zeckAdicOfNat (n + r) i).toNat : ℤ) - (zeckAdicOfNat n i).toNat := by
    intro i hi
    rcases Nat.lt_or_ge i (m + 1) with h | h
    · rw [digits_eq hy hnr' m (by rw [hyv, hnrv, hv]) i hi (by omega),
        digits_eq hx hn m (by rw [hv, hnv]) i hi (by omega)]
    · simp [hyk i h, hnk i h, hnrk i h]
  simp only [zeckAdicTruncVariation, zeckOdometer_iterate_zeckAdicOfNat]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi => hd i (Finset.mem_Icc.1 hi).1

/-- **Digit-sum variation within a tower.** If a Zeckendorf-adic integer $x$ has prefix value
$v_m(x) = n$ and $n + r < F_{m+1}$, its variation under addition of $r$ is $s(n+r)-s(n)$,
where $s$ counts the terms of a natural number's Zeckendorf representation. -/
public theorem variation_eq {x : ℕ → Bool} (hx : x ∈ zeckAdic) {m n r : ℕ}
    (hv : zeckAdicPrefixValue m x = n) (hnr : n + r < fib (m + 1)) :
    zeckAdicVariation r x = ((zeckendorf (n + r)).length : ℤ) - (zeckendorf n).length := by
  classical
  apply zeckAdicVariation_eq_of_eventually
  rw [Filter.eventually_atTop]
  refine ⟨n + r + 1, fun k hk => ?_⟩
  have hf : k ≤ fib (k + 1) := by have := Nat.le_fib_add_one (k + 1); omega
  -- For `v < F_{k+1}`, the digits `2, …, k` of `i(v)` count the terms of the Zeckendorf
  -- representation of `v`: these terms are distinct and are digits `1` of `i(v)`, which lie in
  -- `[2, k]` since `i(v)` is Zeckendorf-adic and vanishes from index `k + 1` on.
  have hsum : ∀ v, v < fib (k + 1) →
      ∑ i ∈ Finset.Icc 2 k, ((zeckAdicOfNat v i).toNat : ℤ) = (zeckendorf v).length := by
    intro v hvk
    obtain ⟨hX, hhi, -⟩ := ofNat_facts (m := k) hvk
    have hnd : (zeckendorf v).Nodup :=
      ((((Nat.isZeckendorfRep_zeckendorf v).imp fun a b (h : b + 2 ≤ a) =>
        (show a > b by omega)).pairwise).sublist (List.sublist_append_left _ _)).nodup
    have hsub : (zeckendorf v).toFinset ⊆ Finset.Icc 2 k := fun i hi => by
      have hd : zeckAdicOfNat v i = true := by simpa [zeckAdicOfNat] using hi
      refine Finset.mem_Icc.2 ⟨?_, ?_⟩
      · by_contra h
        interval_cases i
        · simp [hX.1] at hd
        · simp [hX.2.1] at hd
      · by_contra h
        simp [hhi i (by omega)] at hd
    have hc : ∀ i ∈ Finset.Icc 2 k, ((zeckAdicOfNat v i).toNat : ℤ) =
        if i ∈ (zeckendorf v).toFinset then 1 else 0 := fun i _ => by
      by_cases h : i ∈ zeckendorf v <;> simp [zeckAdicOfNat, h]
    rw [Finset.sum_congr rfl hc, ← Finset.natCast_card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hsub, List.toFinset_card_of_nodup hnd]
  rw [truncVariation_eq hx hv hnr, zeckAdicTruncVariation, zeckOdometer_iterate_zeckAdicOfNat,
    hsum _ (show n + r < fib (k + 1) by omega), hsum _ (by omega)]

/-- The cylinders `{v_m = n}` are measurable. -/
public theorem measurableSet_prefixValue (m n : ℕ) :
    MeasurableSet {x : ℕ → Bool | zeckAdicPrefixValue m x = n} := by
  have hmeas : Measurable fun x : ℕ → Bool => zeckAdicPrefixValue m x := by
    unfold zeckAdicPrefixValue
    exact Finset.measurable_sum _ fun i _ =>
      (Measurable.of_discrete (f := fun b : Bool => if b = true then fib i else 0)).comp
        (measurable_pi_apply i)
  exact measurableSet_eq_fun hmeas measurable_const

/-- $F_{m+2} + 1 \le \varphi^3 F_m$ for $m \ge 1$. -/
private theorem fib_add_two_add_one_le {m : ℕ} (hm : 1 ≤ m) :
    ((fib (m + 2) + 1 : ℕ) : ℝ) ≤ Real.goldenRatio ^ 3 * fib m := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have h1 : fib (m' + 3) = fib (m' + 1) + fib (m' + 2) := Nat.fib_add_two
  have h2 : fib (m' + 2) = fib m' + fib (m' + 1) := Nat.fib_add_two
  have h3 : fib m' ≤ fib (m' + 1) := Nat.fib_mono (by omega)
  have h4 : 0 < fib (m' + 1) := Nat.fib_pos.2 (by omega)
  have hn : fib (m' + 1 + 2) + 1 ≤ 4 * fib (m' + 1) := by
    change fib (m' + 3) + 1 ≤ _
    omega
  have hφ : (4 : ℝ) ≤ Real.goldenRatio ^ 3 := by
    have hsq := Real.goldenRatio_sq
    have hpos := Real.one_lt_goldenRatio
    nlinarith
  calc ((fib (m' + 1 + 2) + 1 : ℕ) : ℝ) ≤ ((4 * fib (m' + 1) : ℕ) : ℝ) := by exact_mod_cast hn
    _ = 4 * fib (m' + 1) := by push_cast; ring
    _ ≤ Real.goldenRatio ^ 3 * fib (m' + 1) := by gcongr

end zeckAdicVariation_count_le

open Nat (fib) in
open zeckAdicVariation_count_le in
/-- **Counting values of the variation against the invariant measure.** Let $\mathbb{X}$ be the
set of Zeckendorf-adic integers, $T$ the Zeckendorf odometer, and $\mathbb{P}$ a $T$-invariant
probability measure on binary sequences with $\mathbb{P}(\mathbb{X}^c) = 0$. Let $s(n)$ be the
number of terms in the Zeckendorf representation of $n \in \mathbb{N}$, let $\iota(n)$ be the
Zeckendorf digit sequence of $n$, let $\Delta^{(r)}$ and $\Delta_k^{(r)}$ be the variation and the
truncated variation on binary sequences, and let $\varphi$ be the golden ratio. Then for all
integers $r \ge 1$, $N \ge 1$, $k \in \mathbb{N}$, and $d, d' \in \mathbb{Z}$,
$$\frac{1}{N}\,\#\{n < N : s(n + r) - s(n) = d,\ \Delta_k^{(r)}(\iota(n)) = d'\}
\le r\varphi^3\,\mathbb{P}(\Delta^{(r)} = d,\ \Delta_k^{(r)} = d')$$
and
$$\frac{1}{N}\,\#\{n < N : s(n + r) - s(n) = d\} \le r\varphi^3\,\mathbb{P}(\Delta^{(r)} = d).$$

Hosten (Lemma 26) states $k \ge 2$; the bound for every natural number $k$ is derived here.

Source: Yohan Hosten, *On the Variation of the Sum of Digits in the Zeckendorf Representation:
An Algorithm to Compute the Distribution and Mixing Properties*, Journal of Integer Sequences 27
(2024), Article 24.3.2, Lemma 26 (`jis-2024-24.3.2-lem-26`). -/
public theorem zeckAdicVariation_count_le (μ : Measure (ℕ → Bool))
    [IsProbabilityMeasure μ] (hX : μ zeckAdicᶜ = 0) (hT : MeasurePreserving zeckOdometer μ μ)
    {r N k : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) (d d' : ℤ) :
    ((({n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d ∧
          zeckAdicTruncVariation r k (zeckAdicOfNat n) = d'}.card : ℕ) : ℝ) / N ≤
        r * Real.goldenRatio ^ 3 *
          (μ {x | zeckAdicVariation r x = d ∧ zeckAdicTruncVariation r k x = d'}).toReal) ∧
      ((({n ∈ Finset.range N |
        ((Nat.zeckendorf (n + r)).length : ℤ) - (Nat.zeckendorf n).length = d}.card : ℕ) : ℝ) /
          N ≤ r * Real.goldenRatio ^ 3 * (μ {x | zeckAdicVariation r x = d}).toReal) := by
  classical
  -- The order `m` with `F_m ≤ N - 1 + r < F_{m+1}`.
  set m := Nat.greatestFib (N - 1 + r)
  have hm1 : fib m ≤ N - 1 + r := Nat.fib_greatestFib_le _
  have hm2 : N - 1 + r < fib (m + 1) := Nat.lt_fib_greatestFib_add_one _
  have hm3 : 2 ≤ m := Nat.le_greatestFib.2 (by change 1 ≤ N - 1 + r; omega)
  set A : ℕ → Set (ℕ → Bool) := fun n => {x | zeckAdicPrefixValue m x = n}
  have hA : ∀ n, MeasurableSet (A n) := measurableSet_prefixValue m
  -- Every orbit reaches `A 0` within `F_{m+2}` steps.
  have hA0 : 1 ≤ ((fib (m + 2) + 1 : ℕ) : ENNReal) * μ (A 0) := by
    have hcover : (Set.univ : Set (ℕ → Bool)) ⊆
        (⋃ j ∈ Finset.range (fib (m + 2) + 1), zeckOdometer^[j] ⁻¹' A 0) ∪ zeckAdicᶜ := by
      intro x _
      by_cases hx : x ∈ zeckAdic
      · obtain ⟨j, hj, hv⟩ := hit hx m
        exact Or.inl (Set.mem_biUnion (Finset.mem_range.2 (by omega)) hv)
      · exact Or.inr hx
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ ((⋃ j ∈ Finset.range (fib (m + 2) + 1), zeckOdometer^[j] ⁻¹' A 0) ∪ zeckAdicᶜ) :=
        measure_mono hcover
      _ ≤ μ (⋃ j ∈ Finset.range (fib (m + 2) + 1), zeckOdometer^[j] ⁻¹' A 0) + μ zeckAdicᶜ :=
        measure_union_le _ _
      _ ≤ ∑ j ∈ Finset.range (fib (m + 2) + 1), μ (zeckOdometer^[j] ⁻¹' A 0) := by
        rw [hX, add_zero]
        exact measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ Finset.range (fib (m + 2) + 1), μ (A 0) :=
        Finset.sum_congr rfl fun j _ => (hT.iterate j).measure_preimage (hA 0).nullMeasurableSet
      _ = ((fib (m + 2) + 1 : ℕ) : ENNReal) * μ (A 0) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- The cylinders `A n` with `n < F_{m+1}` have at least the measure of `A 0`.
  have hAn : ∀ n < fib (m + 1), μ (A 0) ≤ μ (A n) := by
    intro n hn
    have hsub : A 0 ⊆ zeckOdometer^[n] ⁻¹' A n ∪ zeckAdicᶜ := by
      intro x hx0
      by_cases hx : x ∈ zeckAdic
      · left
        obtain ⟨-, -, hv⟩ := climb hx (m := m) n (Or.inl (by rw [hx0]; omega))
        change zeckAdicPrefixValue m (zeckOdometer^[n] x) = n
        rw [hv, hx0, zero_add]
      · exact Or.inr hx
    calc μ (A 0) ≤ μ (zeckOdometer^[n] ⁻¹' A n ∪ zeckAdicᶜ) := measure_mono hsub
      _ ≤ μ (zeckOdometer^[n] ⁻¹' A n) + μ zeckAdicᶜ := measure_union_le _ _
      _ = μ (A n) := by
        rw [hX, add_zero, (hT.iterate n).measure_preimage (hA n).nullMeasurableSet]
  -- The counting bound for any family of cylinders contained in an event.
  have key : ∀ (P : ℕ → Prop) [DecidablePred P] (E : Set (ℕ → Bool)),
      (∀ n < N, P n → ∀ x ∈ zeckAdic, zeckAdicPrefixValue m x = n → x ∈ E) →
      ((({n ∈ Finset.range N | P n}.card : ℕ) : ℝ) / N ≤
        r * Real.goldenRatio ^ 3 * (μ E).toReal) := by
    intro P _ E hE
    set S := {n ∈ Finset.range N | P n}
    have hSlt : ∀ n ∈ S, n < N ∧ P n := fun n hn => by
      simpa [S, Finset.mem_filter, Finset.mem_range] using hn
    have hdisj : (S : Set ℕ).PairwiseDisjoint A := by
      intro a _ b _ hab
      refine Set.disjoint_left.2 fun x hxa hxb => hab ?_
      change zeckAdicPrefixValue m x = a at hxa
      change zeckAdicPrefixValue m x = b at hxb
      rw [← hxa, ← hxb]
    have hunion : (⋃ n ∈ S, A n) ⊆ E ∪ zeckAdicᶜ := by
      intro x hx
      obtain ⟨n, hnS, hxn⟩ := Set.mem_iUnion₂.1 hx
      by_cases hxX : x ∈ zeckAdic
      · exact Or.inl (hE n (hSlt n hnS).1 (hSlt n hnS).2 x hxX hxn)
      · exact Or.inr hxX
    have hcard : (S.card : ENNReal) * μ (A 0) ≤ μ E := by
      calc (S.card : ENNReal) * μ (A 0) = ∑ _n ∈ S, μ (A 0) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ S, μ (A n) :=
            Finset.sum_le_sum fun n hn => hAn n (by have := (hSlt n hn).1; omega)
        _ = μ (⋃ n ∈ S, A n) := (measure_biUnion_finset hdisj fun n _ => hA n).symm
        _ ≤ μ (E ∪ zeckAdicᶜ) := measure_mono hunion
        _ ≤ μ E + μ zeckAdicᶜ := measure_union_le _ _
        _ = μ E := by rw [hX, add_zero]
    have hle : (S.card : ENNReal) ≤ ((fib (m + 2) + 1 : ℕ) : ENNReal) * μ E := by
      calc (S.card : ENNReal) = S.card * 1 := (mul_one _).symm
        _ ≤ S.card * (((fib (m + 2) + 1 : ℕ) : ENNReal) * μ (A 0)) := by gcongr
        _ = ((fib (m + 2) + 1 : ℕ) : ENNReal) * (S.card * μ (A 0)) := by ring
        _ ≤ ((fib (m + 2) + 1 : ℕ) : ENNReal) * μ E := by gcongr
    have hreal : (S.card : ℝ) ≤ ((fib (m + 2) + 1 : ℕ) : ℝ) * (μ E).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (measure_ne_top μ E)) hle
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using this
    have hfib := fib_add_two_add_one_le (m := m) (by omega)
    have hNr : ((fib m : ℕ) : ℝ) ≤ r * N := by
      have : fib m ≤ r * N := by
        obtain ⟨a, rfl⟩ : ∃ a, N = a + 1 := ⟨N - 1, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, r = b + 1 := ⟨r - 1, by omega⟩
        have : a + 1 - 1 + (b + 1) ≤ (b + 1) * (a + 1) := by
          rw [Nat.add_sub_cancel]
          nlinarith
        omega
      exact_mod_cast this
    have ht : 0 ≤ (μ E).toReal := ENNReal.toReal_nonneg
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hφ : 0 ≤ Real.goldenRatio ^ 3 := by positivity
    rw [div_le_iff₀ hNpos]
    calc (S.card : ℝ) ≤ ((fib (m + 2) + 1 : ℕ) : ℝ) * (μ E).toReal := hreal
      _ ≤ Real.goldenRatio ^ 3 * fib m * (μ E).toReal := by gcongr
      _ ≤ Real.goldenRatio ^ 3 * (r * N) * (μ E).toReal := by gcongr
      _ = r * Real.goldenRatio ^ 3 * (μ E).toReal * N := by ring
  have hcyl : ∀ n < N, ∀ x ∈ zeckAdic, zeckAdicPrefixValue m x = n →
      n + r < fib (m + 1) := fun n hn _ _ _ => by omega
  refine ⟨key _ _ fun n hn hP x hx hv => ?_, key _ _ fun n hn hP x hx hv => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [variation_eq hx hv (hcyl n hn x hx hv)]
      exact hP.1
    · rw [truncVariation_eq hx hv (hcyl n hn x hx hv)]
      exact hP.2
  · change zeckAdicVariation r x = d
    rw [variation_eq hx hv (hcyl n hn x hx hv)]
    exact hP

/-- **Measurability of the variation.** For every $r \in \mathbb{N}$, the variation
$\Delta^{(r)} : \{0,1\}^{\mathbb{N}} \to \mathbb{Z}$ of the Zeckendorf sum of digits is measurable
for the product $\sigma$-algebra on the space $\{0,1\}^{\mathbb{N}}$ of binary sequences. -/
public theorem measurable_zeckAdicVariation (r : ℕ) : Measurable (zeckAdicVariation r) := by
  have hT : Measurable zeckOdometer := measurable_pi_iff.mpr fun k => measurable_to_bool <| by
    simp only [Set.preimage, Set.mem_singleton_iff, zeckOdometer_apply_eq_true_iff]
    measurability
  let S (d : ℤ) := {x : ℕ → Bool | ∀ᶠ k in Filter.atTop, zeckAdicTruncVariation r k x = d}
  have hm (d : ℤ) : MeasurableSet (S d) := by
    have hTr := hT.iterate r
    simp only [S, Filter.eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
    refine .iUnion fun _ => .iInter fun k => .iInter fun _ =>
      measurableSet_eq_fun ?_ measurable_const
    unfold zeckAdicTruncVariation
    measurability
  refine measurable_to_countable' fun d => ?_
  have he : zeckAdicVariation r ⁻¹' {d} = S d ∪ ({x | 0 = d} ∩ (⋃ z, S z)ᶜ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    by_cases ht : ∃ z, x ∈ S z
    · obtain ⟨z, hz⟩ := ht
      rw [zeckAdicVariation_eq_of_eventually hz]
      exact ⟨fun e => Or.inl (e ▸ hz), fun h => h.elim (fun hd =>
        (zeckAdicVariation_eq_of_eventually hz).symm.trans
          (zeckAdicVariation_eq_of_eventually hd)) (fun h => (h.2 ⟨z, hz⟩).elim)⟩
    · have hz : zeckAdicVariation r x = 0 := dite_eq_right ht
      rw [hz]
      exact ⟨fun e => Or.inr ⟨e, ht⟩, fun h => h.elim (fun h => (ht ⟨d, h⟩).elim) And.left⟩
  rw [he]
  exact (hm d).union ((measurableSet_eq_fun measurable_const measurable_const).inter
    (MeasurableSet.iUnion hm).compl)

end MetaMathlibExt
