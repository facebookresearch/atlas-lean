/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.GetD
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterLinearDies
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterSevenCycle
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterSixteenCycleOne
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterSixteenCycleTwo
public import MathlibExt.NumberTheory.Recurrences.ThreeTermHofstadterTwoCycle
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Length of the padded three-term Hofstadter-like sequence from `1, …, N`

This module proves `MetaMathlibExt.threeTermHofstadter_padded_linear_endsAfter`: for
`N ≥ t`, the padded sequence with initial conditions `1, …, N` ends after exactly `2N + e`
terms, where `t` and `e` depend on `N % 7`.

Write `N = 7m + ρ`. Every term after the initial conditions that the argument needs is
affine in `m`: the first `69` new terms, the imported period-seven block up to index
`2N - 2`, and the final `e + 2` terms. The proof runs the recurrence on pairs `(a, b)`
standing for `a * m + b`. Each index that is read is placed in a region valid for every
`m ≥ m₀` by checking affine inequalities at `m₀` together with the signs of the slopes.
A kernel computation runs this symbolic recurrence for each residue `ρ`.

## References

* Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
  Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

namespace threeTermHofstadter_padded_linear_endsAfter

/-! ### Symbolic recurrence on affine values `a * m + b` -/

private def ev (m : ℤ) (p : ℤ × ℤ) : ℤ := p.1 * m + p.2

private def sub (p q : ℤ × ℤ) : ℤ × ℤ := (p.1 - q.1, p.2 - q.2)

/-- `geAll m₀ p` certifies `0 ≤ p.1 * m + p.2` for every `m ≥ m₀`. -/
private def geAll (m₀ : ℤ) (p : ℤ × ℤ) : Bool := decide (0 ≤ p.1) && decide (0 ≤ ev m₀ p)

/-- `leAll m₀ p` certifies `p.1 * m + p.2 ≤ 0` for every `m ≥ m₀`. -/
private def leAll (m₀ : ℤ) (p : ℤ × ℤ) : Bool := decide (p.1 ≤ 0) && decide (ev m₀ p ≤ 0)

private theorem nonneg_of_geAll {m₀ m : ℤ} {p : ℤ × ℤ} (h : geAll m₀ p = true)
    (hm : m₀ ≤ m) : 0 ≤ ev m p := by
  simp only [geAll, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ev] at h ⊢
  nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hm)]

private theorem nonpos_of_leAll {m₀ m : ℤ} {p : ℤ × ℤ} (h : leAll m₀ p = true)
    (hm : m₀ ≤ m) : ev m p ≤ 0 := by
  simp only [leAll, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [ev] at h ⊢
  nlinarith [mul_nonneg (neg_nonneg.mpr h.1) (sub_nonneg.mpr hm)]

private def nth : List (ℤ × ℤ) → ℕ → ℤ × ℤ
  | [], _ => (0, 0)
  | v :: _, 0 => v
  | _ :: l, i + 1 => nth l i

/-- The period-seven term at `N + 7k + r`, for `N = 7m + ρ` and `k = κ m + q`. -/
private def seven (ρ κ q : ℤ) : ℕ → ℤ × ℤ
  | 0 => (7 * κ, 7 * q + 2)
  | 1 => (7 + 7 * κ, ρ + 7 * q + 2)
  | 2 => (7 + 7 * κ, ρ + 7 * q + 4)
  | 3 => (0, 7)
  | 4 => (14 + 2 * κ, 2 * ρ + 2 * q + 45)
  | 5 => (14 + κ, 2 * ρ + q - 7)
  | _ => (7, ρ - 2)

/-- Symbolic lookup of the affine index `p` when the computed prefix has affine size `sz`.
The startup table `S` holds the terms at `N + 1, …, N + cS` (newest first) and the final
table `P` the terms at `2N - 1, …, 2N - 2 + cP` (newest first). -/
private def cls (ρ m₀ : ℤ) (S : List (ℤ × ℤ)) (cS : ℕ) (P : List (ℤ × ℤ)) (cP : ℕ)
    (sz p : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if !geAll m₀ (sub sz p) then none
  else if leAll m₀ p then some (0, 0)
  else if geAll m₀ (sub p (0, 1)) && geAll m₀ (sub (7, ρ) p) then some p
  else if decide (p.1 = 7) && decide (1 ≤ p.2 - ρ) && decide (p.2 - ρ ≤ cS) then
    some (nth S (cS - (p.2 - ρ).toNat))
  else if decide (p.1 = 14) && decide (1 ≤ p.2 - (2 * ρ - 2)) &&
      decide (p.2 - (2 * ρ - 2) ≤ cP) then
    some (nth P (cP - (p.2 - (2 * ρ - 2)).toNat))
  else if (decide (p.1 = 7) || decide (p.1 = 14)) &&
      geAll m₀ ((p.1 - 7) / 7, (p.2 - ρ) / 7 - 1) && geAll m₀ (sub p (7, ρ + 67)) &&
      geAll m₀ (sub (14, 2 * ρ - 2) p) then
    some (seven ρ ((p.1 - 7) / 7) ((p.2 - ρ) / 7) ((p.2 - ρ) % 7).toNat)
  else none

private def symNext (ρ m₀ : ℤ) (S : List (ℤ × ℤ)) (cS : ℕ) (P : List (ℤ × ℤ)) (cP : ℕ)
    (sz : ℤ × ℤ) : Option (ℤ × ℤ) :=
  (cls ρ m₀ S cS P cP sz sz).bind fun b₁ =>
  (cls ρ m₀ S cS P cP sz (sub sz (0, 1))).bind fun b₂ =>
  (cls ρ m₀ S cS P cP sz (sub sz (0, 2))).bind fun b₃ =>
  (cls ρ m₀ S cS P cP sz (sub (sz.1, sz.2 + 1) b₁)).bind fun v₁ =>
  (cls ρ m₀ S cS P cP sz (sub (sz.1, sz.2 + 1) b₂)).bind fun v₂ =>
  (cls ρ m₀ S cS P cP sz (sub (sz.1, sz.2 + 1) b₃)).map fun v₃ =>
    (v₁.1 + v₂.1 + v₃.1, v₁.2 + v₂.2 + v₃.2)

/-- The next term cannot be computed: one of the three previous terms is at most `0`, so the
recurrence reads an index beyond the computed prefix. -/
private def symDead (ρ m₀ : ℤ) (S : List (ℤ × ℤ)) (cS : ℕ) (P : List (ℤ × ℤ)) (cP : ℕ)
    (sz : ℤ × ℤ) : Bool :=
  match cls ρ m₀ S cS P cP sz sz, cls ρ m₀ S cS P cP sz (sub sz (0, 1)),
    cls ρ m₀ S cS P cP sz (sub sz (0, 2)) with
  | some b₁, some b₂, some b₃ => leAll m₀ b₁ || leAll m₀ b₂ || leAll m₀ b₃
  | _, _, _ => false

private def runS (ρ m₀ : ℤ) : ℕ → List (ℤ × ℤ) → ℕ → Option (List (ℤ × ℤ))
  | 0, S, _ => some S
  | f + 1, S, c =>
    (symNext ρ m₀ S c [] 0 (7, ρ + c)).bind fun v => runS ρ m₀ f (v :: S) (c + 1)

private def runP (ρ m₀ : ℤ) (S : List (ℤ × ℤ)) : ℕ → List (ℤ × ℤ) → ℕ → Option (List (ℤ × ℤ))
  | 0, P, _ => some P
  | f + 1, P, c =>
    (symNext ρ m₀ S 69 P c (14, 2 * ρ - 2 + c)).bind fun v => runP ρ m₀ S f (v :: P) (c + 1)

private def check (ρ m₀ : ℤ) (L : ℕ) : Bool :=
  match runS ρ m₀ 69 [] 0 with
  | none => false
  | some S =>
    match runP ρ m₀ S L [] 0 with
    | none => false
    | some P => symDead ρ m₀ S 69 P L (14, 2 * ρ - 2 + L)

/-! ### The actual sequence -/

private def init (N : ℕ) : List ℤ := (List.range N).map fun i : ℕ => (i : ℤ) + 1

/-- The term at an integer index, with the padded value `0` at nonpositive indices. -/
private def TV (N : ℕ) (j : ℤ) : Option ℤ :=
  if j ≤ 0 then some 0 else threeTermHofstadterTerm true (init N) j.toNat

/-- An array is a computed prefix of the sequence. -/
private def Actual (N : ℕ) (xs : Array ℤ) : Prop :=
  ∃ k, threeTermHofstadterPrefix true (init N) k = some xs

private theorem extend_size {k : ℕ} {xs ys : Array ℤ}
    (h : threeTermHofstadterExtend true k xs = some ys) : ys.size = xs.size + k := by
  induction k generalizing xs with
  | zero => simp only [threeTermHofstadterExtend, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    simp only [threeTermHofstadterExtend] at h
    split at h
    · cases h
    · rw [ih h, Array.size_push]
      omega

private theorem extend_add (a b : ℕ) (xs : Array ℤ) :
    threeTermHofstadterExtend true (a + b) xs =
      (threeTermHofstadterExtend true a xs).bind (threeTermHofstadterExtend true b) := by
  induction a generalizing xs with
  | zero => simp [threeTermHofstadterExtend]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [threeTermHofstadterExtend]
    split
    · rfl
    · exact ih _

private theorem extend_lookup {k : ℕ} {xs ys : Array ℤ}
    (h : threeTermHofstadterExtend true k xs = some ys) {j : ℤ} (hj : j ≤ xs.size) :
    threeTermHofstadterLookup true ys j = threeTermHofstadterLookup true xs j := by
  induction k generalizing xs with
  | zero => simp only [threeTermHofstadterExtend, Option.some.injEq] at h; subst h; rfl
  | succ k ih =>
    simp only [threeTermHofstadterExtend] at h
    split at h
    · cases h
    · rw [ih h (by rw [Array.size_push]; omega), threeTermHofstadterLookup_push,
        ite_eq_right (by omega)]

private theorem actual_size {N k : ℕ} {xs : Array ℤ}
    (h : threeTermHofstadterPrefix true (init N) k = some xs) : xs.size = N + k := by
  rw [extend_size h]
  simp [init]

private theorem actual_lookup {N : ℕ} {xs : Array ℤ} (hxs : Actual N xs) {j : ℤ}
    (hj : j ≤ xs.size) : threeTermHofstadterLookup true xs j = TV N j := by
  obtain ⟨k, hk⟩ := hxs
  by_cases h0 : j ≤ 0
  · rw [threeTermHofstadterLookup_true_of_nonpos _ h0, TV, ite_eq_left h0]
  have hsize := actual_size hk
  have ha : j.toNat - N ≤ k := by omega
  have hk' := hk
  rw [threeTermHofstadterPrefix, ← Nat.add_sub_cancel' ha, extend_add] at hk'
  obtain ⟨ys, hys, hxy⟩ := Option.bind_eq_some_iff.mp hk'
  have hysize : ys.size = N + (j.toNat - N) := actual_size hys
  rw [extend_lookup hxy (by omega), TV, ite_eq_right h0, threeTermHofstadterTerm,
    show (init N).length = N by simp [init], threeTermHofstadterPrefix, hys, Option.bind_some,
    show ((j.toNat : ℕ) : ℤ) = j by omega]

private theorem lookup_beyond (xs : Array ℤ) {j : ℤ} (hj : (xs.size : ℤ) < j) :
    threeTermHofstadterLookup true xs j = none := by
  rw [threeTermHofstadterLookup_of_pos _ _ (by omega)]
  exact Array.getElem?_eq_none (by omega)

private theorem actual_push {N : ℕ} {xs : Array ℤ} (hxs : Actual N xs) {v : ℤ}
    (h : threeTermHofstadterNext true xs = some v) : Actual N (xs.push v) := by
  obtain ⟨k, hk⟩ := hxs
  refine ⟨k + 1, ?_⟩
  rw [threeTermHofstadterPrefix, extend_add, ← threeTermHofstadterPrefix, hk, Option.bind_some]
  simp [threeTermHofstadterExtend, h]

private theorem actual_init (N : ℕ) : Actual N (init N).toArray := ⟨0, rfl⟩

private theorem actual_of_TV {N : ℕ} {j v : ℤ} (hj : (N : ℤ) ≤ j) (h0 : 0 < j)
    (h : TV N j = some v) : ∃ xs, Actual N xs ∧ (xs.size : ℤ) = j := by
  rw [TV, ite_eq_right (by omega), threeTermHofstadterTerm] at h
  obtain ⟨xs, hxs, -⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨xs, ⟨_, hxs⟩, ?_⟩
  rw [actual_size hxs, show (init N).length = N by simp [init]]
  omega

private theorem TV_lin {N : ℕ} {j : ℤ} (h1 : 1 ≤ j) (hN : j ≤ N) : TV N j = some j := by
  rw [TV, ite_eq_right (by omega),
    threeTermHofstadterTerm_of_le_length _ _ (by simp [init]; omega),
    threeTermHofstadterLookup_of_pos _ _ (by omega), getElem?_pos _ _ (by simp [init]; omega)]
  simp only [init, List.getElem_toArray, List.getElem_map, List.getElem_range, Option.some.injEq]
  omega

private theorem TV_seven {N : ℕ} (hN : 72 ≤ N) {K r : ℤ} (hK : 1 ≤ K) (hr0 : 0 ≤ r) (hr : r < 7)
    (hlo : 67 ≤ 7 * K + r) (hhi : (N : ℤ) + 7 * K + r + 2 ≤ 2 * N) :
    TV N (N + 7 * K + r) =
      some ([7 * K + 2, N + 7 * K + 2, N + 7 * K + 4, 7, 2 * N + 2 * K + 45, 2 * N + K - 7,
        N - 2].getD r.toNat 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k := ⟨K.toNat, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s := ⟨r.toNat, by omega⟩
  have hν : (-2 : ℤ) ≤ [-1, -2, -2, -2, 2, 1, 0].getD (N % 7) 0 := by
    have := Nat.mod_lt N (by decide : 7 > 0)
    interval_cases N % 7 <;> decide
  have h := threeTermHofstadter_padded_linear_period_seven hN k s (by omega) (by omega)
    (by push_cast; omega)
  rw [TV, ite_eq_right (by omega), show ((N : ℤ) + 7 * k + s).toNat = N + 7 * k + s by omega,
    Int.toNat_natCast]
  refine h.trans ?_
  congr 1
  have hs : s < 7 := by exact_mod_cast hr
  interval_cases s <;> simp [List.getD] <;> omega

private theorem seven_eval {N : ℕ} {m ρ κ q K : ℤ} (hNm : (N : ℤ) = 7 * m + ρ)
    (hK : K = κ * m + q) {r : ℕ} (hr : r < 7) :
    ([7 * K + 2, N + 7 * K + 2, N + 7 * K + 4, 7, 2 * N + 2 * K + 45, 2 * N + K - 7,
        N - 2] : List ℤ).getD r 0 = ev m (seven ρ κ q r) := by
  rw [hNm, hK]
  interval_cases r <;> simp [seven, ev] <;> ring

/-! ### Soundness of the symbolic recurrence -/

private def KnowS (N : ℕ) (m : ℤ) (S : List (ℤ × ℤ)) (c : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ c → TV N ((N : ℤ) + i) = some (ev m (nth S (c - i)))

private def KnowP (N : ℕ) (m : ℤ) (P : List (ℤ × ℤ)) (c : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ c → TV N (2 * (N : ℤ) - 2 + i) = some (ev m (nth P (c - i)))

private theorem cls_sound {N : ℕ} {m ρ m₀ : ℤ} (hNm : (N : ℤ) = 7 * m + ρ) (hm : m₀ ≤ m)
    (hN : 72 ≤ N) {S P : List (ℤ × ℤ)} {cS cP : ℕ} (hS : KnowS N m S cS)
    (hP : KnowP N m P cP) {xs : Array ℤ} (hxs : Actual N xs) {sz : ℤ × ℤ}
    (hsz : (xs.size : ℤ) = ev m sz) {p w : ℤ × ℤ}
    (h : cls ρ m₀ S cS P cP sz p = some w) :
    threeTermHofstadterLookup true xs (ev m p) = some (ev m w) := by
  obtain ⟨a, b⟩ := p
  by_cases h1 : geAll m₀ (sub sz (a, b)) = true
  swap
  · simp [cls, h1] at h
  have hle : ev m (a, b) ≤ xs.size := by
    have := nonneg_of_geAll h1 hm
    simp only [ev, sub] at this hsz ⊢
    linarith
  rw [actual_lookup hxs hle]
  simp only [cls, h1, Bool.not_true, Bool.false_eq_true, ite_false] at h
  split_ifs at h with h2 h3 h4 h5 h6
  · cases h
    have := nonpos_of_leAll h2 hm
    rw [TV, ite_eq_left this]
    simp [ev]
  · cases h
    simp only [Bool.and_eq_true] at h3
    have l := nonneg_of_geAll h3.1 hm
    have u := nonneg_of_geAll h3.2 hm
    simp only [ev, sub] at l u ⊢
    exact TV_lin (by linarith) (by linarith)
  · cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
    obtain ⟨⟨rfl, h4l⟩, h4u⟩ := h4
    have := hS (b - ρ).toNat (by omega) (by omega)
    rw [show ((N : ℤ) + ((b - ρ).toNat : ℕ)) = ev m (7, b) by simp only [ev]; omega] at this
    exact this
  · cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    obtain ⟨⟨rfl, h5l⟩, h5u⟩ := h5
    have := hP (b - (2 * ρ - 2)).toNat (by omega) (by omega)
    rw [show (2 * (N : ℤ) - 2 + ((b - (2 * ρ - 2)).toNat : ℕ)) = ev m (14, b) by
      simp only [ev]; omega] at this
    exact this
  · cases h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h6
    obtain ⟨⟨⟨ha, hk⟩, hlo⟩, hhi⟩ := h6
    have hk' := nonneg_of_geAll hk hm
    have hlo' := nonneg_of_geAll hlo hm
    have hhi' := nonneg_of_geAll hhi hm
    simp only [ev, sub] at hk' hlo' hhi'
    have hdiv : 7 * ((b - ρ) / 7) + (b - ρ) % 7 = b - ρ := by omega
    have hr0 := Int.emod_nonneg (b - ρ) (by decide : (7 : ℤ) ≠ 0)
    have hr7 := Int.emod_lt_of_pos (b - ρ) (by decide : (0 : ℤ) < 7)
    have hκ : (a - 7) / 7 * 7 = a - 7 := by omega
    have ham : a * m = 7 * m + 7 * ((a - 7) / 7 * m) := by linear_combination (-m) * hκ
    have hidx : ev m (a, b) =
        N + 7 * ((a - 7) / 7 * m + (b - ρ) / 7) + (b - ρ) % 7 := by
      simp only [ev]
      linarith
    rw [hidx, TV_seven hN (by linarith) hr0 hr7 (by linarith) (by linarith),
      seven_eval hNm rfl (by omega)]

private theorem next_sound {N : ℕ} {m ρ m₀ : ℤ} (hNm : (N : ℤ) = 7 * m + ρ) (hm : m₀ ≤ m)
    (hN : 72 ≤ N) {S P : List (ℤ × ℤ)} {cS cP : ℕ} (hS : KnowS N m S cS)
    (hP : KnowP N m P cP) {xs : Array ℤ} (hxs : Actual N xs) {sz : ℤ × ℤ}
    (hsz : (xs.size : ℤ) = ev m sz) {v : ℤ × ℤ}
    (h : symNext ρ m₀ S cS P cP sz = some v) :
    threeTermHofstadterNext true xs = some (ev m v) := by
  simp only [symNext, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, v₁, hv₁, v₂, hv₂, v₃, hv₃, rfl⟩ := h
  have rd {p w : ℤ × ℤ} (h : cls ρ m₀ S cS P cP sz p = some w) :=
    cls_sound hNm hm hN hS hP hxs hsz h
  have l₁ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 1) = some (ev m b₁) := by
    rw [show (xs.size : ℤ) + 1 - 1 = ev m sz by omega]
    exact rd h₁
  have l₂ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 2) = some (ev m b₂) := by
    rw [show (xs.size : ℤ) + 1 - 2 = ev m (sub sz (0, 1)) by simp only [ev, sub] at hsz ⊢; linarith]
    exact rd h₂
  have l₃ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 3) = some (ev m b₃) := by
    rw [show (xs.size : ℤ) + 1 - 3 = ev m (sub sz (0, 2)) by simp only [ev, sub] at hsz ⊢; linarith]
    exact rd h₃
  have eb (b : ℤ × ℤ) : (xs.size : ℤ) + 1 - ev m b = ev m (sub (sz.1, sz.2 + 1) b) := by
    simp only [ev, sub] at hsz ⊢
    rw [hsz]
    ring
  rw [threeTermHofstadterNext_eq _ _ l₁ l₂ l₃, eb, rd hv₁, Option.bind_some, eb, rd hv₂,
    Option.bind_some, eb, rd hv₃, Option.map_some]
  congr 1
  simp only [ev]
  ring

private theorem dead_sound {N : ℕ} {m ρ m₀ : ℤ} (hNm : (N : ℤ) = 7 * m + ρ) (hm : m₀ ≤ m)
    (hN : 72 ≤ N) {S P : List (ℤ × ℤ)} {cS cP : ℕ} (hS : KnowS N m S cS)
    (hP : KnowP N m P cP) {xs : Array ℤ} (hxs : Actual N xs) {sz : ℤ × ℤ}
    (hsz : (xs.size : ℤ) = ev m sz) (h : symDead ρ m₀ S cS P cP sz = true) :
    threeTermHofstadterNext true xs = none := by
  unfold symDead at h
  split at h
  · rename_i b₁ b₂ b₃ h₁ h₂ h₃
    have rd {p w : ℤ × ℤ} (h : cls ρ m₀ S cS P cP sz p = some w) :=
      cls_sound hNm hm hN hS hP hxs hsz h
    have l₁ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 1) = some (ev m b₁) := by
      rw [show (xs.size : ℤ) + 1 - 1 = ev m sz by omega]
      exact rd h₁
    have l₂ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 2) = some (ev m b₂) := by
      rw [show (xs.size : ℤ) + 1 - 2 = ev m (sub sz (0, 1)) by
        simp only [ev, sub] at hsz ⊢; linarith]
      exact rd h₂
    have l₃ : threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - 3) = some (ev m b₃) := by
      rw [show (xs.size : ℤ) + 1 - 3 = ev m (sub sz (0, 2)) by
        simp only [ev, sub] at hsz ⊢; linarith]
      exact rd h₃
    have beyond {b : ℤ × ℤ} (hb : leAll m₀ b = true) :
        threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - ev m b) = none :=
      lookup_beyond xs (by have := nonpos_of_leAll hb hm; omega)
    rw [threeTermHofstadterNext_eq _ _ l₁ l₂ l₃]
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · rw [beyond h]
      rfl
    · rw [beyond h]
      cases threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - ev m b₁) <;> rfl
    · rw [beyond h]
      cases threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - ev m b₁) <;>
        cases threeTermHofstadterLookup true xs ((xs.size : ℤ) + 1 - ev m b₂) <;> rfl
  · cases h

private theorem know_push {N : ℕ} {m : ℤ} {T : List (ℤ × ℤ)} {c : ℕ} {base : ℤ}
    (hT : ∀ i : ℕ, 1 ≤ i → i ≤ c → TV N (base + i) = some (ev m (nth T (c - i))))
    {v : ℤ × ℤ} (hv : TV N (base + (c + 1 : ℕ)) = some (ev m v)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ c + 1 → TV N (base + i) = some (ev m (nth (v :: T) (c + 1 - i))) := by
  intro i hi hic
  rcases Nat.lt_or_ge i (c + 1) with hlt | hge
  · rw [show c + 1 - i = (c - i) + 1 by omega]
    exact hT i hi (by omega)
  · rw [show i = c + 1 by omega, Nat.sub_self]
    exact hv

private theorem runS_sound {N : ℕ} {m ρ m₀ : ℤ} (hNm : (N : ℤ) = 7 * m + ρ) (hm : m₀ ≤ m)
    (hN : 72 ≤ N) (f : ℕ) : ∀ (S : List (ℤ × ℤ)) (c : ℕ) (xs : Array ℤ) (S' : List (ℤ × ℤ)),
    runS ρ m₀ f S c = some S' → Actual N xs → (xs.size : ℤ) = N + c → KnowS N m S c →
    KnowS N m S' (c + f) := by
  induction f with
  | zero =>
    intro S c xs S' h _ _ hS
    simp only [runS, Option.some.injEq] at h
    subst h
    exact hS
  | succ f ih =>
    intro S c xs S' h hxs hsz hS
    simp only [runS, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    have hP : KnowP N m [] 0 := fun i hi hi' => by omega
    have hnext := next_sound hNm hm hN hS hP hxs (sz := (7, ρ + c))
      (by simp only [ev]; omega) hv
    have hxs' := actual_push hxs hnext
    have hlook : TV N ((N : ℤ) + (c + 1 : ℕ)) = some (ev m v) := by
      rw [← actual_lookup hxs' (by rw [Array.size_push]; push_cast; omega),
        threeTermHofstadterLookup_push, ite_eq_left (by push_cast; omega)]
    rw [show c + (f + 1) = (c + 1) + f by omega]
    exact ih _ _ _ _ h hxs' (by rw [Array.size_push]; push_cast; omega) (know_push hS hlook)

private theorem runP_sound {N : ℕ} {m ρ m₀ : ℤ} (hNm : (N : ℤ) = 7 * m + ρ) (hm : m₀ ≤ m)
    (hN : 72 ≤ N) {S : List (ℤ × ℤ)} (hS : KnowS N m S 69) (f : ℕ) :
    ∀ (P : List (ℤ × ℤ)) (c : ℕ) (xs : Array ℤ) (P' : List (ℤ × ℤ)),
    runP ρ m₀ S f P c = some P' → Actual N xs → (xs.size : ℤ) = 2 * N - 2 + c →
    KnowP N m P c →
    ∃ ys, Actual N ys ∧ (ys.size : ℤ) = 2 * N - 2 + (c + f : ℕ) ∧ KnowP N m P' (c + f) := by
  induction f with
  | zero =>
    intro P c xs P' h hxs hsz hP
    simp only [runP, Option.some.injEq] at h
    subst h
    exact ⟨xs, hxs, by simpa using hsz, hP⟩
  | succ f ih =>
    intro P c xs P' h hxs hsz hP
    simp only [runP, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, h⟩ := h
    have hnext := next_sound hNm hm hN hS hP hxs (sz := (14, 2 * ρ - 2 + c))
      (by simp only [ev]; omega) hv
    have hxs' := actual_push hxs hnext
    have hlook : TV N (2 * (N : ℤ) - 2 + (c + 1 : ℕ)) = some (ev m v) := by
      rw [← actual_lookup hxs' (by rw [Array.size_push]; push_cast; omega),
        threeTermHofstadterLookup_push, ite_eq_left (by push_cast; omega)]
    rw [show c + (f + 1) = (c + 1) + f by omega]
    exact ih _ _ _ _ h hxs' (by rw [Array.size_push]; push_cast; omega) (know_push hP hlook)

private theorem main {ρ m₀ L : ℕ} (hc : check ρ m₀ L = true) {N m : ℕ} (hNm : N = 7 * m + ρ)
    (hm : m₀ ≤ m) (hN : 72 ≤ N) {T : ℕ} (hT : (T : ℤ) = 2 * N - 2 + L) :
    ThreeTermHofstadterEndsAfter true ((List.range N).map fun i : ℕ => (i : ℤ) + 1) T := by
  have hNm' : (N : ℤ) = 7 * (m : ℤ) + (ρ : ℤ) := by rw [hNm]; push_cast; ring
  have hm' : (m₀ : ℤ) ≤ m := by exact_mod_cast hm
  unfold check at hc
  split at hc
  · cases hc
  rename_i S hS
  split at hc
  · cases hc
  rename_i P hP
  have kS : KnowS N m S 69 := by
    simpa using runS_sound hNm' hm' hN 69 [] 0 _ S hS (actual_init N) (by simp [init])
      (fun i hi hi' => by omega)
  -- The prefix of length `2N - 2` exists because its last term lies in the period-seven block.
  obtain ⟨xs₀, hxs₀, hsz₀⟩ : ∃ xs, Actual N xs ∧ (xs.size : ℤ) = 2 * N - 2 := by
    have hdiv : 7 * (((N : ℤ) - 2) / 7) + ((N : ℤ) - 2) % 7 = (N : ℤ) - 2 := by omega
    have hr0 := Int.emod_nonneg ((N : ℤ) - 2) (by decide : (7 : ℤ) ≠ 0)
    have hr7 := Int.emod_lt_of_pos ((N : ℤ) - 2) (by decide : (0 : ℤ) < 7)
    have h := TV_seven hN (K := ((N : ℤ) - 2) / 7) (r := ((N : ℤ) - 2) % 7) (by omega) hr0 hr7
      (by omega) (by omega)
    rw [show (N : ℤ) + 7 * (((N : ℤ) - 2) / 7) + ((N : ℤ) - 2) % 7 = 2 * N - 2 by omega] at h
    exact actual_of_TV (by omega) (by omega) h
  obtain ⟨xs, hxs, hsz, kP⟩ := runP_sound hNm' hm' hN kS L [] 0 xs₀ P hP hxs₀ (by simpa using hsz₀)
    (fun i hi hi' => by omega)
  rw [Nat.zero_add] at kP
  have hdead := dead_sound hNm' hm' hN kS kP hxs (sz := (14, 2 * ρ - 2 + L))
    (by simp only [ev]; push_cast at hsz ⊢; omega) hc
  obtain ⟨k, hk⟩ := hxs
  have hsize := actual_size hk
  refine ⟨xs, ?_, by push_cast at hsz; omega, hdead⟩
  rw [show T - ((List.range N).map fun i : ℕ => (i : ℤ) + 1).length = k by
    simp only [List.length_map, List.length_range]; push_cast at hsz; omega]
  exact hk

/-! ### The kernel computations, one for each residue of `N` modulo `7` -/

private theorem check_zero : check 0 28 29 = true := by decide +kernel

private theorem check_one : check 1 298 256 = true := by decide +kernel

private theorem check_two : check 2 457 526 = true := by decide +kernel

private theorem check_three : check 3 616 562 = true := by decide +kernel

private theorem check_four : check 4 28 22 = true := by decide +kernel


private theorem check_five : check 5 4639 4549 = true := by decide +kernel

private theorem check_six : check 6 16 11 = true := by decide +kernel

end threeTermHofstadter_padded_linear_endsAfter

end Helpers

open threeTermHofstadter_padded_linear_endsAfter

/-- **Length of the padded sequence from $1, \dots, N$.** Let $N$ be a natural number, and let
$t = 196, 2087, 3201, 4315, 200, 32478, 118$ and $e = 27, 254, 524, 560, 20, 4547, 9$
according as $N \equiv 0, 1, 2, 3, 4, 5, 6 \pmod 7$. Let $B$ be the sequence with $B(n) = 0$
for $n \le 0$ and $B(i) = i$ for $1 \le i \le N$, continued by the recurrence
$B(n) = B(n - B(n-1)) + B(n - B(n-2)) + B(n - B(n-3))$. If $N \ge t$, then $B$ ends after
exactly $2N + e$ terms: $B(1), \dots, B(2N + e)$ can be computed and $B(2N + e + 1)$ cannot,
because the recurrence refers to an index not yet computed.

Source: Nathan Fox, *The Behavior of a Three-Term Hofstadter-Like Recurrence with Linear
Initial Conditions*, Journal of Integer Sequences 27 (2024), Article 24.7.4, Theorem 2
(`jis-2024-24.7.4-thm-2`). -/
public theorem threeTermHofstadter_padded_linear_endsAfter {N : ℕ}
    (hN : [196, 2087, 3201, 4315, 200, 32478, 118].getD (N % 7) 0 ≤ N) :
    ThreeTermHofstadterEndsAfter true ((List.range N).map fun i : ℕ => (i : ℤ) + 1)
      (2 * N + [27, 254, 524, 560, 20, 4547, 9].getD (N % 7) 0)
    := by
  have hdiv := Nat.div_add_mod N 7
  have hlt := Nat.mod_lt N (by decide : 7 > 0)
  interval_cases h : N % 7
  · change 196 ≤ N at hN
    exact main check_zero (ρ := 0) (m₀ := 28) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 27 : ℕ) : ℤ) = _; push_cast; ring)
  · change 2087 ≤ N at hN
    exact main check_one (ρ := 1) (m₀ := 298) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 254 : ℕ) : ℤ) = _; push_cast; ring)
  · change 3201 ≤ N at hN
    exact main check_two (ρ := 2) (m₀ := 457) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 524 : ℕ) : ℤ) = _; push_cast; ring)
  · change 4315 ≤ N at hN
    exact main check_three (ρ := 3) (m₀ := 616) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 560 : ℕ) : ℤ) = _; push_cast; ring)
  · change 200 ≤ N at hN
    exact main check_four (ρ := 4) (m₀ := 28) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 20 : ℕ) : ℤ) = _; push_cast; ring)
  · change 32478 ≤ N at hN
    exact main check_five (ρ := 5) (m₀ := 4639) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 4547 : ℕ) : ℤ) = _; push_cast; ring)
  · change 118 ≤ N at hN
    exact main check_six (ρ := 6) (m₀ := 16) (m := N / 7) (by omega) (by omega) (by omega)
      (by change ((2 * N + 9 : ℕ) : ℤ) = _; push_cast; ring)

end

end MetaMathlibExt
