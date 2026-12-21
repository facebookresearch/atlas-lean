/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Closed form of the zero-agnostic copy number distance

A copy number profile of a tumour genome is a vector `p : Fin n → ℤ` of copy numbers at `n`
ordered loci. In the zero-agnostic copy number transformation (ZCNT) model of Schmidt, Sashittal
and Raphael, a zero-agnostic copy number event `c_{s,t,b}` with `s ≤ t` and `b = ±1` adds `b` to
the copy number of every locus of the interval `[s, t]`, whether or not that copy number is `0`,
and the ZCNT distance `d(p, p')` is the minimum number of events that transform `p` into `p'`.

The delta map `Δ` sends `p` to the differences of adjacent copy numbers after padding `p` with a
diploid locus (copy number `2`) at each end, a vector of `n + 1` integers summing to `0`. It is a
bijection onto these delta profiles, and it turns each event into a delta event `δ_{s,t,b}`,
which adds `b` to entry `s` and subtracts `b` from entry `t + 1`. Each delta event changes the
`ℓ₁` norm by at most `2`, and a nonzero delta profile has a positive and a negative entry, which
one delta event moves toward `0`; hence `d(p, p') = ½ ‖Δ(p) - Δ(p')‖₁`.

Loci are indexed from `0`: the locus `i` of the source is `i - 1 : Fin n` here, and the entry `i`
of a delta profile is `i - 1 : Fin (n + 1)`. The sign `b` of an event is a unit of `ℤ`, that is
`1` or `-1`, and a sequence of events is a list of triples `(s, t, b)`.

## Cost model

The running time is counted in Cslib's cost monad `TimeM`. Reading a copy number or the padding
constant `2` is free; each subtraction, absolute value, addition and the final halving costs one
operation. Each of the `n + 1` delta entries `i` then costs `5` operations: the two subtractions
giving `Δ(p) i` and `Δ(p') i`, their difference, its absolute value and the addition to the
running sum. The exact count `5 (n + 1) + 1` counts these operations, not bit complexity, wall
time or memory.

## Main definitions and results

* `event`: the zero-agnostic copy number event `c_{s,t,b}`.
* `deltaMap`: the delta map `Δ`.
* `deltaEvent`: the delta event `δ_{s,t,b}`.
* `zcntDist`: the ZCNT distance `d(p, p')`.
* `zcntDist_closed_form`: `Δ` is a bijection onto the integer vectors of length `n + 1` that sum
  to `0`; for `s ≤ t`, `p' = c_{s,t,b}(p)` if and only if `Δ(p') = δ_{s,t,b}(Δ(p))`, and likewise
  for sequences of events; events commute; `2 d(p, p') = ‖Δ(p) - Δ(p')‖₁`; `d` is a metric
  computed with `5 (n + 1) + 1` operations; and `p` and `p'` minimize `d(r, p) + d(r, p')`
  over all profiles `r`, with minimum `d(p, p')`.

## References

* H. Schmidt, P. Sashittal and B. J. Raphael, "A zero-agnostic model for copy number evolution
  in cancer", *PLoS Computational Biology* 19(11) (2023), e1011590, Section 2.3: Definitions
  3–6, Proposition 1, Theorems 1 and 2, Corollaries 1–3, the remarks after Proposition 3 and
  the sentence before Corollary 3.
  https://doi.org/10.1371/journal.pcbi.1011590
-/

namespace Cslib.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber

open Cslib.Algorithms.Lean

variable {n : ℕ}

/-- **Zero-agnostic copy number event** (Schmidt, Sashittal and Raphael 2023, Definition 3). For
loci `s ≤ t` and a sign `b`, a unit of `ℤ` (`1` or `-1`), the event `c_{s,t,b}` maps a copy
number profile `p : Fin n → ℤ` to the profile with entries `c_{s,t,b}(p) i = p i + b` for
`s ≤ i ≤ t` and `p i` otherwise, whether or not some of these copy numbers are `0`. The definition
accepts any `s` and `t`, and gives the identity when `t < s`; only events with `s ≤ t` count
towards the ZCNT distance. -/
@[expose] public def event (s t : Fin n) (b : ℤˣ) (p : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ if s ≤ i ∧ i ≤ t then p i + b else p i

/-- **Delta map** (Schmidt, Sashittal and Raphael 2023, Definition 5). The delta map
`Δ : ℤⁿ → ℤⁿ⁺¹` sends a copy number profile `p` to the differences of adjacent copy numbers after
appending a diploid locus, of copy number `2`, to each end of `p`: with
`(2, p 0, …, p (n - 1), 2)` the padded profile, the entry `i : Fin (n + 1)` is the padded entry
`i + 1` minus the padded entry `i`. For `n ≥ 1` this reads `Δ(p) 0 = p 0 - 2`,
`Δ(p) i = p i - p (i - 1)` for `0 < i < n`, and `Δ(p) n = 2 - p (n - 1)`; for `n = 0` it is the
single entry `0`. -/
@[expose] public def deltaMap (p : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.snoc p 2 - Fin.cons 2 p

/-- **Delta event** (Schmidt, Sashittal and Raphael 2023, Definition 6). For loci `s ≤ t` and a
sign `b`, a unit of `ℤ` (`1` or `-1`), the delta event `δ_{s,t,b}` adds `b` to the entry `s` of a
vector `q : Fin (n + 1) → ℤ` and subtracts `b` from its entry `t + 1`, leaving the other entries
unchanged. The definition accepts any `s` and `t`; the results about it assume `s ≤ t`. -/
@[expose] public def deltaEvent (s t : Fin n) (b : ℤˣ) (q : Fin (n + 1) → ℤ) :
    Fin (n + 1) → ℤ :=
  q + Pi.single s.castSucc (b : ℤ) - Pi.single t.succ (b : ℤ)

/-- **ZCNT distance** (Schmidt, Sashittal and Raphael 2023, Section 2.3.2). The zero-agnostic
copy number transformation distance `d(p, p')` between two copy number profiles
`p p' : Fin n → ℤ` is the minimum number `k` of zero-agnostic copy number events
`c_{s₁,t₁,b₁}, …, c_{s_k,t_k,b_k}`, each with `sᵢ ≤ tᵢ`, whose composition
`c_{s₁,t₁,b₁} ∘ ⋯ ∘ c_{s_k,t_k,b_k}` maps `p` to `p'`. Such a sequence always exists: by
Corollary 2 of the source, the shortest one has `½ ‖Δ(p) - Δ(p')‖₁` events, where `Δ` is the
delta map. -/
@[expose] public noncomputable def zcntDist (p p' : Fin n → ℤ) : ℕ :=
  sInf {k | ∃ l : List (Fin n × Fin n × ℤˣ), l.length = k ∧ (∀ e ∈ l, e.1 ≤ e.2.1) ∧
    l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p = p'}

/-- The delta map in coordinates: the entry `i` is `p i` (or `2` for `i = n`) minus `p (i - 1)`
(or `2` for `i = 0`). -/
private theorem deltaMap_apply (p : Fin n → ℤ) (i : Fin (n + 1)) :
    deltaMap p i = (if h : (i : ℕ) < n then p ⟨i, h⟩ else 2) -
      (if h : (i : ℕ) = 0 then 2 else p ⟨i - 1, by omega⟩) := by
  have h1 : (Fin.snoc p 2 : Fin (n + 1) → ℤ) i = if h : (i : ℕ) < n then p ⟨i, h⟩ else 2 := by
    simp [Fin.snoc]
    rfl
  have h2 : (Fin.cons 2 p : Fin (n + 1) → ℤ) i =
      if h : (i : ℕ) = 0 then 2 else p ⟨i - 1, by omega⟩ := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  simp only [deltaMap, Pi.sub_apply, h1, h2]

/-- An event with `s ≤ t` acts on the delta profile as the delta event with the same `s`, `t`
and `b`. -/
private theorem deltaMap_event {s t : Fin n} (hst : s ≤ t) (b : ℤˣ) (p : Fin n → ℤ) :
    deltaMap (event s t b p) = deltaEvent s t b (deltaMap p) := by
  funext i
  simp only [deltaMap_apply, event, deltaEvent, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hst ⊢
  split_ifs <;> omega

/-- The entries of a delta profile sum to `0`. -/
private theorem sum_deltaMap (p : Fin n → ℤ) : ∑ i, deltaMap p i = 0 := by
  simp [deltaMap, Finset.sum_sub_distrib, Fin.sum_snoc, Fin.sum_cons, add_comm]

/-- The delta map is injective: the copy numbers are recovered locus by locus. -/
private theorem deltaMap_injective : Function.Injective (deltaMap (n := n)) := by
  intro p p' h
  have key : ∀ k (hk : k < n), p ⟨k, hk⟩ = p' ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := congrFun h ⟨0, by omega⟩
      simp only [deltaMap_apply, hk] at this
      simpa using this
    | succ k ih =>
      intro hk
      have := congrFun h ⟨k + 1, by omega⟩
      simp only [deltaMap_apply, hk] at this
      have := ih (by omega)
      simp_all
  funext i
  exact key i i.isLt

/-- The last partial sum is the whole sum. -/
private theorem partialSum_last (q : Fin (n + 1) → ℤ) :
    Fin.partialSum q (Fin.last (n + 1)) = ∑ i, q i := by
  simp only [Fin.partialSum, Fin.val_last]
  rw [List.take_of_length_le (by simp), List.sum_ofFn]

/-- Every vector summing to `0` is a delta profile: the padded profile is `2` plus the partial
sums. -/
private theorem deltaMap_surjOn : Set.SurjOn (deltaMap (n := n)) Set.univ {q | ∑ i, q i = 0} := by
  intro q hq
  set P : Fin (n + 2) → ℤ := fun j ↦ 2 + Fin.partialSum q j
  refine ⟨fun j ↦ P j.castSucc.succ, trivial, ?_⟩
  have h1 : (Fin.snoc (fun j ↦ P j.castSucc.succ) 2 : Fin (n + 1) → ℤ) = fun i ↦ P i.succ := by
    funext i
    cases i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, P, Fin.succ_last, partialSum_last]
      simp [show ∑ i, q i = 0 from hq]
    | cast j => simp
  have h2 : (Fin.cons 2 (fun j ↦ P j.castSucc.succ) : Fin (n + 1) → ℤ) = fun i ↦ P i.castSucc := by
    funext i
    cases i using Fin.cases with
    | zero => simp [P]
    | succ j =>
      simp only [Fin.cons_succ]
      rw [Fin.succ_castSucc]
  funext i
  simp only [deltaMap, Pi.sub_apply]
  rw [h1, h2]
  simp only [P, Fin.partialSum_succ]
  ring

/-- The `ℓ₁` norm of `b` placed at one entry, for a sign `b`, is `1`. -/
private theorem sum_abs_single (a : Fin (n + 1)) (b : ℤˣ) :
    ∑ k, |(Pi.single a (b : ℤ) : Fin (n + 1) → ℤ) k| = 1 := by
  rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk]) (by simp)]
  rcases Int.units_eq_one_or b with rfl | rfl <;> simp

/-- A sequence of `k` events with `s ≤ t` moves the delta profile by at most `2 k` in `ℓ₁`
norm. -/
private theorem sum_abs_le (p : Fin n → ℤ) (l : List (Fin n × Fin n × ℤˣ))
    (hl : ∀ e ∈ l, e.1 ≤ e.2.1) :
    ∑ k, |deltaMap (l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p) k - deltaMap p k| ≤
      2 * l.length := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have ih := ih fun e he ↦ hl e (by simp [he])
    rw [List.foldr_cons, deltaMap_event (hl e (by simp))]
    set x := l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p
    set u : Fin (n + 1) → ℤ := Pi.single e.1.castSucc (e.2.2 : ℤ) with hu
    set v : Fin (n + 1) → ℤ := Pi.single e.2.1.succ (e.2.2 : ℤ) with hv
    have hpt : ∀ k, |deltaEvent e.1 e.2.1 e.2.2 (deltaMap x) k - deltaMap p k| ≤
        |deltaMap x k - deltaMap p k| + |u k| + |v k| := by
      intro k
      have h := abs_add_le (deltaMap x k - deltaMap p k + u k) (-v k)
      have h' := abs_add_le (deltaMap x k - deltaMap p k) (u k)
      rw [abs_neg] at h
      have he : deltaEvent e.1 e.2.1 e.2.2 (deltaMap x) k - deltaMap p k =
          deltaMap x k - deltaMap p k + u k + -v k := by
        simp only [deltaEvent, Pi.add_apply, Pi.sub_apply, hu, hv]
        ring
      rw [he]
      linarith
    calc _ ≤ ∑ k, (|deltaMap x k - deltaMap p k| + |u k| + |v k|) :=
          Finset.sum_le_sum fun k _ ↦ hpt k
      _ = ∑ k, |deltaMap x k - deltaMap p k| + 1 + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hu, hv, sum_abs_single,
            sum_abs_single]
      _ ≤ 2 * ((e :: l).length : ℤ) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith

/-- For distinct entries `i ≠ j` some delta event with `s ≤ t` adds `1` at `i` and `-1` at `j`. -/
private theorem exists_event (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ s t : Fin n, ∃ b : ℤˣ, s ≤ t ∧
      ∀ q, deltaEvent s t b q = q + Pi.single i 1 - Pi.single j 1 := by
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨i.castPred (Fin.ne_last_of_lt h), j.pred (Fin.ne_zero_of_lt h), 1, ?_, fun q ↦ ?_⟩
    · rw [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
      rw [Fin.lt_def] at h
      omega
    · simp [deltaEvent]
  · refine ⟨j.castPred (Fin.ne_last_of_lt h), i.pred (Fin.ne_zero_of_lt h), -1, ?_, fun q ↦ ?_⟩
    · rw [Fin.le_def, Fin.coe_castPred, Fin.val_pred]
      rw [Fin.lt_def] at h
      omega
    · funext k
      simp only [deltaEvent, Fin.castSucc_castPred, Fin.succ_pred, Units.val_neg, Units.val_one,
        Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> ring

/-- Some sequence of events with `s ≤ t` and twice as many events as `‖Δ(p') - Δ(p)‖₁` maps `p`
to `p'`; by strong induction on that norm. -/
private theorem exists_list (p' : Fin n → ℤ) : ∀ (m : ℕ) (p : Fin n → ℤ),
    (∑ k, |deltaMap p' k - deltaMap p k|).toNat = m →
    ∃ l : List (Fin n × Fin n × ℤˣ), (∀ e ∈ l, e.1 ≤ e.2.1) ∧
      l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p = p' ∧
      2 * (l.length : ℤ) = ∑ k, |deltaMap p' k - deltaMap p k| := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hm
  by_cases hq : ∀ k, deltaMap p' k = deltaMap p k
  · have hpp := deltaMap_injective (funext hq)
    exact ⟨[], by simp, by simp [hpp], by simp [hq]⟩
  push Not at hq
  have hsum : ∑ k, (deltaMap p' k - deltaMap p k) = 0 := by
    simp [Finset.sum_sub_distrib, sum_deltaMap]
  obtain ⟨i, hi⟩ : ∃ i, 0 < deltaMap p' i - deltaMap p i := by
    by_contra! h
    obtain ⟨k, hk⟩ := hq
    exact hk (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ h k).1 hsum k
      (Finset.mem_univ k)))
  obtain ⟨j, hj⟩ : ∃ j, deltaMap p' j - deltaMap p j < 0 := by
    by_contra! h
    obtain ⟨k, hk⟩ := hq
    exact hk (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h k).1 hsum k
      (Finset.mem_univ k)))
  have hij : i ≠ j := by
    rintro rfl
    omega
  obtain ⟨s, t, b, hst, hδ⟩ := exists_event i j hij
  have hp₁ : deltaMap (event s t b p) = deltaMap p + Pi.single i 1 - Pi.single j 1 := by
    rw [deltaMap_event hst, hδ]
  have hpt : ∀ k, |deltaMap p' k - deltaMap (event s t b p) k| +
      ((Pi.single i 1 : Fin (n + 1) → ℤ) k + (Pi.single j 1 : Fin (n + 1) → ℤ) k) =
      |deltaMap p' k - deltaMap p k| := by
    intro k
    rw [hp₁]
    by_cases hki : k = i
    · subst hki
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      rw [abs_of_pos hi, abs_of_nonneg (by omega)]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hki]
        rw [abs_of_neg hj, abs_of_nonpos (by omega)]
        ring
      · simp [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
  have hS : ∑ k, |deltaMap p' k - deltaMap (event s t b p) k| + 2 =
      ∑ k, |deltaMap p' k - deltaMap p k| := by
    rw [← Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true]
    ring
  have h0 : 0 ≤ ∑ k, |deltaMap p' k - deltaMap (event s t b p) k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  obtain ⟨l, hl, hlp, hlen⟩ := ih _ (by omega) (event s t b p) rfl
  refine ⟨l ++ [(s, t, b)], ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hl e he
    · rw [List.mem_singleton.1 he]
      exact hst
  · rw [List.foldr_append]
    simpa using hlp
  · simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

/-- Twice the ZCNT distance is the `ℓ₁` distance of the delta profiles. -/
private theorem two_mul_zcntDist (p p' : Fin n → ℤ) :
    2 * (zcntDist p p' : ℤ) = ∑ i, |deltaMap p i - deltaMap p' i| := by
  obtain ⟨l, hl, hlp, hlen⟩ := exists_list p' _ p rfl
  have hmem : l.length ∈ {k | ∃ l : List (Fin n × Fin n × ℤˣ), l.length = k ∧
      (∀ e ∈ l, e.1 ≤ e.2.1) ∧ l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p = p'} :=
    ⟨l, rfl, hl, hlp⟩
  obtain ⟨l₀, hl₀len, hl₀, hl₀p⟩ := Nat.sInf_mem ⟨_, hmem⟩
  have hle : zcntDist p p' ≤ l.length := Nat.sInf_le hmem
  have hlow := sum_abs_le p l₀ hl₀
  rw [hl₀p] at hlow
  have hd : (l₀.length : ℤ) = zcntDist p p' := by rw [hl₀len]; rfl
  simp_rw [abs_sub_comm (deltaMap p _)]
  have : (zcntDist p p' : ℤ) ≤ l.length := by exact_mod_cast hle
  linarith

/-- A sequence of events with `s ≤ t` acts on the delta profile as the corresponding sequence of
delta events. -/
private theorem deltaMap_foldr (p : Fin n → ℤ) (l : List (Fin n × Fin n × ℤˣ))
    (hl : ∀ e ∈ l, e.1 ≤ e.2.1) :
    deltaMap (l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p) =
      l.foldr (fun e ↦ deltaEvent e.1 e.2.1 e.2.2) (deltaMap p) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldr_cons, List.foldr_cons, deltaMap_event (hl e (by simp)),
      ih fun e he ↦ hl e (by simp [he])]

/-- Cost and value of a fold that charges `c` operations per element to add up `f`. -/
private theorem foldlM_tick (f : Fin (n + 1) → ℕ) (c : ℕ) (l : List (Fin (n + 1))) (a : ℕ) :
    (l.foldlM (fun acc i ↦ do
        TimeM.tick c
        pure (acc + f i)) a : TimeM ℕ ℕ) = ⟨a + (l.map f).sum, c * l.length⟩ := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldlM_cons]
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ih, List.map_cons, List.sum_cons]
      ring
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]
      ring

/-- **Closed form of the zero-agnostic copy number distance** (Schmidt, Sashittal and Raphael
2023, Proposition 1, Theorems 1 and 2, Corollaries 1–3). For copy number profiles `p : Fin n → ℤ`
at `n` ordered loci, with the delta map `Δ = deltaMap`, the zero-agnostic copy number events
`c_{s,t,b} = event s t b`, the delta events `δ_{s,t,b} = deltaEvent s t b` and the ZCNT distance
`d = zcntDist`:

1. `Δ` is a bijection from `ℤⁿ` onto the set `D_{n+1}` of delta profiles, the vectors
   `q : Fin (n + 1) → ℤ` with `∑ i, q i = 0` (Proposition 1);
2. for loci `s ≤ t` and a sign `b`, `p' = c_{s,t,b}(p)` if and only if
   `Δ(p') = δ_{s,t,b}(Δ(p))` (Theorem 1);
3. for every finite sequence of triples `(sᵢ, tᵢ, bᵢ)` with `sᵢ ≤ tᵢ`, `p'` is the image of `p`
   under the composition of the events `c_{sᵢ,tᵢ,bᵢ}` if and only if `Δ(p')` is the image of
   `Δ(p)` under the composition of the delta events `δ_{sᵢ,tᵢ,bᵢ}` in the same order
   (Corollary 1);
4. any two events commute: `c_{s,t,b} ∘ c_{s',t',b'} = c_{s',t',b'} ∘ c_{s,t,b}` for all loci
   `s, t, s', t'` and signs `b, b'` (stated after Proposition 3);
5. `d(p, p') = ½ ‖Δ(p) - Δ(p')‖₁`, written `2 d(p, p') = ∑ i, |Δ(p) i - Δ(p') i|`, for all
   profiles `p, p'` (Theorem 2 and Corollary 2);
6. `d` is a metric: `d(p, p') = 0` if and only if `p = p'`, `d(p, p') = d(p', p)`, and
   `d(p, p'') ≤ d(p, p') + d(p', p'')` for all profiles `p, p', p''` (stated after
   Proposition 3);
7. `d(p, p')` is computed in `O(n)` time (the sentence before Corollary 3, which states that the
   median distance `min_r {d(r, p) + d(r, p')}`, whose value is `d(p, p')`, "is trivially
   computed in linear time"): reading the copy numbers and the padding constant `2` for free and
   charging `1` operation for each subtraction, absolute value, addition and halving, the
   computation in the cost monad `TimeM` that adds up the natural numbers
   `|Δ(p) i - Δ(p') i|` over the `n + 1` entries `i`, at `5` operations per entry (the two
   subtractions giving `Δ(p) i` and `Δ(p') i`, their difference, its absolute value and the
   addition), and halves the sum returns `d(p, p')` with `5 (n + 1) + 1` operations;
8. for all profiles `p, p'`, the minimum of `d(r, p) + d(r, p')` over all profiles
   `r : Fin n → ℤ` is `d(p, p')`, attained at `r = p` and at `r = p'` (Corollary 3). -/
public theorem zcntDist_closed_form :
    Set.BijOn (deltaMap : (Fin n → ℤ) → Fin (n + 1) → ℤ) Set.univ {q | ∑ i, q i = 0} ∧
    (∀ (p p' : Fin n → ℤ) (s t : Fin n) (b : ℤˣ), s ≤ t →
      (p' = event s t b p ↔ deltaMap p' = deltaEvent s t b (deltaMap p))) ∧
    (∀ (p p' : Fin n → ℤ) (l : List (Fin n × Fin n × ℤˣ)), (∀ e ∈ l, e.1 ≤ e.2.1) →
      (p' = l.foldr (fun e ↦ event e.1 e.2.1 e.2.2) p ↔
        deltaMap p' = l.foldr (fun e ↦ deltaEvent e.1 e.2.1 e.2.2) (deltaMap p))) ∧
    (∀ (s t s' t' : Fin n) (b b' : ℤˣ),
      event s t b ∘ event s' t' b' = event s' t' b' ∘ event s t b) ∧
    (∀ p p' : Fin n → ℤ, 2 * (zcntDist p p' : ℤ) = ∑ i, |deltaMap p i - deltaMap p' i|) ∧
    (∀ p p' : Fin n → ℤ, zcntDist p p' = 0 ↔ p = p') ∧
    (∀ p p' : Fin n → ℤ, zcntDist p p' = zcntDist p' p) ∧
    (∀ p p' p'' : Fin n → ℤ, zcntDist p p'' ≤ zcntDist p p' + zcntDist p' p'') ∧
    (∀ p p' : Fin n → ℤ,
      ((List.finRange (n + 1)).foldlM (fun acc i ↦ do
          TimeM.tick 5
          pure (acc + (deltaMap p i - deltaMap p' i).natAbs)) 0 >>= fun S ↦ do
        TimeM.tick 1
        pure (S / 2) : TimeM ℕ ℕ) = ⟨zcntDist p p', 5 * (n + 1) + 1⟩) ∧
    ∀ p p' : Fin n → ℤ,
      IsLeast (Set.range fun r ↦ zcntDist r p + zcntDist r p') (zcntDist p p') ∧
        zcntDist p p + zcntDist p p' = zcntDist p p' ∧
        zcntDist p' p + zcntDist p' p' = zcntDist p p' := by
  have hzero (p p' : Fin n → ℤ) : zcntDist p p' = 0 ↔ p = p' := by
    have h := two_mul_zcntDist p p'
    constructor
    · intro hd
      rw [hd, Nat.cast_zero, mul_zero, eq_comm,
        Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _] at h
      exact deltaMap_injective (funext fun i ↦ sub_eq_zero.1 (abs_eq_zero.1 (h i
        (Finset.mem_univ i))))
    · rintro rfl
      simp only [sub_self, abs_zero, Finset.sum_const_zero] at h
      omega
  have hsymm (p p' : Fin n → ℤ) : zcntDist p p' = zcntDist p' p := by
    have h := two_mul_zcntDist p p'
    have h' := two_mul_zcntDist p' p
    simp_rw [abs_sub_comm (deltaMap p' _)] at h'
    omega
  have htri (p p' p'' : Fin n → ℤ) : zcntDist p p'' ≤ zcntDist p p' + zcntDist p' p'' := by
    have h := two_mul_zcntDist p p''
    have h₁ := two_mul_zcntDist p p'
    have h₂ := two_mul_zcntDist p' p''
    have hle : ∑ i, |deltaMap p i - deltaMap p'' i| ≤
        ∑ i, |deltaMap p i - deltaMap p' i| + ∑ i, |deltaMap p' i - deltaMap p'' i| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ abs_sub_le _ _ _
    omega
  refine ⟨⟨fun p _ ↦ sum_deltaMap p, deltaMap_injective.injOn, deltaMap_surjOn⟩, ?_, ?_, ?_,
    two_mul_zcntDist, hzero, hsymm, htri, ?_, ?_⟩
  · intro p p' s t b hst
    refine ⟨fun h ↦ h ▸ deltaMap_event hst b p, fun h ↦ deltaMap_injective ?_⟩
    rw [h, deltaMap_event hst]
  · intro p p' l hl
    refine ⟨fun h ↦ h ▸ deltaMap_foldr p l hl, fun h ↦ deltaMap_injective ?_⟩
    rw [h, deltaMap_foldr p l hl]
  · intro s t s' t' b b'
    funext p i
    simp only [Function.comp_apply, event]
    split_ifs <;> ring
  · intro p p'
    have h := two_mul_zcntDist p p'
    have hsum : ((∑ i, (deltaMap p i - deltaMap p' i).natAbs : ℕ) : ℤ) =
        ∑ i, |deltaMap p i - deltaMap p' i| := by
      push_cast
      simp
    rw [foldlM_tick, ← Fin.sum_univ_def]
    ext
    · simp only [TimeM.ret_bind, TimeM.ret_pure, zero_add]
      omega
    · simp
  · intro p p'
    refine ⟨⟨⟨p, ?_⟩, ?_⟩, ?_, ?_⟩
    · simp [(hzero p p).2 rfl]
    · rintro _ ⟨r, rfl⟩
      exact (htri p r p').trans (by rw [hsymm p r])
    · simp [(hzero p p).2 rfl]
    · simp [(hzero p' p').2 rfl, hsymm p' p]

end Cslib.Bioinformatics.Rearrangement.ZeroAgnosticCopyNumber
