/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.KaprekarTwoMaximalCycles
import Mathlib.Data.Fintype.Fin
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Odd bases with a unique terminal Kaprekar cycle

For odd $B \ge 3$, all periodic four-digit Kaprekar states belong to a single orbit exactly
when $B$ is $3$, $5$ or $7$. In these bases three iterations suffice to enter the respective
cycles. For odd $9 \le B \le 17$ we exhibit two distinct cycles. For larger odd bases the
lower bound on states of projective-order period rules out a single orbit.

## References

* Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar Dynamics in
  Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7, pp. 1–21,
  Corollary 27(ii) (p. 17), using Corollary 27(i) for $B > 17$.
* A. Kay and K. Downes-Ward, *Fixed points and cycles of the Kaprekar transformation: 1. Odd
  bases*, Journal of Integer Sequences 25 (2022), Article 22.6.7, cited for bases $5$ and $7$
  in the proof of Corollary 27(ii).
* A. Yamagami and Y. Matsui, *On 3-adic Kaprekar loops*, JP Journal of Algebra, Number Theory
  and Applications 40 (2018), pp. 957–1028, cited for base $3$ in the proof of Corollary 27(ii).
-/

namespace MetaMathlibExt

open Function

private abbrev UniqueCycle (B : ℕ) : Prop :=
  ∃ c ∈ kaprekarFourDigitStates B, c ∈ periodicPts (kaprekarFourDigitStep B) ∧
    ∀ d ∈ kaprekarFourDigitStates B, d ∈ periodicPts (kaprekarFourDigitStep B) →
      ∃ k, (kaprekarFourDigitStep B)^[k] c = d

-- A periodic point that lands on the chosen orbit after three steps is already on that orbit.
private theorem unique_of_enters {B l : ℕ} {c : ℕ × ℕ}
    (hc : c ∈ kaprekarFourDigitStates B) (hl : 0 < l)
    (hloop : (kaprekarFourDigitStep B)^[l] c = c)
    (henter : ∀ d ∈ kaprekarFourDigitStates B,
      ∃ j : Fin l, (kaprekarFourDigitStep B)^[3] d = (kaprekarFourDigitStep B)^[j.val] c) :
    UniqueCycle B := by
  refine ⟨c, hc, mk_mem_periodicPts hl hloop, fun d hd hp => ?_⟩
  obtain ⟨j, hj⟩ := henter d hd
  obtain ⟨n, hn, hperiod⟩ := mem_periodicPts.mp hp
  have hle : 3 ≤ n * 3 := by omega
  refine ⟨n * 3 - 3 + j.val, ?_⟩
  rw [iterate_add_apply, ← hj, ← iterate_add_apply, Nat.sub_add_cancel hle]
  exact (hperiod.mul_const 3).eq

-- Check disjointness by testing just one full period of the first representative.
private theorem not_unique_of_two_cycles {B l m : ℕ} {c d : ℕ × ℕ}
    (hc : c ∈ kaprekarFourDigitStates B) (hd : d ∈ kaprekarFourDigitStates B)
    (hl : 0 < l) (hm : 0 < m) (hloop : (kaprekarFourDigitStep B)^[l] c = c)
    (hloop' : (kaprekarFourDigitStep B)^[m] d = d)
    (hsep : ∀ j : Fin l, (kaprekarFourDigitStep B)^[j.val] c ≠ d) : ¬ UniqueCycle B := by
  rintro ⟨x, -, hx, hall⟩
  have hc' : c ∈ periodicPts (kaprekarFourDigitStep B) := mk_mem_periodicPts hl hloop
  have hd' : d ∈ periodicPts (kaprekarFourDigitStep B) := mk_mem_periodicPts hm hloop'
  obtain ⟨k, hk⟩ := hall c hc hc'
  have hmem := (mem_periodicOrbit_iff hx).mpr (hall d hd hd')
  rw [← periodicOrbit_apply_iterate_eq hx k, hk] at hmem
  obtain ⟨j, hj⟩ := (mem_periodicOrbit_iff hc').mp hmem
  have hperiod : IsPeriodicPt (kaprekarFourDigitStep B) l c := hloop
  exact hsep ⟨j % l, Nat.mod_lt _ hl⟩ ((hperiod.iterate_mod_apply j).trans hj)

private theorem not_unique_of_large_base {B : ℕ} (hB : Odd B) (hB17 : 17 < B) :
    ¬ UniqueCycle B := by
  classical
  rintro ⟨c, -, hc, hall⟩
  let f := kaprekarFourDigitStep B
  let L := projectiveOrderTwo B
  let S := (kaprekarFourDigitStates B).filter fun d => minimalPeriod f d = L
  have : NeZero B := ⟨by omega⟩
  have hL : 0 < L := by
    exact (by decide : 0 < 5).trans_le (five_le_projectiveOrderTwo hB hB17)
  have hS : 2 * L ≤ S.card := two_mul_projectiveOrderTwo_le_card_kaprekar_cycles B hB hB17
  have mem_periodic {d : ℕ × ℕ} (hd : d ∈ S) : d ∈ periodicPts f := by
    have hdL := (Finset.mem_filter.mp hd).2
    exact minimalPeriod_pos_iff_mem_periodicPts.mp (hdL ▸ hL)
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨k, hk⟩ := hall d (Finset.mem_filter.mp hd).1 (mem_periodic hd)
  have hcL : minimalPeriod f c = L := by
    rw [← minimalPeriod_apply_iterate hc k, hk]
    exact (Finset.mem_filter.mp hd).2
  have hc' : IsPeriodicPt f L c := hcL ▸ isPeriodicPt_minimalPeriod f c
  let orbit := (Finset.univ : Finset (Fin L)).image fun i => f^[i.val] c
  have hsub : S ⊆ orbit := by
    intro e he
    obtain ⟨j, hj⟩ := hall e (Finset.mem_filter.mp he).1 (mem_periodic he)
    exact Finset.mem_image.mpr ⟨⟨j % L, Nat.mod_lt _ hL⟩, Finset.mem_univ _,
      (hc'.iterate_mod_apply j).trans hj⟩
  have hbound : S.card ≤ L :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))
  omega

-- Normalize the concrete digit differences, using the public equations for insertion sort.
local macro "check_kaprekar_orbit" : tactic =>
  `(tactic| simp [iterate_succ_apply', kaprekarFourDigitStep, List.insertionSort_cons,
    List.orderedInsert_cons])

-- The only entry tables are in bases 3, 5 and 7, with cycle indices bounded by 3.
local macro "check_kaprekar_entry" : tactic =>
  `(tactic|
    (rintro ⟨a, b⟩ hab
     obtain ⟨ha, hB, hb⟩ := mem_fourDigitStates.mp hab
     change 1 ≤ a at ha
     change a < _ at hB
     change b ≤ a at hb
     interval_cases a <;> interval_cases b <;>
      first
      | refine ⟨0, ?_⟩; check_kaprekar_orbit; done
      | refine ⟨1, ?_⟩; check_kaprekar_orbit; done
      | refine ⟨2, ?_⟩; check_kaprekar_orbit; done))

/-- **Odd bases with a unique Kaprekar cycle.** Let $B \ge 3$ be odd, let $K_B$ be the
four-digit Kaprekar map and $X_B$ its state space. There is a point $c \in X_B$, periodic for
$K_B$, whose forward orbit $\{K_B^k(c) : k \ge 0\}$ contains every point of $X_B$ that is
periodic for $K_B$, if and only if $B \in \{3, 5, 7\}$.

That is, $K_B$ has a unique terminal cycle on $X_B$ exactly when $B$ is $3$, $5$ or $7$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Corollary 27 (ii) (`jis-2026-26.4.7-cor-27`). -/
public theorem kaprekar_unique_cycle_iff (B : ℕ) (hB : Odd B) (hB3 : 3 ≤ B) :
    (∃ c ∈ kaprekarFourDigitStates B, c ∈ Function.periodicPts (kaprekarFourDigitStep B) ∧
      ∀ d ∈ kaprekarFourDigitStates B, d ∈ Function.periodicPts (kaprekarFourDigitStep B) →
        ∃ k, (kaprekarFourDigitStep B)^[k] c = d) ↔
      B = 3 ∨ B = 5 ∨ B = 7 := by
  change UniqueCycle B ↔ _
  by_cases hlarge : 17 < B
  · exact iff_of_false (not_unique_of_large_base hB hlarge) (by omega)
  have hsmall : B = 3 ∨ B = 5 ∨ B = 7 ∨ B = 9 ∨ B = 11 ∨ B = 13 ∨ B = 15 ∨ B = 17 := by
    obtain ⟨n, hn⟩ := hB
    omega
  rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true (unique_of_enters (c := (1, 1)) (l := 2)
      (by decide) (by decide) (by check_kaprekar_orbit) (by check_kaprekar_entry)) (by decide)
  · exact iff_of_true (unique_of_enters (c := (3, 1)) (l := 1)
      (by decide) (by decide) (by check_kaprekar_orbit) (by check_kaprekar_entry)) (by decide)
  · exact iff_of_true (unique_of_enters (c := (3, 1)) (l := 3)
      (by decide) (by decide) (by check_kaprekar_orbit) (by check_kaprekar_entry)) (by decide)
  · exact iff_of_false (not_unique_of_two_cycles (c := (3, 1)) (d := (5, 1)) (l := 3) (m := 3)
      (by decide) (by decide) (by decide) (by decide)
      (by check_kaprekar_orbit) (by check_kaprekar_orbit)
      (by intro j; fin_cases j <;> check_kaprekar_orbit)) (by decide)
  · exact iff_of_false (not_unique_of_two_cycles (c := (3, 1)) (d := (5, 1)) (l := 5) (m := 5)
      (by decide) (by decide) (by decide) (by decide)
      (by check_kaprekar_orbit) (by check_kaprekar_orbit)
      (by intro j; fin_cases j <;> check_kaprekar_orbit)) (by decide)
  · exact iff_of_false (not_unique_of_two_cycles (c := (3, 1)) (d := (5, 1)) (l := 6) (m := 3)
      (by decide) (by decide) (by decide) (by decide)
      (by check_kaprekar_orbit) (by check_kaprekar_orbit)
      (by intro j; fin_cases j <;> check_kaprekar_orbit)) (by decide)
  · exact iff_of_false (not_unique_of_two_cycles (c := (3, 1)) (d := (5, 1)) (l := 4) (m := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by check_kaprekar_orbit) (by check_kaprekar_orbit)
      (by intro j; fin_cases j <;> check_kaprekar_orbit)) (by decide)
  · exact iff_of_false (not_unique_of_two_cycles (c := (3, 1)) (d := (5, 1)) (l := 4) (m := 4)
      (by decide) (by decide) (by decide) (by decide)
      (by check_kaprekar_orbit) (by check_kaprekar_orbit)
      (by intro j; fin_cases j <;> check_kaprekar_orbit)) (by decide)

end MetaMathlibExt
