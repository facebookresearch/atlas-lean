/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ClosureWeights
import Mathlib.Tactic

/-!
# Induction on the missing mass

Assume `Bounds W K c d ε`, `W ≥ 3`, `1000 ≤ K ≤ J`, `c > 0`, `d = c/1000`,
`ε = d⁴ c²/50000000` and `ε² J ≥ 2`. For a finite set closed under prime sums of distinct
triples and containing all primes through `W (10 J) + W`, induct on the prefix length `L` to
bound the missing mass in every reduced class by `d L`. An earlier prefix supplies the third
inputs.
-/

open Finset

namespace MathlibExt.NumberTheory.PrimeClosure

variable {W K J b N : ℕ} {c d ε : ℝ} {S : Finset ℕ}

private theorem submass (hc : 0 < c) {I : Finset ℕ}
    (hi : ∀ n ∈ I, n < N) (h : ∑ n ∈ range N, missing S c W b n ≤ d * N) :
    ∑ n ∈ I, missing S c W b n ≤ d * N :=
  (sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (hi n hn))
    (fun n _ _ => (missing_bounds hc.le S W b n).1)).trans h

/-- Assume `Bounds W K c d ε`, a reduced class `b` modulo `W`, `K ≥ 1000`,
`K ≤ ⌊7N/10⌋`, and `d = c/1000` for `c > 0`. At most `d N` missing
mass through `n < N` leaves at least `d N` retained in the third window. -/
public theorem Bounds.third_mass (H : Bounds W K c d ε) (hc : 0 < c) (hd : d = c / 1000)
    (hb : Reduced W b) (hk : 1000 ≤ K) (hn : K ≤ 7 * N / 10)
    (hm : ∑ n ∈ range N, missing S c W b n ≤ d * N) :
    d * N ≤ ∑ n ∈ third N, retained S c W b n := by
  let A := 7 * N / 10
  let B := 8 * N / 10
  have ha : K ≤ A := hn
  have hab : A ≤ B := by unfold A B; omega
  have ht := submass (I := third N) hc (by
    intro n hn
    have := (mem_Ico.mp hn).2
    omega) hm
  have h₁ : (10 : ℝ) * A ≤ 7 * N := by exact_mod_cast (show 10 * A ≤ 7 * N by unfold A; omega)
  have h₂ : 8 * (N : ℝ) ≤ 10 * B + 9 := by
    exact_mod_cast (show 8 * N ≤ 10 * B + 9 by unfold B; omega)
  have h₃ : (1000 : ℝ) ≤ N := by exact_mod_cast (show 1000 ≤ N by omega)
  have h₄ : 2 * d * N ≤ 99 / 100 * c * B - 101 / 100 * c * A := by
    rw [hd]
    linarith [mul_le_mul_of_nonneg_left h₁ hc.le, mul_le_mul_of_nonneg_left h₂ hc.le,
      mul_le_mul_of_nonneg_left h₃ hc.le]
  simp only [retained, sum_sub_distrib]
  apply le_sub_iff_add_le.mpr
  refine le_trans (by linarith : d * N + (∑ n ∈ third N, missing S c W b n) ≤ 2 * d * N)
    (h₄.trans ?_)
  rw [third, sum_Ico_eq_sub _ hab]
  exact sub_le_sub (H.mass b hb B (ha.trans hab)).1 (H.mass b hb A ha).2

/-- Assume `Bounds` with `W ≥ 3`, `1000 ≤ K ≤ J`, `c > 0`,
`d = c/1000`, `ε = d⁴ c²/50000000`, and `ε² J ≥ 2`. If a finite set
is closed under prime sums of three distinct members and contains
all primes through `W (10 J) + W`, the missing mass in every reduced
class in the first `L` indices is at most `d L`. -/
public theorem Bounds.missing_mass (H : Bounds W K c d ε) (hc : 0 < c) (hd : d = c / 1000)
    (he : ε = d ^ 4 * c ^ 2 / 50000000) (hw : 3 ≤ W) (hk : 1000 ≤ K) (hj : K ≤ J)
    (hε : 2 ≤ ε ^ 2 * J) (hs : ClosedSums S)
    (hseed : ∀ p ≤ W * (10 * J) + W, p.Prime → p ∈ S) :
    ∀ L b : ℕ, Reduced W b → ∑ n ∈ range L, missing S c W b n ≤ d * L := by
  have hd₀ : 0 < d := by rw [hd]; positivity
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro b hb
    rcases le_or_gt L (10 * J) with hl | hl
    · have hz (n) (hn : n ∈ range L) : missing S c W b n = 0 := by
        by_contra hne
        obtain ⟨hp, hnot⟩ := missing_support hne
        exact hnot (hseed _ (Nat.add_le_add
          (Nat.mul_le_mul_left W ((mem_range.mp hn).le.trans hl)) hb.2.1.le) hp)
      rw [sum_eq_zero hz]
      positivity
    let N := 2 * (5 * L / 23) + 3
    let A := 22 * N / 10
    have hn : J ≤ N := by unfold N; omega
    have hn₀ : 0 < N := by omega
    let : NeZero N := ⟨hn₀.ne'⟩
    have hn₁ : N < L := by unfold N; omega
    have hA : 20 * A + N ≤ 20 * L := by unfold A N; omega
    have ha : A < L := by omega
    have hl' : 10 * L ≤ 23 * N := by unfold N; omega
    have hodd : N.Coprime 2 := by
      rw [Nat.coprime_two_right]
      exact ⟨5 * L / 23 + 1, by unfold N; omega⟩
    have hb' : Reduced W (W - b) := ⟨Nat.sub_pos_of_lt hb.2.1,
      Nat.sub_lt (by omega) hb.1, (Nat.coprime_self_sub_left hb.2.1.le).mpr hb.2.2⟩
    have h₁ := submass (I := inputs N) hc (by
      intro n h
      have := (mem_Ico.mp h).2
      omega) (ih N hn₁ b hb)
    have h₂ := H.third_mass hc hd hb' hk
      (by unfold N; omega : K ≤ 7 * N / 10) (ih N hn₁ _ hb')
    have h₃ := H.closed_step hc hd he hk (hj.trans hn)
      (hε.trans (by gcongr)) hodd hl' hw hb hs h₁ h₂
    have ht : (20 : ℝ) * A + N ≤ 20 * L := by exact_mod_cast hA
    rw [output, sum_Ico_eq_sub _ ha.le] at h₃
    linarith [ih A ha b hb, mul_le_mul_of_nonneg_left ht hd₀.le]

end MathlibExt.NumberTheory.PrimeClosure
