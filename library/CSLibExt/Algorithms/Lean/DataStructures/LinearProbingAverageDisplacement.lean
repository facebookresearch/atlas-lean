/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DataStructures.LinearProbingAnalysis
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average displacement of linear probing in a fixed table

In a cyclic table of $N$ cells whose occupied cells form a set $S$, with $k \ge 1$ free cells,
the displacement from a cell is the number of occupied cells passed over, moving forward, before
the first free cell. For a start chosen uniformly at random, the expected displacement is
$\frac{1}{2N} \sum_f g_f (g_f + 1)$, where the $g_f$ are the numbers of occupied cells between
consecutive free cells. If $N = kx$, the expected displacement is at least $(x - 1)/2$, with
equality exactly when every gap is $x - 1$, which needs $x$ to be an integer; so even perfectly
spread free cells force an expected displacement of order $x$. Among integer gaps, the expected
displacement is smallest exactly when the gaps are as equal as possible.

## Main results

* `Cslib.Algorithms.Lean.LinearProbing.expect_displacement_eq`: the block formula.
* `Cslib.Algorithms.Lean.LinearProbing.sub_one_div_two_le_expect_displacement`: the lower bound
  $(x - 1)/2$.
* `Cslib.Algorithms.Lean.LinearProbing.expect_displacement_eq_sub_one_div_two_iff`: equality
  exactly when every gap is $x - 1$.
* `Cslib.Algorithms.Lean.LinearProbing.exists_nat_eq_of_expect_displacement_eq`: equality forces
  $x$ to be a natural number.
* `Cslib.Algorithms.Lean.LinearProbing.div_four_le_expect_displacement`: the lower bound $x/4$
  for $x \ge 2$.
* `Cslib.Algorithms.Lean.LinearProbing.balanced_le_expect_displacement`: the lower bound among
  integer gaps, attained exactly when the gaps are as equal as possible.

## Implementation notes

The displacement is `Cslib.Algorithms.Lean.LinearProbing.displacement`, the scan of a
linear-probing insertion or unsuccessful search. The free cells form the complement $S^c$, the
gap after a free cell $f$ is the displacement from the next cell, `finRotate N f`, and the
expectation is the average over all cells, `Finset.expect`.

## References

* S. Janson, *Asymptotic distribution for the cost of linear probing hashing*, Random Structures &
  Algorithms 19(3–4) (2001), 438–471, Section 7, equation (7.1) and the remark after it (not read;
  unverified).
-/

public section

open scoped BigOperators

namespace Cslib.Algorithms.Lean.LinearProbing

open Finset

variable {N : ℕ}

private theorem displacementAux_succ (S : Finset (Fin N)) (h : Fin N) (fuel : ℕ) :
    displacementAux S h (fuel + 1) =
      if h ∈ S then displacementAux S (finRotate N h) fuel + 1 else 0 :=
  rfl

private theorem displacementAux_succ_eq (S : Finset (Fin N)) (fuel : ℕ) :
    ∀ h : Fin N, (∃ t < fuel, (finRotate N)^[t] h ∉ S) →
      displacementAux S h (fuel + 1) = displacementAux S h fuel := by
  induction fuel with
  | zero => exact fun h ⟨t, ht, _⟩ => absurd ht (Nat.not_lt_zero t)
  | succ fuel ih =>
    intro h ⟨t, ht, hts⟩
    rw [displacementAux_succ S h (fuel + 1), displacementAux_succ S h fuel]
    by_cases hh : h ∈ S
    · simp only [hh, ↓reduceIte]
      rcases t with _ | t
      · exact absurd hh (by simpa using hts)
      · rw [ih (finRotate N h) ⟨t, by omega, by rwa [Function.iterate_succ_apply] at hts⟩]
    · simp only [hh, ↓reduceIte]

private theorem displacement_of_not_mem {m : ℕ} {S : Finset (Fin (m + 1))} {h : Fin (m + 1)}
    (hh : h ∉ S) : displacement S h = 0 := by
  rw [displacement, displacementAux_succ]
  simp only [hh, ↓reduceIte]

private theorem displacement_of_mem {m : ℕ} {S : Finset (Fin (m + 1))} (hS : Sᶜ.Nonempty)
    {h : Fin (m + 1)} (hh : h ∈ S) :
    displacement S h = displacement S (finRotate (m + 1) h) + 1 := by
  obtain ⟨e, he⟩ := hS
  rw [Finset.mem_compl] at he
  have key : (finRotate (m + 1))^[(e - h).val] h = e := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    simp
  have hne : (e - h).val ≠ 0 := by
    intro h0
    rw [Fin.val_eq_zero_iff, sub_eq_zero] at h0
    exact he (h0 ▸ hh)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hlt : (e - h).val < m + 1 := (e - h).isLt
  rw [ht, Function.iterate_succ_apply] at key
  unfold displacement
  rw [displacementAux_succ S h m,
    displacementAux_succ_eq S m (finRotate (m + 1) h) ⟨t, by omega, key ▸ he⟩]
  simp only [hh, ↓reduceIte]

private theorem sum_rotate (φ : Fin N → ℝ) : ∑ h, φ (finRotate N h) = ∑ h, φ h :=
  Equiv.sum_comp (finRotate N) φ

private theorem card_eq_sub (S : Finset (Fin N)) : (S.card : ℝ) = N - Sᶜ.card := by
  have h := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h
  have h' : ((S.card + Sᶜ.card : ℕ) : ℝ) = N := by rw [h]
  push_cast at h'
  linarith

private theorem sum_gap {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) :
    ∑ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) = N - Sᶜ.card := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fin.pos hS.choose).ne'
  have h0 : ∑ h, ((displacement S h : ℝ) - displacement S (finRotate (m + 1) h)) = 0 := by
    rw [Finset.sum_sub_distrib, sum_rotate (fun h => (displacement S h : ℝ)), sub_self]
  rw [← Finset.sum_add_sum_compl S] at h0
  have hin : ∀ h ∈ S, ((displacement S h : ℝ) - displacement S (finRotate (m + 1) h)) = 1 := by
    intro h hh
    rw [displacement_of_mem hS hh]
    push_cast
    ring
  have hout : ∀ f ∈ Sᶜ, ((displacement S f : ℝ) - displacement S (finRotate (m + 1) f)) =
      -(displacement S (finRotate (m + 1) f) : ℝ) := by
    intro f hf
    rw [displacement_of_not_mem (Finset.mem_compl.mp hf)]
    simp
  rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_neg_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, card_eq_sub] at h0
  linarith

private theorem two_mul_sum_displacement {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) :
    2 * ∑ h, (displacement S h : ℝ) =
      ∑ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) * (displacement S (finRotate N f) + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fin.pos hS.choose).ne'
  have h0 : ∑ h, ((displacement S h : ℝ) ^ 2 -
      (displacement S (finRotate (m + 1) h) : ℝ) ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, sum_rotate (fun h => (displacement S h : ℝ) ^ 2), sub_self]
  rw [← Finset.sum_add_sum_compl S] at h0
  have hin : ∀ h ∈ S, ((displacement S h : ℝ) ^ 2 -
      (displacement S (finRotate (m + 1) h) : ℝ) ^ 2) = 2 * (displacement S h : ℝ) - 1 := by
    intro h hh
    rw [displacement_of_mem hS hh]
    push_cast
    ring
  have hout : ∀ f ∈ Sᶜ, ((displacement S f : ℝ) ^ 2 -
      (displacement S (finRotate (m + 1) f) : ℝ) ^ 2) =
        -(displacement S (finRotate (m + 1) f) : ℝ) ^ 2 := by
    intro f hf
    rw [displacement_of_not_mem (Finset.mem_compl.mp hf)]
    simp
  rw [Finset.sum_congr rfl hin, Finset.sum_congr rfl hout, Finset.sum_neg_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_eq_sub] at h0
  have hzero : ∑ f ∈ Sᶜ, (displacement S f : ℝ) = 0 :=
    Finset.sum_eq_zero fun f hf => by
      rw [displacement_of_not_mem (Finset.mem_compl.mp hf)]
      simp
  have hsplit : ∑ h, (displacement S h : ℝ) = ∑ h ∈ S, (displacement S h : ℝ) := by
    rw [← Finset.sum_add_sum_compl S, hzero, add_zero]
  have hsq : ∑ f ∈ Sᶜ, (displacement S (finRotate (m + 1) f) : ℝ) *
      (displacement S (finRotate (m + 1) f) + 1) =
        ∑ f ∈ Sᶜ, (displacement S (finRotate (m + 1) f) : ℝ) ^ 2 +
          ∑ f ∈ Sᶜ, (displacement S (finRotate (m + 1) f) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hsplit, hsq, sum_gap hS]
  linarith

/-- **The expected displacement as a sum over the gaps.** In a cyclic table of $N$ cells whose
occupied cells form a set $S$ with at least one free cell, let $D(h)$ be the displacement from a
cell $h$, the number of occupied cells passed over, moving forward from $h$, before the first
free cell, and let $g_f = D(f + 1)$ be the gap after a free cell $f$, the number of occupied cells
between $f$ and the next free cell. Then the expected displacement from a uniformly random cell is
$\mathbb{E}[D] = \frac{1}{2N} \sum_{f \notin S} g_f (g_f + 1)$.

Source: derived here. The ATLAS roadmap page *Even perfectly spread free slots force $\Omega(x)$
scan length* states this formula and attributes it to S. Janson, *Asymptotic distribution for the
cost of linear probing hashing*, Random Structures & Algorithms 19(3–4) (2001), 438–471,
Section 7, equation (7.1) (not read; unverified). -/
theorem expect_displacement_eq {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) :
    𝔼 h, (displacement S h : ℝ) =
      (∑ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) * (displacement S (finRotate N f) + 1)) /
        (2 * N) := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos hS.choose).ne'
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, ← two_mul_sum_displacement hS]
  field_simp

private theorem two_mul_sub {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) {x : ℝ}
    (hx : (N : ℝ) = Sᶜ.card * x) :
    2 * N * (𝔼 h, (displacement S h : ℝ) - (x - 1) / 2) =
      ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - (x - 1)) ^ 2 := by
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos hS.choose).ne'
  have hE : 2 * N * 𝔼 h, (displacement S h : ℝ) =
      ∑ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) * (displacement S (finRotate N f) + 1) := by
    rw [expect_displacement_eq hS]
    field_simp
  have hsq : ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - (x - 1)) ^ 2 =
      ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) * (displacement S (finRotate N f) + 1) -
        (2 * x - 1) * displacement S (finRotate N f) + (x - 1) ^ 2) :=
    Finset.sum_congr rfl fun f _ => by ring
  rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, sum_gap hS]
  linear_combination hE + x * hx

/-- **Lower bound for perfectly spread free cells.** In a cyclic table of $N$ cells whose occupied
cells form a set $S$ with $k \ge 1$ free cells, let $D(h)$ be the displacement from a cell $h$, the
number of occupied cells passed over, moving forward from $h$, before the first free cell. If
$N = kx$ for a real number $x$, then the expected displacement from a uniformly random cell
satisfies $\mathbb{E}[D] \ge \frac{x - 1}{2}$.

Source: derived here, for the statement on the ATLAS roadmap page *Even perfectly spread free
slots force $\Omega(x)$ scan length*. -/
theorem sub_one_div_two_le_expect_displacement {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) {x : ℝ}
    (hx : (N : ℝ) = Sᶜ.card * x) : (x - 1) / 2 ≤ 𝔼 h, (displacement S h : ℝ) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos hS.choose)
  have h : 0 ≤ 2 * N * (𝔼 h, (displacement S h : ℝ) - (x - 1) / 2) := by
    rw [two_mul_sub hS hx]
    exact Finset.sum_nonneg fun f _ => sq_nonneg _
  have h' := (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < 2 * N)).mp h
  linarith

/-- **Equality case of the lower bound.** In a cyclic table of $N$ cells whose occupied cells form a
set $S$ with $k \ge 1$ free cells, let $D(h)$ be the displacement from a cell $h$, the number of
occupied cells passed over, moving forward from $h$, before the first free cell, and let
$g_f = D(f + 1)$ be the gap after a free cell $f$, the number of occupied cells between $f$ and the
next free cell. If $N = kx$ for a real number $x$, then the expected displacement from a uniformly
random cell is $\mathbb{E}[D] = \frac{x - 1}{2}$ exactly when $g_f = x - 1$ for every free cell $f$.

Source: derived here, for the statement on the ATLAS roadmap page *Even perfectly spread free
slots force $\Omega(x)$ scan length*. -/
theorem expect_displacement_eq_sub_one_div_two_iff {S : Finset (Fin N)} (hS : Sᶜ.Nonempty)
    {x : ℝ} (hx : (N : ℝ) = Sᶜ.card * x) :
    𝔼 h, (displacement S h : ℝ) = (x - 1) / 2 ↔
      ∀ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) = x - 1 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos hS.choose)
  have h := two_mul_sub hS hx
  constructor
  · intro hE
    have hzero : ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - (x - 1)) ^ 2 = 0 := by
      rw [← h, hE]
      ring
    intro f hf
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun f _ => sq_nonneg _).mp hzero f hf
    have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq
    linarith
  · intro hall
    have hzero : ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - (x - 1)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun f hf => by rw [hall f hf]; ring
    rw [hzero] at h
    have := (mul_eq_zero.mp h).resolve_left (by positivity)
    linarith

/-- **Equality needs an integer ratio.** In a cyclic table of $N$ cells whose occupied cells form a
set $S$ with $k \ge 1$ free cells, let $D(h)$ be the displacement from a cell $h$, the number of
occupied cells passed over, moving forward from $h$, before the first free cell. If $N = kx$ for a
real number $x$ and the expected displacement from a uniformly random cell is
$\mathbb{E}[D] = \frac{x - 1}{2}$, then $x$ is a natural number.

Source: derived here, for the statement on the ATLAS roadmap page *Even perfectly spread free
slots force $\Omega(x)$ scan length*. -/
theorem exists_nat_eq_of_expect_displacement_eq {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) {x : ℝ}
    (hx : (N : ℝ) = Sᶜ.card * x) (h : 𝔼 h, (displacement S h : ℝ) = (x - 1) / 2) :
    ∃ m : ℕ, x = m := by
  obtain ⟨f, hf⟩ := hS
  refine ⟨displacement S (finRotate N f) + 1, ?_⟩
  have := (expect_displacement_eq_sub_one_div_two_iff ⟨f, hf⟩ hx).mp h f hf
  push_cast
  linarith

/-- **Displacement of order $x$.** In a cyclic table of $N$ cells whose occupied cells form a set
$S$ with $k \ge 1$ free cells, let $D(h)$ be the displacement from a cell $h$, the number of
occupied cells passed over, moving forward from $h$, before the first free cell. If $N = kx$ for a
real number $x \ge 2$, then the expected displacement from a uniformly random cell satisfies
$\mathbb{E}[D] \ge \frac{x}{4}$.

Source: derived here, for the statement on the ATLAS roadmap page *Even perfectly spread free
slots force $\Omega(x)$ scan length*. -/
theorem div_four_le_expect_displacement {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) {x : ℝ}
    (hx : (N : ℝ) = Sᶜ.card * x) (h2 : 2 ≤ x) : x / 4 ≤ 𝔼 h, (displacement S h : ℝ) := by
  have := sub_one_div_two_le_expect_displacement hS hx
  linarith

/-- **Balanced gaps minimize the expected displacement.** In a cyclic table of $N$ cells whose
occupied cells form a set $S$ with $k \ge 1$ free cells, let $D(h)$ be the displacement from a cell
$h$, the number of occupied cells passed over, moving forward from $h$, before the first free cell,
let $g_f = D(f + 1)$ be the gap after a free cell $f$, the number of occupied cells between $f$ and
the next free cell, and let $q$ and $r$ be the quotient and the remainder of $N - k$ divided by $k$.
Then the expected displacement from a uniformly random cell satisfies
$\mathbb{E}[D] \ge \frac{kq(q + 1) + 2r(q + 1)}{2N}$, with equality exactly when $g_f$ is $q$ or
$q + 1$ for every free cell $f$, that is, when the gaps are as equal as possible.

Source: derived here. The ATLAS roadmap page *Even perfectly spread free slots force $\Omega(x)$
scan length* attributes the minimization at equal block lengths to S. Janson, *Asymptotic
distribution for the cost of linear probing hashing*, Random Structures & Algorithms 19(3–4)
(2001), 438–471, Section 7, the remark after equation (7.1) (not read; unverified). -/
theorem balanced_le_expect_displacement {S : Finset (Fin N)} (hS : Sᶜ.Nonempty) {q r : ℕ}
    (hq : q = (N - Sᶜ.card) / Sᶜ.card) (hr : r = (N - Sᶜ.card) % Sᶜ.card) :
    ((Sᶜ.card * q * (q + 1) + 2 * r * (q + 1) : ℕ) : ℝ) / (2 * N) ≤
        𝔼 h, (displacement S h : ℝ) ∧
      (𝔼 h, (displacement S h : ℝ) =
          ((Sᶜ.card * q * (q + 1) + 2 * r * (q + 1) : ℕ) : ℝ) / (2 * N) ↔
        ∀ f ∈ Sᶜ, displacement S (finRotate N f) = q ∨ displacement S (finRotate N f) = q + 1) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (Fin.pos hS.choose)
  have hk : Sᶜ.card ≤ N := (Finset.card_le_univ Sᶜ).trans_eq (Fintype.card_fin N)
  have hqr : (Sᶜ.card : ℝ) * q + r = N - Sᶜ.card := by
    have h := Nat.div_add_mod (N - Sᶜ.card) Sᶜ.card
    rw [← hq, ← hr] at h
    have h' : ((Sᶜ.card * q + r : ℕ) : ℝ) = ((N - Sᶜ.card : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub hk] at h'
    linarith
  have hterm : ∀ f ∈ Sᶜ, 0 ≤ ((displacement S (finRotate N f) : ℝ) - q) *
      ((displacement S (finRotate N f) : ℝ) - q - 1) := by
    intro f _
    rcases le_or_gt (displacement S (finRotate N f)) q with h | h
    · have h' : (displacement S (finRotate N f) : ℝ) ≤ q := by exact_mod_cast h
      nlinarith
    · have h' : (q : ℝ) + 1 ≤ displacement S (finRotate N f) := by exact_mod_cast h
      nlinarith
  have hdiff : ∑ f ∈ Sᶜ, (displacement S (finRotate N f) : ℝ) *
      (displacement S (finRotate N f) + 1) - ((Sᶜ.card * q * (q + 1) + 2 * r * (q + 1) : ℕ) : ℝ) =
        ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - q) *
          ((displacement S (finRotate N f) : ℝ) - q - 1) := by
    have hsq : ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - q) *
        ((displacement S (finRotate N f) : ℝ) - q - 1) =
          ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) * (displacement S (finRotate N f) + 1) -
            (2 * q + 2) * displacement S (finRotate N f) + q * (q + 1)) :=
      Finset.sum_congr rfl fun f _ => by ring
    rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, sum_gap hS]
    push_cast
    linear_combination (-(2 * (q : ℝ) + 2)) * hqr
  have hnonneg : 0 ≤ ∑ f ∈ Sᶜ, ((displacement S (finRotate N f) : ℝ) - q) *
      ((displacement S (finRotate N f) : ℝ) - q - 1) :=
    Finset.sum_nonneg hterm
  rw [expect_displacement_eq hS]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right (by positivity)]
    linarith
  · rw [div_left_inj₀ (by positivity), ← sub_eq_zero, hdiff,
      Finset.sum_eq_zero_iff_of_nonneg hterm]
    refine forall₂_congr fun f _ => ?_
    rw [mul_eq_zero, sub_eq_zero, sub_sub, sub_eq_zero]
    norm_cast

end Cslib.Algorithms.Lean.LinearProbing
