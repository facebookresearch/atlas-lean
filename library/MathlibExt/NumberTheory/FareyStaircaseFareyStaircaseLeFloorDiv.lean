/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.FareyStaircase
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Defs
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Monovary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Bounds comparing the Farey staircase with `⌊nx⌋/n`

For `n ≥ 1` and `x : ℝ`, `MetaMathlibExt.fareyStaircase_le_floor_div` states that the Farey
staircase `A_n(x)` satisfies `A_n(x) ≤ ⌊nx⌋/n ≤ A_n(x) + (log n)/n`.

Statements from David Harry Richman, *Lower Rational Approximations and Farey Staircases*,
INTEGERS 24 (2024), Article A37 (primary text: arXiv:2303.02935).
-/

namespace MetaMathlibExt

@[expose] public section

private noncomputable def fgap (n : ℕ) (x : ℝ) : ℝ :=
  (⌊(n : ℝ) * x⌋ : ℝ) - ∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x⌋ : ℝ) / k

private theorem fgap_add_intCast (n : ℕ) (x : ℝ) (m : ℤ) :
    fgap n (x + m) = fgap n x := by
  unfold fgap
  have hfloor (k : ℕ) : (⌊(k : ℝ) * (x + m)⌋ : ℝ) = ⌊(k : ℝ) * x⌋ + (k : ℝ) * m := by
    rw [mul_add, show (k : ℝ) * m = ((k * m : ℤ) : ℝ) by push_cast; ring, Int.floor_add_intCast,
      Int.cast_add]
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) n,
      (⌊(k : ℝ) * (x + m)⌋ : ℝ) / k = (⌊(k : ℝ) * x⌋ : ℝ) / k + m := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by grind)
    rw [hfloor, add_div, mul_div_cancel_left₀ _ hk0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hfloor]
  simp

private theorem fgap_eq_fgap_fract (n : ℕ) (x : ℝ) : fgap n x = fgap n (Int.fract x) := by
  have hx : x = Int.fract x + ⌊x⌋ := by
    have h := Int.floor_add_fract x
    linarith
  conv_lhs => rw [hx]
  exact fgap_add_intCast n (Int.fract x) ⌊x⌋

private theorem floor_eq_of_max {n d : ℕ} {x : ℝ} (hd1 : 1 ≤ d)
    (hdmax : ∀ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x⌋ : ℝ) / k ≤ (⌊(d : ℝ) * x⌋ : ℝ) / d)
    {k : ℕ} (hk : k ∈ Finset.Icc (1 : ℕ) n) :
    ⌊(k : ℝ) * ((⌊(d : ℝ) * x⌋ : ℝ) / d)⌋ = ⌊(k : ℝ) * x⌋ := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  apply le_antisymm
  · have hx_le : (⌊(d : ℝ) * x⌋ : ℝ) / d ≤ x := (div_le_iff₀' hdpos).mpr (Int.floor_le _)
    exact Int.floor_le_floor (by gcongr)
  · rw [Int.le_floor, ← div_le_iff₀' hkpos]
    exact hdmax k hk

private theorem fgap_eq_of_floor_eq {n : ℕ} {x x' : ℝ} (hn : 1 ≤ n)
    (h : ∀ k ∈ Finset.Icc (1 : ℕ) n, ⌊(k : ℝ) * x'⌋ = ⌊(k : ℝ) * x⌋) :
    fgap n x' = fgap n x := by
  unfold fgap
  have hn_mem : n ∈ Finset.Icc (1 : ℕ) n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have h_n : (⌊(n : ℝ) * x'⌋ : ℝ) = (⌊(n : ℝ) * x⌋ : ℝ) := by rw [h n hn_mem]
  have h_sum : ∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x'⌋ : ℝ) / k
      = ∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x⌋ : ℝ) / k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [h k hk]
  rw [h_n, h_sum]

/-- For a natural number `n ≥ 1` and a real `x`, some `d` with `1 ≤ d ≤ n` maximises
`⌊k * x⌋ / k` over all `k` in `Icc 1 n`. -/
private theorem exists_max_floor_div {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧
      ∀ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x⌋ : ℝ) / k ≤ (⌊(d : ℝ) * x⌋ : ℝ) / d := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image (Finset.Icc (1 : ℕ) n)
    (fun k => (⌊(k : ℝ) * x⌋ : ℝ) / k) (Finset.nonempty_Icc.mpr hn)
  exact ⟨d, (Finset.mem_Icc.mp hd).1, (Finset.mem_Icc.mp hd).2, hmax⟩

/-- For natural numbers `p` and `d` with `d ≥ 1`, the real number `d * (p / d)` equals its own
floor. -/
private theorem mul_div_eq_floor {d : ℕ} (hd1 : 1 ≤ d) (p : ℕ) :
    (d : ℝ) * ((p : ℝ) / d) = (⌊(d : ℝ) * ((p : ℝ) / d)⌋ : ℝ) := by
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)), Int.floor_natCast, Int.cast_natCast]

/-- For an additive commutative monoid `M`, a function `F : ℕ → M`, and naturals `a`, `m`, and
`n` with `a ≤ m + 1` and `m ≤ n`, the sum of `F` over `Icc a n` equals its sum over `Icc a m` plus
its sum over `Icc (m + 1) n`. -/
private theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) {a m n : ℕ}
    (ha : a ≤ m + 1) (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc a n, F k = ∑ k ∈ Finset.Icc a m, F k + ∑ k ∈ Finset.Icc (m + 1) n, F k := by
  rw [← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  exact (Finset.sum_Ico_consecutive F ha (by omega)).symm

private theorem fgap_le_of_int_mul {n m : ℕ} {x : ℝ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hint : (m : ℝ) * x = (⌊(m : ℝ) * x⌋ : ℝ))
    (ih : fgap m x ≤ ∑ k ∈ Finset.Icc (2 : ℕ) m, (1 : ℝ) / k) :
    fgap n x ≤ ∑ k ∈ Finset.Icc (2 : ℕ) n, (1 : ℝ) / k := by
  have hterm : ∀ k ∈ Finset.Icc (m + 1) n, x - (1 : ℝ) / k ≤ (⌊(k : ℝ) * x⌋ : ℝ) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by grind)
    rw [le_div_iff₀ hk0, sub_mul, div_mul_cancel₀ _ hk0.ne', mul_comm x]
    exact (Int.sub_one_lt_floor _).le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_add_right,
    nsmul_eq_mul, Nat.cast_sub hmn] at hsum
  unfold fgap at ih ⊢
  rw [sum_Icc_split _ (by omega) hmn, sum_Icc_split (fun k : ℕ => (1 : ℝ) / k) (by omega) hmn]
  linarith [Int.floor_le ((n : ℝ) * x)]

private theorem fgap_eq_sum_fract_of_int_mul {d : ℕ} {x : ℝ}
    (hint : (d : ℝ) * x = (⌊(d : ℝ) * x⌋ : ℝ)) :
    fgap d x = ∑ k ∈ Finset.Icc (1 : ℕ) d, Int.fract ((k : ℝ) * x) / k := by
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) d,
      (⌊(k : ℝ) * x⌋ : ℝ) / k = x - Int.fract ((k : ℝ) * x) / k := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by grind)
    rw [← Int.self_sub_fract, sub_div, mul_div_cancel_left₀ _ hk0]
  rw [fgap, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← hint]
  simp

private theorem monovary_one_div_succ_sub {d : ℕ} (hd1 : 1 ≤ d) :
    Monovary (fun i : Fin d => (1 : ℝ) / (i.val + 1))
      (fun i : Fin d => ((d - 1 - i.val : ℕ) : ℝ) / d) := by
  intro i j hij
  simp only at hij ⊢
  have hi := i.isLt
  have hj := j.isLt
  have hdpos : (0 : ℝ) < d := by
    have : (0 : ℕ) < d := by omega
    exact_mod_cast this
  have h1 : (d - 1 - i.val : ℕ) < d - 1 - j.val := by
    have h2 : ((d - 1 - i.val : ℕ) : ℝ) < ((d - 1 - j.val : ℕ) : ℝ) := by
      have h3 := (div_lt_div_iff_of_pos_right hdpos).mp hij
      exact h3
    exact_mod_cast h2
  have hji : j.val < i.val := by omega
  have hle : (j.val : ℝ) + 1 ≤ (i.val : ℝ) + 1 := by
    have : j.val + 1 ≤ i.val + 1 := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le hpos hle

private theorem sum_sub_div_eq_harmonic {d : ℕ} (hd1 : 1 ≤ d) :
    ∑ k ∈ Finset.Icc (1 : ℕ) d, (((d - k : ℕ) : ℝ) / d / k)
      = ∑ k ∈ Finset.Icc (2 : ℕ) d, (1 : ℝ) / k := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) d,
      (((d - k : ℕ) : ℝ) / d / k) = (1 : ℝ) / k - 1 / d := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hk.2]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_Icc_split (fun k : ℕ => (1 : ℝ) / k) (by decide) hd1]
  simp [hd0]

private theorem fgap_le_of_coprime {d p : ℕ} (hd1 : 1 ≤ d)
    (hcop : Nat.Coprime p d) :
    fgap d ((p : ℝ) / d) ≤ ∑ k ∈ Finset.Icc (2 : ℕ) d, (1 : ℝ) / k := by
  have hd0 : 0 < d := by omega
  have hshift (F : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 d, F k = ∑ i : Fin d, F (i.val + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1)) d, Finset.range_eq_Ico,
      Finset.sum_Ico_add' F 0 d 1, Finset.Ico_add_one_right_eq_Icc]
  let H : Fin d → Fin d := fun i => ⟨(i.val + 1) * p % d, Nat.mod_lt _ hd0⟩
  have hH_inj : Function.Injective H := by
    intro a b hab
    have hval : (a.val + 1) * p ≡ (b.val + 1) * p [MOD d] := congrArg Fin.val hab
    have hmod := Nat.ModEq.add_right_cancel' 1 (hval.cancel_right_of_coprime hcop.symm)
    exact Fin.ext (hmod.eq_of_lt_of_lt a.isLt b.isLt)
  let f : Fin d → ℝ := fun i => 1 / (i.val + 1)
  let g : Fin d → ℝ := fun i => (i.rev.val : ℝ) / d
  -- In the decreasing list g, the fraction (H i)/d occurs at the reverse index of H i.
  let σ := (Equiv.ofBijective H (Finite.injective_iff_bijective.mp hH_inj)).trans Fin.revPerm
  have hmono : Monovary f g := by
    simpa only [f, g, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1] using
      monovary_one_div_succ_sub hd1
  rw [fgap_eq_sum_fract_of_int_mul (mul_div_eq_floor hd1 p), hshift]
  calc
    _ = ∑ i : Fin d, f i * g (σ i) := by
      apply Fintype.sum_congr
      intro i
      have hrev : (σ i).rev = H i := Fin.rev_rev _
      rw [← mul_div_assoc, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod]
      simp only [f, g, hrev, H, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ∑ i : Fin d, f i * g i := hmono.sum_mul_comp_perm_le_sum_mul
    _ = _ := by
      rw [← sum_sub_div_eq_harmonic hd1, hshift]
      apply Fintype.sum_congr
      intro i
      simp only [f, g, Fin.val_rev, Nat.cast_add, Nat.cast_one]
      ring

private theorem sum_floor_div_le_floor (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) n, (⌊(k : ℝ) * x⌋ : ℝ) / k ≤ (⌊(n : ℝ) * x⌋ : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨d, hd1, hdn, hd_max⟩ := exists_max_floor_div hn x
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsecond : ∑ k ∈ Finset.Icc (n - d + 1) n, (⌊(k : ℝ) * x⌋ : ℝ) / k
          ≤ (⌊(d : ℝ) * x⌋ : ℝ) := by
        have h := Finset.sum_le_card_nsmul (Finset.Icc (n - d + 1) n) _ _
          fun k hk => hd_max k (Finset.Icc_subset_Icc_left (by omega) hk)
        rwa [Nat.card_Icc, show n + 1 - (n - d + 1) = d by omega, nsmul_eq_mul,
          mul_div_cancel₀ _ hd0] at h
      have hfloor : (⌊((n - d : ℕ) : ℝ) * x⌋ : ℝ) + (⌊(d : ℝ) * x⌋ : ℝ)
          ≤ (⌊(n : ℝ) * x⌋ : ℝ) := by
        have h := Int.le_floor_add (((n - d : ℕ) : ℝ) * x) ((d : ℝ) * x)
        rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hdn] at h
        exact_mod_cast h
      rw [sum_Icc_split _ (by omega) (Nat.sub_le n d)]
      linarith [ih (n - d) (by omega)]

/-- For a natural number `n` and a real `x ≥ 0`, the difference `fgap n x` is at most
`∑ 1 / k` over `k` in `Icc 2 n`. -/
private theorem fgap_le_harmonic_of_nonneg (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) :
    fgap n x ≤ ∑ k ∈ Finset.Icc (2 : ℕ) n, (1 : ℝ) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fgap]
  · obtain ⟨d, hd1, hdn, hd_max⟩ := exists_max_floor_div hn x
    rw [← fgap_eq_of_floor_eq hn fun k hk => floor_eq_of_max hd1 hd_max hk]
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le
      (Int.floor_nonneg.mpr (by positivity : 0 ≤ (d : ℝ) * x))
    -- Write the maximal value `p / d` in lowest terms as `q / m`.
    obtain ⟨q, m, hcop, hq, hm⟩ := Nat.exists_coprime p d
    have hg : 0 < p.gcd d := Nat.gcd_pos_of_pos_right p hd1
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hmn : m ≤ n := (Nat.le_of_dvd hd1 ⟨_, hm⟩).trans hdn
    have hred : (p : ℝ) / d = (q : ℝ) / m := by
      generalize p.gcd d = g at hq hm hg
      rw [hq, hm, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hg.ne')]
    rw [hp, Int.cast_natCast, hred]
    exact fgap_le_of_int_mul hm1 hmn (mul_div_eq_floor hm1 q) (fgap_le_of_coprime hm1 hcop)

private theorem fgap_le_harmonic (n : ℕ) (x : ℝ) :
    fgap n x ≤ ∑ k ∈ Finset.Icc (2 : ℕ) n, (1 : ℝ) / k := by
  rw [fgap_eq_fgap_fract n x]
  exact fgap_le_harmonic_of_nonneg n (Int.fract_nonneg _)

private theorem fgap_le_log {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    fgap n x ≤ Real.log n := by
  calc fgap n x ≤ ∑ k ∈ Finset.Icc (2 : ℕ) n, (1 : ℝ) / k := fgap_le_harmonic n x
    _ ≤ Real.log n := by
      have h := harmonic_le_one_add_log n
      rw [harmonic_eq_sum_Icc, sum_Icc_split _ (by decide) hn] at h
      simpa [one_div] using h

/-- **Bounds comparing the Farey staircase with $\lfloor nx \rfloor / n$.** For every natural
number $n \ge 1$ and every real number $x$, the Farey staircase $A_n$ of order $n$ satisfies
$A_n(x) \le \lfloor nx \rfloor / n \le A_n(x) + (\log n)/n$, where $\log$ is the natural
logarithm.

Source: David Harry Richman, *Lower Rational Approximations and Farey Staircases*, INTEGERS 24
(2024), Article A37, Lemma 8 (a) (`integers-2024-A37-lem-8`). -/
public theorem fareyStaircase_le_floor_div {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    fareyStaircase n x ≤ ⌊(n : ℝ) * x⌋ / n ∧
      (⌊(n : ℝ) * x⌋ : ℝ) / n ≤ fareyStaircase n x + Real.log n / n := by
  have hfgap := fgap_le_log hn x
  unfold fgap at hfgap
  unfold fareyStaircase
  rw [← div_eq_inv_mul, ← add_div]
  constructor
  · gcongr
    exact sum_floor_div_le_floor n x
  · gcongr
    linarith

end

end MetaMathlibExt
