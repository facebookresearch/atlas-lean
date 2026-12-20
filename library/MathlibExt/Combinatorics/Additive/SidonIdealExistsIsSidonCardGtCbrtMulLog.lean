/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import MathlibExt.Combinatorics.Additive.Sidon
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Lattice.Nat
import MathlibExt.Combinatorics.Additive.SidonIdealExistsIsSidonCardGtRpowSqrtTwoSubOne

/-!
# A uniform lower bound for an infinite Sidon set

We deduce the logarithmic improvement of the cube-root bound from Ruzsa's stronger eventual
bound. Translating the least positive element to `1` lets us cover the initial segment too.
-/

namespace MetaMathlibExt

open Filter

/-- **Ajtai–Komlós–Szemerédi lower bound for an infinite Sidon set.** There exist a Sidon set
$A \subseteq \mathbb{N}$ and a real constant $c > 0$ such that
$|A \cap \{1, \dots, n\}| > c\, (n \log n)^{1/3}$ for every natural number $n \ge 1$, where $\log$
is the natural logarithm.

Source: Andrzej Nowik, *On the Sidon Ideal*, INTEGERS 25 (2025), Article A91,
Theorem 3 (`integers-2025-A91-thm-3`), item 2, quoting M. Ajtai, J. Komlós and
E. Szemerédi, *A dense infinite Sidon sequence*, European J. Combin. 2 (1981). -/
public theorem exists_isSidon_card_gt_cbrt_mul_log :
    ∃ A : Set ℕ, A.IsSidon ∧ ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, 1 ≤ n →
        c * ((n : ℝ) * Real.log n) ^ ((1 : ℝ) / 3) < (A ∩ Set.Icc 1 n).ncard := by
  obtain ⟨A, hA, hgrowth⟩ := exists_isSidon_card_gt_rpow_sqrt_two_sub_one
  -- The exponent 2/5 leaves room for the logarithm, since log n ≤ n^(1/5) eventually.
  have hε : 0 < Real.sqrt 2 - 1 - 2 / 5 := by
    have : (7 / 5 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  let f (n : ℕ) := ((n : ℝ) * Real.log n) ^ ((1 : ℝ) / 3)
  have hevent : ∀ᶠ n : ℕ in atTop, f n < (A ∩ Set.Icc 1 n).ncard := by
    have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).def one_pos
    filter_upwards [hgrowth _ hε, tendsto_natCast_atTop_atTop.eventually hlog,
      eventually_gt_atTop 0] with n hn hl hn₀
    rw [sub_sub_cancel] at hn
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), one_mul,
      Real.norm_of_nonneg (by positivity)] at hl
    calc
      f n ≤ ((n : ℝ) ^ (1 / 5 : ℝ) * n) ^ (1 / 3 : ℝ) := by
        rw [mul_comm _ (n : ℝ)]
        exact Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))
          (mul_le_mul_of_nonneg_left hl (by positivity)) (by norm_num)
      _ = (n : ℝ) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_add_one (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
      _ < _ := hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hevent
  have hpos : 0 < (A ∩ Set.Icc 1 N).ncard := by
    have hf : 0 ≤ f N := Real.rpow_nonneg (mul_nonneg (by positivity) (Real.log_natCast_nonneg N)) _
    exact_mod_cast hf.trans_lt (hN N le_rfl)
  -- Move the least positive element to 1 without decreasing any initial count.
  let S := A ∩ Set.Ici 1
  have hm : sInf S ∈ S := by
    obtain ⟨x, hx, hx'⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
    exact Nat.sInf_mem ⟨x, hx, hx'.1⟩
  let d := sInf S - 1
  let B := {x | x + d ∈ A}
  have hB : B.IsSidon := by
    intro a ha b hb x hx y hy he
    have := hA (a + d) ha (b + d) hb (x + d) hx (y + d) hy (by omega)
    simpa using this
  have h1 : 1 ∈ B := by
    change 1 + (sInf S - 1) ∈ A
    rw [Nat.add_sub_of_le hm.2]
    exact hm.1
  have hcard (n : ℕ) : (A ∩ Set.Icc 1 n).ncard ≤ (B ∩ Set.Icc 1 n).ncard := by
    have hd (x : ℕ) (hx : x ∈ A ∩ Set.Icc 1 n) : d < x :=
      (Nat.sub_lt (show 0 < sInf S from hm.2) zero_lt_one).trans_le
        (Nat.sInf_le ⟨hx.1, hx.2.1⟩)
    refine Set.ncard_le_ncard_of_injOn (fun x => x - d) ?_ ?_
    · intro x hx
      exact ⟨by simpa [B, Nat.sub_add_cancel (hd x hx).le] using hx.1,
        Nat.sub_pos_of_lt (hd x hx), (Nat.sub_le _ _).trans hx.2.2⟩
    · exact fun x hx y hy => (tsub_left_inj (hd x hx).le (hd y hy).le).mp
  -- Dividing by the count at N suffices both before and after the threshold.
  let M : ℝ := (A ∩ Set.Icc 1 N).ncard
  have hM : 1 ≤ M := by
    unfold M
    exact_mod_cast Nat.succ_le_of_lt hpos
  refine ⟨B, hB, M⁻¹, by positivity, fun n hn => ?_⟩
  apply (inv_mul_lt_iff₀ (by positivity : 0 < M)).2
  rcases le_total n N with hnN | hNn
  · have hone : 1 ≤ (B ∩ Set.Icc 1 n).ncard :=
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem (a := 1) ⟨h1, le_rfl, hn⟩)
    have hle : (n : ℝ) ≤ N := by exact_mod_cast hnN
    calc
      f n ≤ f N := Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_natCast_nonneg n))
        (mul_le_mul hle (Real.log_le_log (by positivity) hle)
          (Real.log_natCast_nonneg n) (by positivity)) (by norm_num)
      _ < M := hN N le_rfl
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hone)
  · calc
      f n < (A ∩ Set.Icc 1 n).ncard := hN n hNn
      _ ≤ ((B ∩ Set.Icc 1 n).ncard : ℝ) := by exact_mod_cast hcard n
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hM

end MetaMathlibExt
