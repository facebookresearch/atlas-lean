/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A sharp coalition-size threshold for pooling nonlinear meter bills -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PooledMeterThreshold

/-- **Cost of metering a pooled load.** Each of $n$ households brings one unit of load.
The group can buy any positive integer number $m$ of identical meters, each at a fixed
fee of one. Load is divided equally across its meters. The charge for a meter handling
amount $x$ is $a x^2$ in addition to its fee. Hence the usage component of the group
bill is $a n^2/m$. Only positive meter counts are admissible; zero is not a free option.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares alternatives
open to a coalition. The meter tariff and joint usage plan are defined here. -/
def bill (a : ℝ) (n m : ℕ) := m + a * (n : ℝ) ^ 2 / m

/-- **The first profitable billing coalition can have any size above one.** Suppose
$a>0$ and households separately use $k>0$ meters apiece. A group of size $n>0$ can
strictly cut its combined bill by redesigning the meter count if and only if $n|a-k^2|>k$. For any
positive $J$ one can have no profitable deviation even by a single household or any
group of size through $J$, but a strict saving at every larger size. Thus a local
check, even one including all sufficiently small groups for a chosen finite test size,
cannot certify resistance to pooling. If $a=k^2$, no group can gain at all.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns coalition
claims. The joint meter-count threshold and its arbitrary delay are proved here. -/
theorem groups (k : ℕ) (meters : 0 < k) :
    let saves := fun a n => ∃ m : ℕ, 0<m ∧ bill a n m < bill a n (n * k)
    (∀ a>0,∀ n : ℕ, 0<n → (saves a n ↔ (k : ℝ)<n*|a - (k : ℝ) ^ 2|)) ∧
      ∀ J : ℕ, 0<J → ∃ a : ℝ, 0<a ∧ ∀ n : ℕ, 0<n → (saves a n ↔ J<n) := by
  intro saves
  have rule a (ap : 0<a) (n : ℕ) (np : 0<n) : saves a n ↔ (k : ℝ)<n*|a - (k : ℝ) ^ 2| := by
    let c := n * k; have cp : 0<c := Nat.mul_pos np meters
    have nr : (0 : ℝ)<n := by exact_mod_cast np
    have cmp m (mp : 0<m) : bill a n m < bill a n c ↔
        ((m : ℝ) - c) * ((m : ℝ) * c - a * (n : ℝ) ^ 2)<0 := by
      dsimp [bill]; rw [add_div', add_div', div_lt_div_iff₀] <;>
        first | positivity | (constructor <;> intro h <;> linarith only [h])
    have eq : (c : ℝ)=(n : ℝ) * k := by simp [c]
    have sharper : saves a n ↔
        a * (n : ℝ) ^ 2>((c : ℝ) + 1) * c ∨ a * (n : ℝ) ^ 2<((c : ℝ) - 1) * c := by
      constructor
      · rintro ⟨m, mp, less⟩; have s := (cmp m mp).1 less
        rcases lt_trichotomy m c with l|e|l
        · right; have neg : (m : ℝ) - c<0 := sub_neg.mpr (by exact_mod_cast l)
          have b := pos_of_mul_neg_right s neg.le
          have u : (m : ℝ)≤(c : ℝ) - 1 := by
            have t : (m : ℝ) + 1≤c := by exact_mod_cast l
            linarith only [t]
          nlinarith only [b, mul_le_mul_of_nonneg_right u (show 0≤(c : ℝ) by positivity)]
        · subst m; simp at s
        · left; have pos : 0<(m : ℝ) - c := sub_pos.mpr (by exact_mod_cast l)
          have b := neg_of_mul_neg_right s pos.le
          have u : (c : ℝ) + 1≤m := by exact_mod_cast l
          nlinarith only [b, mul_le_mul_of_nonneg_right u (show 0≤(c : ℝ) by positivity)]
      · rintro (large|small)
        · refine ⟨c + 1, by omega, (cmp _ (by omega)).2 ?_⟩; push_cast; linarith only [large]
        · have two : 1<c := by
            by_contra! h; have e : c=1 := by omega
            rw [e] at small; norm_num at small
            exact (mul_nonneg ap.le (sq_nonneg (n : ℝ))).not_gt small
          refine ⟨c - 1, by omega, (cmp _ (by omega)).2 ?_⟩
          rw [Nat.cast_sub (by omega : 1≤c)]; norm_num; linarith only [small]
    have mag : n*|a - (k : ℝ) ^ 2|=|(n : ℝ) * (a - (k : ℝ) ^ 2)| := by rw [abs_mul, abs_of_pos nr]
    rw [sharper, eq, mag, lt_abs]; constructor
    · rintro (h|h)
      · left; apply lt_of_mul_lt_mul_left (a := (n : ℝ)) _ nr.le; linarith only [h]
      · right; apply lt_of_mul_lt_mul_left (a := (n : ℝ)) _ nr.le; linarith only [h]
    · rintro (h|h)
      · left; linarith only [mul_lt_mul_of_pos_left h nr]
      · right; linarith only [mul_lt_mul_of_pos_left h nr]
  refine ⟨rule, ?_⟩; intro J jp
  let a : ℝ := (k : ℝ) ^ 2 + k / J; have kr : (0 : ℝ)<k := by exact_mod_cast meters
  have jr : (0 : ℝ)<J := by exact_mod_cast jp
  have ar : 0<a := by dsimp [a]; positivity
  refine ⟨a, ar, ?_⟩; intro n np; rw [rule _ ar _ np]
  have dif : a - (k : ℝ) ^ 2=(k : ℝ) / J := by dsimp [a]; ring
  rw [dif, abs_of_pos (div_pos kr jr),← mul_div_assoc, lt_div_iff₀ jr, mul_comm (n : ℝ) (k : ℝ)]
  rw [mul_lt_mul_iff_right₀ kr]; exact_mod_cast Iff.rfl

end MathlibExt.GameTheory.PooledMeterThreshold
