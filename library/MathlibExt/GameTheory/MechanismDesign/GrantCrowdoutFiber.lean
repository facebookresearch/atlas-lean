/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Private gifts at a target level of public provision -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.GrantCrowdoutFiber
open Finset

/-- **Payoff of a donor facing existing provision.** If the public grant and the other
private donations together supply $z$, giving $x$ yields total $z+x$. The donor's gross
benefit is $v(z+x)-(z+x)^2/2$ and its own cost is $cx$. Its desired unrestricted total
at that margin is $v-c$. Gifts are nonnegative and bounded by individual capacities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, discusses individual values
for a public project. The divisible provision and donation payoffs are defined here. -/
def utility (v c z x : ℝ) := v * (z + x) - (z + x) ^ 2 / 2 - c * x

/-- **The entire grant fiber for a target total.** Fix finite donors, capacities $b_i≥0$
and desired totals $t_i=v_i-c_i$. At total $T$ all donors with $t_i>T$ give their full
capacity and those with $t_i<T$ give zero. Tied donors may split the rest in any feasible
way. Write $L_T$ for summed capacity strictly above $T$, $U_T$ for summed capacity weakly
above it. A grant $g≥0$ supports $T$ exactly if $T-U_T≤g≤T-L_T$. Thus tied donors can
crowd out private giving dollar for dollar over an interval, but a fixed grant cannot
support two different total provision levels. Tied donors can redistribute contributions
across equilibrium profiles preserving the total, but every nonzero unilateral deviation
strictly lowers payoff. Zero-capacity donors contribute nothing regardless of their desired total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §15.4.3, p. 271, describes project funding.
The continuous gift equilibrium and grant range are proved here. -/
theorem grants {I : Type*} [Fintype I] (v c b : I → ℝ) (cap : ∀ i, 0 ≤ b i) :
    let t := fun i => v i - c i
    let lo := fun T i => if T < t i then b i else 0
    let hi := fun T i => if t i < T then 0 else b i
    let low := fun T => ∑ i, lo T i; let high := fun T => ∑ i, hi T i
    let eq := fun (g T : ℝ) (x : I → ℝ) => g + (∑ i, x i)=T ∧ ∀ i, x i ∈ Set.Icc 0 (b i) ∧
      ∀ y ∈ Set.Icc 0 (b i), utility (v i) (c i) (T - x i) y ≤ utility (v i) (c i) (T - x i) (x i)
    (∀ g T x, eq g T x ↔ g + (∑ i, x i)=T ∧ ∀ i, x i ∈ Set.Icc (lo T i) (hi T i)) ∧
      (∀ g T : ℝ, 0 ≤ g → ((∃ x, eq g T x) ↔ g ∈ Set.Icc (T - high T) (T - low T))) ∧
      ∀ g T U x y, eq g T x → eq g U y → T=U := by
  classical
  intro t lo hi low high eq
  have bounds T i : 0 ≤ lo T i ∧ lo T i ≤ hi T i ∧ hi T i ≤ b i := by
    dsimp [lo, hi]; split_ifs <;> grind [cap i]
  have char g T x : eq g T x ↔ g + (∑ i, x i)=T ∧ ∀ i, x i ∈ Set.Icc (lo T i) (hi T i) := by
    dsimp only [eq]; apply and_congr_right; intro _; apply forall_congr'; intro i
    let u := fun y => utility (v i) (c i) (T - x i) y
    have diff y : u y - u (x i)=(t i - T) * (y - x i) - (y - x i) ^ 2 / 2 := by
      dsimp [u, utility, t]; ring
    constructor
    · rintro ⟨box, best⟩; rcases lt_trichotomy T (t i) with up|same|dn
      · have full : b i ≤ x i := by
          by_contra! short; let e := min (b i - x i) (t i - T)
          have ep : 0 < e := lt_min (sub_pos.mpr short) (sub_pos.mpr up)
          have room : e ≤ b i - x i := min_le_left ..; have gain : e ≤ t i - T := min_le_right ..
          have test := best (x i + e) ⟨by linarith [box.1], by linarith⟩
          change u _ ≤ u _ at test; nlinarith only [test, diff (x i + e), sq_pos_of_pos ep,
            mul_le_mul_of_nonneg_right gain ep.le]
        simpa [lo, hi, up, not_lt_of_ge up.le] using le_antisymm box.2 full
      · simpa [lo, hi, same] using box
      · have zero : x i ≤ 0 := by
          by_contra! pos; let e := min (x i) (T - t i)
          have ep : 0 < e := lt_min pos (sub_pos.mpr dn)
          have room : e ≤ x i := min_le_left ..; have saving : e ≤ T - t i := min_le_right ..
          have test := best (x i - e) ⟨by linarith, by linarith [box.2]⟩
          change u _ ≤ u _ at test; nlinarith only [test, diff (x i - e), sq_pos_of_pos ep,
            mul_le_mul_of_nonneg_right saving ep.le]
        simpa [lo, hi, dn, not_lt_of_ge dn.le] using le_antisymm zero box.1
    · intro ok; have box : x i ∈ Set.Icc 0 (b i) :=
          ⟨(bounds T i).1.trans ok.1, ok.2.trans (bounds T i).2.2⟩
      refine ⟨box, ?_⟩; intro y byx
      have sign : (t i - T) * (y - x i) ≤ 0 := by
        rcases lt_trichotomy T (t i) with up|same|dn
        · have bound := ok.1; simp only [lo, ite_eq_left up] at bound
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr up.le)
            (sub_nonpos.mpr (byx.2.trans bound))
        · rw [same, sub_self, zero_mul]
        · have bound := ok.2; simp only [hi, ite_eq_left dn] at bound
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr dn.le)
            (sub_nonneg.mpr (bound.trans byx.1))
      change u y ≤ u (x i); linarith only [sign, diff y, sq_nonneg (y - x i)]
  refine ⟨char, ?_, ?_⟩
  · intro g T _; constructor
    · rintro ⟨x, good⟩; obtain ⟨total, all⟩ := (char _ _ _).1 good
      have l := sum_le_sum (fun i (_ : i ∈ univ) => (all i).1)
      have h := sum_le_sum (fun i (_ : i ∈ univ) => (all i).2)
      dsimp [low, high]; exact ⟨by linarith only [total, h], by linarith only [total, l]⟩
    · rintro ⟨l, h⟩; let a := if high T=low T then 0 else (T - g - low T) / (high T - low T)
      have lt : low T ≤ high T := sum_le_sum (fun i _ => (bounds T i).2.1)
      have mix : a ∈ Set.Icc 0 1 ∧ a * (high T - low T)=T - g - low T := by
        dsimp [a]; split_ifs with same
        · exact ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩
        · have d := sub_pos.mpr (lt_of_le_of_ne lt (Ne.symm same))
          exact ⟨⟨div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith)⟩,
            div_mul_cancel₀ _ d.ne'⟩
      let x := fun i => lo T i + a * (hi T i - lo T i)
      refine ⟨x, (char _ _ _).2 ⟨?_, ?_⟩⟩
      · dsimp [x]; rw [sum_add_distrib,← mul_sum, sum_sub_distrib]
        change g + (low T + a * (high T - low T))=T; linarith only [mix.2]
      · intro i; dsimp [x]; have gap := sub_nonneg.mpr (bounds T i).2.1
        exact ⟨by linarith only [mul_nonneg mix.1.1 gap],
          by nlinarith only [mul_nonneg (sub_nonneg.mpr mix.1.2) gap]⟩
  · intro g T U x y ex ey; have compare {A B : ℝ} (up : A < B) i : hi B i ≤ lo A i := by
      dsimp [hi, lo]; split_ifs <;> grind [cap i]
    obtain ⟨sx, bx⟩ := (char _ _ _).1 ex; obtain ⟨sy, byy⟩ := (char _ _ _).1 ey
    rcases lt_trichotomy T U with lt|same|gt
    · have z := sum_le_sum (fun i (_ : i ∈ univ) => (byy i).2.trans ((compare lt i).trans (bx i).1))
      linarith only [sx, sy, z, lt]
    · exact same
    · have z := sum_le_sum (fun i (_ : i ∈ univ) => (bx i).2.trans ((compare gt i).trans (byy i).1))
      linarith only [sx, sy, z, gt]

end MathlibExt.GameTheory.GrantCrowdoutFiber
