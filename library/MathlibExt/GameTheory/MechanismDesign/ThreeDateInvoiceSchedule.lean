/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Robust installment timing with a recipient's fixed present value -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThreeDateInvoiceSchedule

/-- **Present cost of an invoice spread across three dates.** Pay amounts $x,y,z$
today, one period from now and two periods from now. An evaluator discounting a
future unit by $a$ per period values this stream at the sum below. Both parties
use the same units and no fixed charges are attached to the dates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The dated payments and their protection criterion are specified here. -/
def cost (a x y z : ℝ) := x + a * y + a ^ 2 * z

/-- **Protecting against all payer discount factors requires a genuine three-date invoice.**
Let the recipient discount by $0<b<1$. All nonnegative payment streams must match
both the nominal unit face and the recipient's present value of one unit paid on
the middle date. At each payer discount $a∈[0,1]$, compare with the cheapest
admissible stream for that payer. Only two payer types are needed to certify the
maximum regret: zero and $(1+b)/2$, not both endpoints. The unique robust stream
has final payment $z=(1-b)²/(1+b)³$, initial payment $bz$ and remaining balance
on the middle date. Its worst regret is $bz$, at most $2/27$; this upper bound
across recipients is attained exactly at $b=1/5$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
choice comparison. The invoice and the worst financing gap are derived here. -/
theorem schedule (b : ℝ) (bp : 0 < b) (bu : b < 1) :
    let D := 1 + b; let Z := (1 - b) ^ 2 / D ^ 3; let E := b * Z
    let ok := fun x y z => 0≤x ∧ 0≤y ∧ 0≤z ∧ x + y + z=1 ∧ cost b x y z=b
    let safe := fun x y z e => ∀ a ∈ Set.Icc (0 : ℝ) 1,∀ i j k, ok i j k →
      cost a x y z - cost a i j k≤e
    (∀ x y z, ok x y z → ∀ e, safe x y z e ↔ b * z≤e ∧ (1 - b) ^ 2 / 4 * (1 / D - z)≤e) ∧
      ok (b * Z) (1 - D * Z) Z ∧ safe (b * Z) (1 - D * Z) Z E ∧
      (∀ x y z, ok x y z → ∀ e, safe x y z e → E≤e ∧ (e=E → z=Z ∧ x=b * Z ∧ y=1 - D * Z)) ∧
        E≤2 / 27 ∧ (E=2 / 27 ↔ b=1 / 5) := by
  intro D Z E ok safe; have dp : 0<D := by dsimp [D]; linarith
  have cap : 1 / D * D=1 := div_mul_cancel₀ _ dp.ne'
  have canonical x y z (feas : ok x y z) : x=b * z ∧ y=1 - D * z ∧ 0≤z ∧ z≤1 / D := by
    obtain ⟨_, yn, zn, mass, pv⟩ := feas; dsimp [cost] at pv
    have prod : (1 - b) * (x - b * z)=0 := by nlinarith only [pv, congrArg (b*·) mass]
    have xx := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr bu.ne')
    have X := sub_eq_zero.mp xx; have Y : y=1 - D * z := by dsimp [D]; linarith only [mass, X]
    exact ⟨X, Y, zn, (le_div_iff₀ dp).2 (by nlinarith only [Y, yn])⟩
  have build z (zn : 0≤z) (zu : z≤1 / D) : ok (b * z) (1 - D * z) z := by
    have h := (le_div_iff₀ dp).1 zu; refine ⟨mul_nonneg bp.le zn, by linarith only [h], zn, ?_, ?_⟩
    · dsimp [D]; ring
    · dsimp [cost, D]; ring
  have diff a x y z i j k (l : ok x y z) (r : ok i j k) :
      cost a x y z - cost a i j k=(z - k) * (1 - a) * (b - a) := by
    obtain ⟨xx, yy, _, _⟩ := canonical _ _ _ l; obtain ⟨ii, jj, _, _⟩ := canonical _ _ _ r
    rw [xx, yy, ii, jj]; dsimp [cost, D]; ring
  have cn : 0≤1 / D := (div_pos zero_lt_one dp).le
  have first := build 0 le_rfl cn; have last := build (1 / D) cn le_rfl
  let H := (1 - b) ^ 2 / 4; have hp : 0<H := by dsimp [H]; positivity [sub_pos.mpr bu]
  have tests x y z (feas : ok x y z) e : safe x y z e ↔ b * z≤e ∧ H * (1 / D - z)≤e := by
    obtain ⟨_, _, zn, zu⟩ := canonical _ _ _ feas
    constructor
    · intro all; have lo := all 0 ⟨le_rfl, zero_le_one⟩ _ _ _ first
      have hi := all ((1 + b) / 2) ⟨by linarith, by linarith⟩ _ _ _ last
      rw [diff _ _ _ _ _ _ _ feas first] at lo; rw [diff _ _ _ _ _ _ _ feas last] at hi
      exact ⟨by nlinarith only [lo], by dsimp [H]; nlinarith only [hi]⟩
    · rintro ⟨l, r⟩ a ha i j k other; rw [diff _ _ _ _ _ _ _ feas other]
      obtain ⟨_, _, kn, ku⟩ := canonical _ _ _ other
      rcases le_total a b with lo|hi
      · have f := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr lo)
        have u : (1 - a) * (b - a)≤b := by
          nlinarith only [ha.1, mul_nonneg ha.1 (sub_nonneg.mpr lo)]
        nlinarith only [l, mul_nonneg kn f, mul_le_mul_of_nonneg_left u zn]
      · have f := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hi)
        have u : (1 - a) * (a - b)≤H := by dsimp [H]; nlinarith only [sq_nonneg (a - (1 + b) / 2)]
        nlinarith only [r, mul_le_mul_of_nonneg_right ku f,
          mul_le_mul_of_nonneg_left u (sub_nonneg.mpr zu)]
  have ze : Z * D ^ 3=(1 - b) ^ 2 := div_mul_cancel₀ _ (pow_pos dp _).ne'
  have zn : 0≤Z := div_nonneg (sq_nonneg _) (pow_pos dp _).le
  have equal : E=H * (1 / D - Z) := by
    apply mul_right_cancel₀ dp.ne'; dsimp only [E, H]; dsimp [D] at ze cap ⊢
    nlinarith only [ze, congrArg (fun v : ℝ => (1 - b) ^ 2 * v) cap]
  have zu : Z≤1 / D := by
    by_contra! bad; dsimp [E] at equal
    nlinarith only [equal, mul_nonneg bp.le zn, mul_neg_of_pos_of_neg hp (sub_neg.mpr bad)]
  have plan := build Z zn zu
  refine ⟨tests, plan, (tests _ _ _ plan _).2 ⟨le_rfl, equal.ge⟩, ?_, ?_, ?_⟩
  · intro x y z feas e bound; obtain ⟨u, v⟩ := (tests _ _ _ feas _).1 bound
    obtain ⟨xx, yy, _, _⟩ := canonical _ _ _ feas
    constructor
    · rcases le_total z Z with l|r
      · linarith only [v, equal, mul_nonneg hp.le (sub_nonneg.mpr l)]
      · exact (mul_le_mul_of_nonneg_left r bp.le).trans u
    · rintro rfl; have uz : z≤Z := (mul_le_mul_iff_right₀ bp).1 u
      have vz : Z≤z := by by_contra! no; nlinarith only [v, equal, mul_pos hp (sub_pos.mpr no)]
      have same := le_antisymm uz vz; exact ⟨same, by rwa [← same], by rwa [← same]⟩
  · have l : 0≤(1 - 5 * b) ^ 2 * (2 - b) := mul_nonneg (sq_nonneg _) (by linarith)
    apply (mul_le_mul_iff_left₀ (pow_pos dp 3)).1; dsimp only [E]; dsimp [D] at ze ⊢
    nlinarith only [l, congrArg (b*·) ze]
  · constructor
    · intro e; by_contra ne; have l := mul_pos (sq_pos_of_ne_zero
          (show 1 - 5 * b≠0 by intro z; exact ne (by linarith only [z]))) (show 0<2 - b by linarith)
      dsimp only [E] at e; dsimp [D] at ze
      nlinarith only [l, congrArg (b*·) ze, congrArg (·*(1 + b) ^ 3) e]
    · rintro rfl; norm_num [E, Z, D]

end MathlibExt.GameTheory.ThreeDateInvoiceSchedule
