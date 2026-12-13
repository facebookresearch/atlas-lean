/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Directed search with returned application fees -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RejectedCustomerFeeNeutrality

/-- **Price supporting a targeted application probability.** Two customers each
apply to one of two sellers. Each seller can serve one customer; if both apply,
a fair draw picks one. Service is worth one. A seller charges the quoted fee to
applicants and refunds fraction $r$ of it on rejection. Given rival quote $q$,
indifference of identical customers routing independently gives this own quote for
application probability $x$. At full attendance use the largest price consistent
with that attendance. A zero share earns nothing. Use shares in the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, treats unilateral
payoff comparisons. The application game and contingent charge are specified here. -/
def quote (r q x : ℝ) := (q + (1 - x) * (1 - r * q) / 2 - x / 2) / (1 - r * x / 2)

/-- **Refunding a rejected applicant leaves the symmetric equilibrium quote unchanged.**
Value service at one and let the common refund fraction range from zero to one.
Against any rival quote in $[0,1)$ the attracting seller has a unique best target
share and a nonnegative supporting quote below one. For both sellers posting fees in $[0,1)$, joint
optimality and consistent traffic shares force both quotes and both shares to equal
one half, without assuming symmetry. Collections per seller are $1/2-r/8$ and each customer's
expected net value is $1/4+r/8$. Full refunds and no refunds therefore have the
same nominal quote and service allocation but different actual payments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, specifies the
unilateral test. The fee invariance and distribution of surplus are derived here. -/
theorem pricing (r : ℝ) (refund : r ∈ Set.Icc 0 1) :
    let I := Set.Icc (0 : ℝ) 1; let J := Set.Ico (0 : ℝ) 1
    let net := fun p x : ℝ => (1 - x / 2) - p * (1 - r * x / 2)
    let rev := fun q x => quote r q x * (2 * x - r * x ^ 2)
    let V := fun q : ℝ => 1 - r * q / 2; let A := fun q : ℝ => q + (1 - r * q) / 2
    let X := fun q => A q / (2 * V q)
    let best := fun q x => x ∈ I ∧ quote r q x ∈ J ∧ ∀ y ∈ I, quote r q y ∈ J → rev q y≤rev q x
    (∀ q ∈ J,∀ x ∈ I, net (quote r q x) x=net q (1 - x)) ∧
      (∀ q ∈ J,∀ x, best q x ↔ x=X q) ∧
      (∀ q ∈ J, best q (1 / 2) ↔ q=1 / 2) ∧
        quote r (1 / 2) (1 / 2)=1 / 2 ∧ rev (1 / 2) (1 / 2)=1 / 2 - r / 8 ∧
          net (1 / 2) (1 / 2)=1 / 4 + r / 8 ∧
          ∀ p ∈ J,∀ q ∈ J,∀ x, (best q x ∧ best p (1 - x) ∧ p=quote r q x ∧
            q=quote r p (1 - x)) ↔ p=1 / 2 ∧ q=1 / 2 ∧ x=1 / 2 := by
  intro I J net rev V A X best; have rn := refund.1; have ru := refund.2
  have den x (hx : x ∈ I) : 0<1 - r * x / 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ru) hx.1, hx.2]
  have clear q x (hx : x ∈ I) : quote r q x * (1 - r * x / 2)=A q - V q * x := by
    dsimp [quote, A, V]; rw [div_mul_cancel₀ _ (den x hx).ne']; ring
  have receipts q x (hx : x ∈ I) : rev q x=2 * x * (A q - V q * x) := by
    dsimp [rev]; nlinarith only [congrArg (fun v => 2 * x * v) (clear q x hx)]
  have optimal q (hq : q ∈ J) : X q ∈ I ∧ quote r q (X q) ∈ J ∧
      ∀ x ∈ I, rev q x≤rev q (X q) ∧ (rev q x=rev q (X q) ↔ x=X q) := by
    have qn := hq.1; have qu := hq.2; have vp : 0<V q := den q ⟨qn, qu.le⟩
    have ap : 0<A q := by dsimp [A]; nlinarith only [qu, qn, mul_nonneg (sub_nonneg.mpr ru) qn]
    have eq : X q * (2 * V q)=A q := div_mul_cancel₀ _ (by positivity)
    have xn : 0<X q := div_pos ap (by positivity)
    have xu : X q≤1 := by
      apply (div_le_iff₀ (show 0<2 * V q by positivity)).2; dsimp [A, V]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ru) qn, qu]
    have xi : X q ∈ I := ⟨xn.le, xu⟩; have price := clear q (X q) xi
    have pn : 0<quote r q (X q) := by
      apply pos_of_mul_pos_left (b := 1 - r * X q / 2) _ (den _ xi).le
      nlinarith only [price, eq, ap]
    have pu : quote r q (X q)<1 := by
      apply (mul_lt_mul_iff_left₀ (den _ xi)).1; rw [price]; dsimp [A, V] at eq ⊢
      have rq : r * q<1 := (mul_le_of_le_one_left qn ru).trans_lt qu
      have rx : r * X q≤1 := (mul_le_of_le_one_left xn.le ru).trans xu
      nlinarith only [eq, rq, mul_nonneg (mul_nonneg rn qn) (sub_nonneg.mpr xu),
        mul_nonneg (sub_nonneg.mpr rx) (sub_nonneg.mpr qu.le)]
    refine ⟨xi,⟨pn.le, pu⟩, ?_⟩; intro x hx
    have gap : rev q (X q) - rev q x=2 * V q * (x - X q) ^ 2 := by
      rw [receipts q _ xi, receipts q _ hx]; nlinarith only [congrArg (x*·) eq, congrArg (X q*·) eq]
    refine ⟨by nlinarith only [gap, mul_nonneg vp.le (sq_nonneg (x - X q))], ?_, ?_⟩
    · intro tie; by_contra ne
      nlinarith only [gap, tie, mul_pos vp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  have iffBest q (hq : q ∈ J) x : best q x ↔ x=X q := by
    obtain ⟨xi, price, win⟩ := optimal q hq; constructor
    · rintro ⟨hx, _, first⟩; exact (win x hx).2.1 (le_antisymm (win x hx).1 (first _ xi price))
    · rintro rfl; exact ⟨xi, price, fun y hy _ => (win y hy).1⟩
  have hx : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have common : quote r (1 / 2) (1 / 2)=1 / 2 := by
    apply mul_right_cancel₀ (den _ hx).ne'; rw [clear _ _ hx]; dsimp [A, V]; ring
  have sym q (hq : q ∈ J) : best q (1 / 2) ↔ q=1 / 2 := by
    rw [iffBest q hq]; have vp : 0<V q := den _ ⟨hq.1, hq.2.le⟩
    change 1 / 2=A q / (2 * V q) ↔ _; rw [eq_div_iff (show 2 * V q≠0 by positivity)]
    dsimp [A, V]; constructor <;> intro eq <;> linarith only [eq]
  have rising : StrictMonoOn X J := by
    intro p hp q hq lt; have v1 : 0<V p := den _ ⟨hp.1, hp.2.le⟩
    have v2 : 0<V q := den _ ⟨hq.1, hq.2.le⟩
    apply (div_lt_div_iff₀ (by positivity : 0<2 * V p) (by positivity : 0<2 * V q)).2
    dsimp [A, V]; nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<4 - r by linarith)]
  refine ⟨?_, iffBest, sym, common, ?_, ?_, ?_⟩
  · intro q _ x ix; have eq := clear q x ix; dsimp [net]; dsimp [A, V] at eq; nlinarith only [eq]
  · dsimp [rev]; rw [common]; ring
  · dsimp [net]; ring
  · intro p hp q hq x; constructor
    · rintro ⟨a, b, price, price'⟩; have xx := (iffBest q hq x).1 a
      have yy := (iffBest p hp (1 - x)).1 b
      have one := clear q x a.1; have two := clear p (1 - x) b.1
      rw [← price] at one; rw [← price'] at two
      have dx : x * (2 * V q)=A q := by rw [xx]; exact div_mul_cancel₀ _ (by
        have h : 0<V q := den _ ⟨hq.1, hq.2.le⟩; positivity)
      have dy : (1 - x) * (2 * V p)=A p := by rw [yy]; exact div_mul_cancel₀ _ (by
        have h : 0<V p := den _ ⟨hp.1, hp.2.le⟩; positivity)
      have balance : 2 * x - 1=(1 - r / 2) * (p - q) := by
        dsimp only [V] at dx dy one two; nlinarith only [dx, dy, one, two]
      have pp : p=q := by
        rcases lt_trichotomy p q with lt|eq|gt
        · have s := rising hp hq lt; rw [← yy,← xx] at s
          nlinarith only [s, balance,
            mul_neg_of_pos_of_neg (show 0<1 - r / 2 by linarith) (sub_neg.mpr lt)]
        · exact eq
        · have s := rising hq hp gt; rw [← yy,← xx] at s
          nlinarith only [s, balance, mul_pos (show 0<1 - r / 2 by linarith) (sub_pos.mpr gt)]
      rw [pp] at balance; have half : x=1 / 2 := by linarith only [balance]
      rw [half] at a; have fee := (sym q hq).1 a; exact ⟨pp.trans fee, fee, half⟩
    · rintro ⟨rfl, rfl, rfl⟩; rw [show (1 : ℝ) - 1 / 2=1 / 2 by norm_num]
      exact ⟨(sym _ hq).2 rfl, (sym _ hp).2 rfl, common.symm, common.symm⟩

end MathlibExt.GameTheory.RejectedCustomerFeeNeutrality
