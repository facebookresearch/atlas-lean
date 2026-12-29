/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Funding two veto deposits before assigning concession rights -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DividedPrizeEscrowVeto

/-- **Equilibrium veto probability for a claimant with a deposit.** Either consent
or veto a joint release. Before losing the deposit $x$, a veto gains $a$ relative
to consent if the other claimant consents and loses one if the other vetoes. With
own veto probability $p$ and opposing veto probability $q$, every action used
must maximize expected payoff. Both probabilities lie in the unit interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4 and Definition 4.3.5, p. 83,
cover unilateral comparisons and randomization. The escrow game is specified here. -/
def response (a x p q : ℝ) := p ∈ Set.Icc (0 : ℝ) 1 ∧
  (0<p → 0≤a * (1 - q) - q - x) ∧ (p<1 → a * (1 - q) - q - x≤0)

/-- **A larger deposit budget can favor concentrating rather than splitting it.**
Two claimants choose independently whether to veto. Their concessions $0<a<b$ are
assigned in either order, announced before play but after deposits have been posted.
Divide a positive total deposit $D<a$ as $x,D-x$. Minimize the largest probability
of two vetoes across both assignments and all equilibria. If $D<2(b-a)$ only the
equal split is best; above that boundary exactly the two concentrated splits are
best. At equality precisely those three splits tie. Each worst probability is
attained by a mixed equilibrium, not by a coordinated joint draw.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4 and Definition 4.3.5, p. 83,
provide the choice concepts. The concession game and escrow threshold are derived here. -/
theorem deposits (a b D : ℝ) (pos : 0 < D) (room : D < a) (order : a < b) :
    let I := Set.Icc (0 : ℝ) D
    let danger := fun A B x z => ∃ p q : ℝ, response A x p q ∧ response B (D - x) q p ∧ z=p * q
    let K := (a + 1) * (b + 1)
    let W := fun x => max ((a - x) * (b - D + x)) ((b - x) * (a - D + x)) / K
    (∀ x ∈ I, IsGreatest {z | danger a b x z ∨ danger b a x z} (W x)) ∧
      ∀ x ∈ I, (∀ y ∈ I, W x≤W y) ↔
        (x=D / 2 ∧ D≤2 * (b - a)) ∨ ((x=0 ∨ x=D) ∧ 2 * (b - a)≤D) := by
  intro I danger K W; have aa := pos.trans room; have bb := aa.trans order
  have kp : 0<K := mul_pos (by linarith) (by linarith)
  have single A B x (hA : D<A) (hB : D<B) (hx : x ∈ I) :
      IsGreatest {z | danger A B x z} (((A - x) / (A + 1)) * ((B - D + x) / (B + 1))) := by
    let q := (A - x) / (A + 1); let p := (B - D + x) / (B + 1)
    have ha : 0<A + 1 := by linarith
    have hb : 0<B + 1 := by linarith
    have qe : q * (A + 1)=A - x := div_mul_cancel₀ _ ha.ne'
    have pe : p * (B + 1)=B - D + x := div_mul_cancel₀ _ hb.ne'
    have qi : q ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hx.2]) ha.le,
      (div_le_iff₀ ha).2 (by linarith [hx.1])⟩
    have pi : p ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hx.1]) hb.le,
      (div_le_iff₀ hb).2 (by linarith [hx.2])⟩
    refine ⟨⟨p, q,⟨pi, fun _ => by linarith only [qe], fun _ => by linarith only [qe]⟩,
      ⟨qi, fun _ => by linarith only [pe], fun _ => by linarith only [pe]⟩, mul_comm ..⟩, ?_⟩
    rintro z ⟨i, j, ri, rj, rfl⟩
    by_cases hi : 0 < i
    · by_cases hj : 0 < j
      · have e := ri.2.1 hi; have f := rj.2.1 hj
        apply le_trans (mul_le_mul (b := p) (d := q) ?_ ?_ rj.1.1 pi.1) (le_of_eq (mul_comm ..))
        · exact (le_div_iff₀ hb).2 (by linarith only [f])
        · exact (le_div_iff₀ ha).2 (by linarith only [e])
      · have e := le_antisymm (le_of_not_gt hj) rj.1.1; rw [e, mul_zero]; exact mul_nonneg qi.1 pi.1
    · have e := le_antisymm (le_of_not_gt hi) ri.1.1; rw [e, zero_mul]; exact mul_nonneg qi.1 pi.1
  constructor
  · intro x hx; have s := single a b x room (room.trans order) hx
    have t := single b a x (room.trans order) room hx
    rw [div_mul_div_comm] at s t; rw [mul_comm (b + 1) (a + 1)] at t
    rcases le_total ((a - x) * (b - D + x)) ((b - x) * (a - D + x)) with l|r
    · dsimp only [W]; rw [max_eq_right l]
      exact ⟨Or.inr t.1, fun _ h => h.elim
        (fun k => (s.2 k).trans (div_le_div_of_nonneg_right l kp.le)) (fun k => t.2 k)⟩
    · dsimp only [W]; rw [max_eq_left r]
      exact ⟨Or.inl s.1, fun _ h => h.elim (fun k => s.2 k)
        (fun k => (t.2 k).trans (div_le_div_of_nonneg_right r kp.le))⟩
  · let f := fun z : ℝ => (a - z) * (b - D + z)
    have fold x (hx : x ∈ I) : W x * K=f (min x (D - x)) := by
      dsimp [W]; rw [div_mul_cancel₀ _ kp.ne']; dsimp [f]; rcases le_total x (D - x) with h | h
      · rw [min_eq_left h, max_eq_left]
        nlinarith only [mul_nonneg (sub_nonneg.mpr order.le) (sub_nonneg.mpr h)]
      · rw [min_eq_right h, max_eq_right]
        · ring
        · nlinarith only [mul_nonneg (sub_nonneg.mpr order.le) (sub_nonneg.mpr h)]
    have edges : f 0 - f (D / 2)=D * (2 * (b - a) - D) / 4 := by dsimp [f]; ring
    have chord z : D * (f z - f 0)=2 * z * (f (D / 2) - f 0) + D * z * (D / 2 - z) := by
      dsimp [f]; ring
    have endpoints x (hx : x ∈ I) : min x (D - x)=0 ↔ x=0 ∨ x=D := by
      by_cases h : x≤D - x
      · rw [min_eq_left h]; constructor
        · exact Or.inl
        · rintro (e|e) <;> linarith
      · rw [min_eq_right (le_of_not_ge h)]; constructor
        · intro e; exact Or.inr (by linarith)
        · rintro (e|e) <;> linarith
    have mid x : min x (D - x)=D / 2 ↔ x=D / 2 := by
      rcases le_total x (D - x) with h | h
      all_goals simp only [min_def]; split <;> constructor <;> intro e <;> linarith
    have h0 : (0 : ℝ) ∈ I := ⟨le_rfl, pos.le⟩; have hm : D / 2 ∈ I := ⟨by linarith, by linarith⟩
    have compare x (hx : x ∈ I) y (hy : y ∈ I) :
        W x≤W y ↔ f (min x (D - x))≤f (min y (D - y)) := by
      rw [← fold x hx,← fold y hy, mul_le_mul_iff_left₀ kp]
    intro x hx; let z := min x (D - x)
    have feasible y (hy : y ∈ I) : 0≤min y (D - y) ∧ min y (D - y)≤D / 2 := by
      refine ⟨le_min hy.1 (sub_nonneg.mpr hy.2), ?_⟩; rcases le_total y (D - y) with h | h
      all_goals rw [min_def]; split <;> linarith
    have sec y (hy : y ∈ Set.Icc (0 : ℝ) (D / 2)) : min (f 0) (f (D / 2))≤f y := by
      rcases le_total (f 0) (f (D / 2)) with e|e
      · rw [min_eq_left e]; nlinarith only [chord y, mul_nonneg hy.1 (sub_nonneg.mpr e),
          mul_nonneg (mul_nonneg pos.le hy.1) (sub_nonneg.mpr hy.2), pos]
      · rw [min_eq_right e]
        nlinarith only [chord y, mul_nonneg (show 0≤D - 2 * y by linarith [hy.2])
          (sub_nonneg.mpr e), mul_nonneg (mul_nonneg pos.le hy.1) (sub_nonneg.mpr hy.2), pos]
    constructor
    · intro win
      have l := (compare _ hx _ h0).1 (win _ h0); have r := (compare _ hx _ hm).1 (win _ hm)
      rw [(endpoints _ h0).2 (Or.inl rfl)] at l; rw [(mid _).2 rfl] at r
      rcases eq_or_lt_of_le (feasible x hx).1 with eq|lo
      · right; rw [← eq] at r; refine ⟨(endpoints x hx).1 eq.symm, ?_⟩
        by_contra! bad; nlinarith only [r, edges, mul_pos pos (sub_pos.mpr bad)]
      · rcases eq_or_lt_of_le (feasible x hx).2 with eq|hi
        · left; rw [eq] at l; refine ⟨(mid x).1 eq, ?_⟩
          by_contra! bad; nlinarith only [l, edges, mul_neg_of_pos_of_neg pos (sub_neg.mpr bad)]
        · exfalso
          nlinarith only [chord (min x (D - x)), mul_pos (mul_pos pos lo) (sub_pos.mpr hi),
            mul_nonneg (show 0≤D - 2 * min x (D - x) by linarith) (sub_nonneg.mpr l),
            mul_nonneg lo.le (sub_nonneg.mpr r)]
    · intro h y hy; apply (compare _ hx _ hy).2; apply le_trans _ (sec _ (feasible _ hy))
      rcases h with ⟨m, e⟩|⟨m, e⟩
      · rw [(mid _).2 m]
        exact le_min (by nlinarith only [edges, mul_nonneg pos.le (sub_nonneg.mpr e)]) le_rfl
      · rw [(endpoints _ hx).2 m]; refine le_min le_rfl ?_
        nlinarith only [edges, mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr e)]

end MathlibExt.GameTheory.DividedPrizeEscrowVeto
