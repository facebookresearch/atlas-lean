/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Voluntary preferred-share conversion in a solvent sale -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PreferredConversionPrice
open Finset

/-- **Residual share price and conversion incentives.** An estate $V$ covers all fixed
preferences $l_i$. There are finitely many investors and $b>0$ ordinary units, and investor $i$
may relinquish its
preference for $w_i>0$ further units. Given a simultaneous conversion profile, deduct
unconverted preferences and divide the remaining cash by outstanding units $D$. An
investor keeping its preference can compare it with a unilateral conversion: its own
preference is then released into the residual pool and its units enter the denominator.
A converter compares its current proceeds with its fixed preference. Ties permit either.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies claims
against an estate. The solvent conversion rule is defined here. -/
def outcome {I : Type*} [Fintype I] (b V : ℝ) (w l : I → ℝ) (s : I → Bool) :=
  let D := b+∑ i, if s i then w i else 0
  let cash := V-∑ i, if s i then 0 else l i
  let p := cash / D
  (p,∀ i, if s i then l i ≤ w i * p else w i * (cash + l i) / (D + w i) ≤ l i)

/-- **One common conversion price and all equilibrium rosters.** In a finite pool with
$b>0$ ordinary units, conversion amounts $w_i>0$, nonnegative preferences and enough
assets to cover them, there is a unique nonnegative
price $P$ satisfying $bP+\sum_i\max(l_i,w_iP)=V$. At equilibrium every investor strictly
preferring conversion at $P$ converts and every strict preference holder declines.
The indifferent investors can choose independently without moving the price or anyone's
payout. Every investor receives $\max(l_i,w_iP)$. The ordinary shareholders together
receive $bP$; these amounts exhaust the estate even at the solvency boundary.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes estate
allocation. The simultaneous conversion price and equilibrium classification are proved here. -/
theorem clearing {I : Type*} [Fintype I] (b V : ℝ) (w l : I → ℝ) (base : 0 < b)
    (units : ∀ i, 0 < w i) (pref : ∀ i, 0 ≤ l i) (solvent : ∑ i, l i ≤ V) :
    let bill := fun p : ℝ => b * p+∑ i, max (l i) (w i * p)
    ∃ P, 0 ≤ P ∧ bill P=V ∧ (∀ q, bill q=V ↔ q=P) ∧
      (∀ s, (outcome b V w l s).2 ↔ ∀ i, if s i then l i ≤ w i * P else w i * P ≤ l i) ∧
      (∀ s, (outcome b V w l s).2 → (outcome b V w l s).1=P ∧
        ∀ i, (if s i then w i * P else l i)=max (l i) (w i * P)) ∧
      ∃ s, (outcome b V w l s).2 := by
  classical
  intro bill
  have mono : StrictMono bill := by
    intro x y xy; apply add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left xy base)
    exact sum_le_sum (fun i _ => max_le_max_left _ (mul_le_mul_of_nonneg_left xy.le (units i).le))
  have nv := (sum_nonneg (fun i (_ : i ∈ univ) => pref i)).trans solvent
  have lo : bill 0 ≤ V := by simpa [bill, pref] using solvent
  have up : V ≤ bill (V / b) := by
    dsimp [bill]; rw [show b * (V / b)=V by field_simp [base.ne']]
    linarith [sum_nonneg (s := univ) (fun i _ =>
      (pref i).trans (le_max_left (l i) (w i * (V / b))))]
  have con : Continuous bill := by dsimp [bill]; fun_prop
  obtain ⟨P, hP, cp⟩ := intermediate_value_Icc (div_nonneg nv base.le) con.continuousOn ⟨lo, up⟩
  have unique q : bill q=V ↔ q=P := by rw [← cp]; exact mono.injective.eq_iff
  let rule := fun (s : I → Bool) p => ∀ i, if s i then l i ≤ w i * p else w i * p ≤ l i
  have pay s p (ok : rule s p) i : (if s i then w i * p else l i)=max (l i) (w i * p) := by
    have z := ok i; split_ifs at * <;> grind
  have price s : (outcome b V w l s).2 ↔ rule s P := by
    let D := b+∑ i, if s i then w i else 0; let L := ∑ i, if s i then 0 else l i
    let x := (V - L) / D
    have den : 0 < D := add_pos_of_pos_of_nonneg base (sum_nonneg (fun i _ => by
      split_ifs <;> first | exact (units i).le | rfl))
    have market : x * D=V - L := div_mul_cancel₀ _ den.ne'
    have ind i : w i * (V - L + l i) / (D + w i) ≤ l i ↔ w i * x ≤ l i := by
      rw [div_le_iff₀ (add_pos den (units i)),← market]; constructor <;> intro h
      · apply (mul_le_mul_iff_left₀ den).1; linarith only [h]
      · linarith only [mul_le_mul_of_nonneg_right h den.le]
    have best : (outcome b V w l s).2 ↔ rule s x := by
      apply forall_congr'; intro i; split_ifs
      · rfl
      · exact ind i
    have decomp p : b * p+∑ i, (if s i then w i * p else l i)=D * p + L := by
      dsimp [D, L]; rw [add_mul, sum_mul, add_assoc,← sum_add_distrib]
      congr 1; apply sum_congr rfl; intro i _; split_ifs <;> ring
    have solve p (ok : rule s p) : bill p=D * p + L := by
      dsimp [bill]; simp_rw [← pay s p ok]; exact decomp p
    rw [best]; constructor
    · intro ok; have c := solve x ok; have same : x=P := (unique x).1 (by linarith only [market, c])
      rwa [← same]
    · intro ok; have c := solve P ok
      have same := (eq_div_iff den.ne').2 (show P * D=V - L by linarith only [c, cp])
      change P=x at same; rwa [← same]
  refine ⟨P, hP.1, cp, unique, price, ?_, ?_⟩
  · intro s ok; have z := (price s).1 ok; refine ⟨?_, pay s P z⟩
    have n : 0 ≤ ∑ i, if s i then w i else 0 := sum_nonneg (fun i _ => by
      split_ifs <;> first | exact (units i).le | rfl)
    dsimp [outcome]; apply (div_eq_iff (add_pos_of_pos_of_nonneg base n).ne').2
    dsimp [bill] at cp; simp_rw [← pay s P z] at cp
    rw [mul_add, mul_sum]; have id i : (if s i then w i * P else l i)=
        (if s i then 0 else l i) + P * (if s i then w i else 0) := by split_ifs <;> ring
    simp_rw [id, sum_add_distrib] at cp; linarith only [cp]
  · let s := fun i => decide (l i ≤ w i * P); refine ⟨s, (price s).2 ?_⟩; intro i
    dsimp [s]; split_ifs <;> grind

end MathlibExt.GameTheory.PreferredConversionPrice
