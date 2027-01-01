/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # A balanced insurance trigger with a fixed number of covered states -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.BalancedTriggerSettlement
open Finset

/-- **Net transfer when a binary insurance benefit is funded in advance.** At a
covered share $p$ of equally likely states, a common premium $ph$ finances a
benefit $h$ on each covered state. The policy therefore transfers $(1-p)h$ on a
trigger and $-ph$ elsewhere. Compare this signed transfer with the desired net
transfer in that state; the discrepancy is measured in absolute cash units.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint
resources and personal payoffs. The balanced insurance settlement is specified here. -/
def cash {I : Type*} [DecidableEq I] (p h : ℝ) (S : Finset I) (i : I) :=
  if i ∈ S then (1 - p) * h else -p * h

/-- **Insuring the largest desired transfers suffices at every worst-error budget.**
In a finite equally likely population of states take a nonempty proper upper group
$T$ in the ordering of desired transfers, allowing ties. Every policy must cover
exactly this many states and pay a nonnegative common benefit. Let $p$ be the covered
share and $q=1-p$. Write $l,u$ for the smallest and largest uncovered targets and
$v,w$ for the two covered extremes, all attained. If any trigger works at a given
benefit and budget, $T$ does too. Its feasible benefits at budget $b$ form the
interval from $\max(0,(-b-l)/p,(w-b)/q)$ to $\min((b-u)/p,(v+b)/q)$. The least
possible error is the maximum of zero, $u,-v$, the two within-group half ranges,
$p w+q u$, and $-q l-p v$. The trigger need not be uniquely optimal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns agreement on
joint value. The choice and cost of a balanced binary trigger are derived here. -/
theorem trigger {I : Type*} [Fintype I] [DecidableEq I] (T : Finset I) (D : I → ℝ)
    (a b c e : I) (outer : a ∉ T ∧ b ∉ T ∧ c ∈ T ∧ e ∈ T)
    (low : ∀ i ∉ T, D a ≤ D i ∧ D i ≤ D b) (high : ∀ i ∈ T, D c ≤ D i ∧ D i ≤ D e)
    (sorted : D b ≤ D c) :
    let p := (T.card : ℝ) / Fintype.card I; let q := 1 - p
    let ok := fun S h z => 0≤h ∧ ∀ i,|D i - cash p h S i|≤z
    let L := fun z : ℝ => max 0 (max ((-z - D a) / p) ((D e - z) / q))
    let U := fun z : ℝ => min ((z - D b) / p) ((D c + z) / q)
    let K := max (max (D b) (-D c)) (max (max ((D b - D a) / 2) ((D e - D c) / 2))
      (max (p * D e + q * D b) (-(q * D a + p * D c))))
    (∀ h z, (∃ S : Finset I, S.card=T.card ∧ ok S h z) ↔ L z≤h ∧ h≤U z) ∧
      IsLeast {z : ℝ | ∃ h, ok T h z} (max 0 K) := by
  classical
  intro p q ok L U K
  have cp : 0<T.card := card_pos.mpr ⟨c, outer.2.2.1⟩
  have ct : T.card<Fintype.card I := by
    rw [← card_univ]; exact card_lt_card (ssubset_of_subset_of_ne (subset_univ T)
      (fun eq => outer.1 (eq ▸ mem_univ a)))
  have denom : (0 : ℝ)<Fintype.card I := by exact_mod_cast cp.trans ct
  have pp : 0<p := div_pos (by exact_mod_cast cp) denom
  have qp : 0<q := sub_pos.mpr ((div_lt_one denom).2 (by exact_mod_cast ct))
  have pq : p + q=1 := by dsimp [q]; ring
  have ordered i j (hi : i ∉ T) (hj : j ∈ T) : D i≤D j :=
    ((low i hi).2.trans sorted).trans (high j hj).1
  have erase h z S (sz : S.card=T.card) (works : ok S h z) : ok T h z := by
    obtain ⟨nn, lim⟩ := works; refine ⟨nn, ?_⟩
    by_cases eq : S=T
    · simpa only [← eq] using lim
    have miss : ∃ j, j ∈ T ∧ j ∉ S := by
      by_contra! no; exact eq (eq_of_subset_of_card_le no sz.le).symm
    have extra : ∃ i, i ∈ S ∧ i ∉ T := by
      by_contra! no; exact eq (eq_of_subset_of_card_le no sz.ge)
    obtain ⟨j, jt, js⟩ := miss; obtain ⟨k, ks, kt⟩ := extra
    have lo i (hi : i ∉ S) := abs_le.mp (show |D i - (-p * h)|≤z by simpa [cash, hi] using lim i)
    have up i (hi : i ∈ S) := abs_le.mp (show |D i - q * h|≤z by simpa [cash, hi, q] using lim i)
    intro i; by_cases it : i ∈ T <;> by_cases ins : i ∈ S
    · simpa [cash, it, ins] using lim i
    · simp only [cash, it,↓reduceIte]; change |D i - q * h|≤z
      apply abs_le.mpr; constructor <;> linarith only [(up k ks).1, (lo i ins).2, ordered k i kt it,
        mul_nonneg pp.le nn, mul_nonneg qp.le nn]
    · simp only [cash, it,↓reduceIte]; apply abs_le.mpr; constructor <;>
        linarith only [(up i ins).1, (lo j js).2, ordered i j it jt,
          mul_nonneg pp.le nn, mul_nonneg qp.le nn]
    · simpa [cash, it, ins] using lim i
  have fit h z : ok T h z ↔ L z≤h ∧ h≤U z := by
    dsimp [L, U]; simp only [max_le_iff, le_min_iff, div_le_iff₀ pp, div_le_iff₀ qp,
      le_div_iff₀ pp, le_div_iff₀ qp]; constructor
    · rintro ⟨nn, okh⟩; have v := abs_le.mp (okh a); have w := abs_le.mp (okh b)
      have y := abs_le.mp (okh c); have x := abs_le.mp (okh e)
      simp only [cash, outer.1, outer.2.1, outer.2.2.1, outer.2.2.2,↓reduceIte] at v w y x
      dsimp [q]
      exact ⟨⟨nn, by linarith [v.1], by linarith [x.2]⟩, by linarith [w.2], by linarith [y.1]⟩
    · rintro ⟨⟨nn, v, w⟩, y, x⟩; refine ⟨nn, ?_⟩; intro i; by_cases mem : i ∈ T
      · simp only [cash, mem,↓reduceIte]; change |D i - q * h|≤z; apply abs_le.mpr
        exact ⟨by linarith only [x, (high i mem).1], by linarith only [w, (high i mem).2]⟩
      · simp only [cash, mem,↓reduceIte]; apply abs_le.mpr
        exact ⟨by linarith only [v, (low i mem).1], by linarith only [y, (low i mem).2]⟩
  have room z : L z≤U z ↔ K≤z := by
    have rel : p * z + q * z=z := by linear_combination z * pq
    have s1 : 0≤(z - D b) / p ↔ D b≤z := by
      rw [le_div_iff₀ pp]; constructor <;> intro h <;> linarith
    have s2 : 0≤(D c + z) / q ↔ -D c≤z := by
      rw [le_div_iff₀ qp]; constructor <;> intro h <;> linarith
    have s3 : (-z - D a) / p≤(z - D b) / p ↔ (D b - D a) / 2≤z := by
      rw [div_le_div_iff_of_pos_right pp]; constructor <;> intro h <;> linarith
    have s4 : (D e - z) / q≤(D c + z) / q ↔ (D e - D c) / 2≤z := by
      rw [div_le_div_iff_of_pos_right qp]; constructor <;> intro h <;> linarith
    have s5 : (D e - z) / q≤(z - D b) / p ↔ p * D e + q * D b≤z := by
      rw [div_le_div_iff₀ qp pp]; constructor <;> intro h <;> nlinarith only [h, rel]
    have s6 : (-z - D a) / p≤(D c + z) / q ↔ -(q * D a + p * D c)≤z := by
      rw [div_le_div_iff₀ pp qp]; constructor <;> intro h <;> nlinarith only [h, rel]
    dsimp only [L, U, K]; simp only [le_min_iff, max_le_iff, s1, s2, s3, s4, s5, s6]; tauto
  have kn : 0≤K := by
    have le : (D b - D a) / 2≤K := (le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))
    linarith only [le, (low a outer.1).2]
  rw [max_eq_right kn]; refine ⟨?_,⟨L K, (fit ..).2 ⟨le_rfl, (room K).2 le_rfl⟩⟩, ?_⟩
  · intro h z
    exact ⟨fun ⟨S, s, v⟩ => (fit ..).1 (erase h z S s v), fun v => ⟨T, rfl, (fit ..).2 v⟩⟩
  · rintro z ⟨h, v⟩; have e := (fit ..).1 v; exact (room z).1 (e.1.trans e.2)

end MathlibExt.GameTheory.BalancedTriggerSettlement
