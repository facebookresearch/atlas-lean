/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Fairness with a random entrance to a fixed offer cycle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CyclicOfferStartFairness

/-- **Conditional first-recipient share on a cyclic offer list.** Three named
recipients independently accept with probabilities $p,q,r$. Assume a positive chance of
at least one acceptance. Draw the starting point with probabilities $x,y,z$ independently
of the acceptance vector. Make one pass in cyclic order, stopping at the first acceptance.
The first-named recipient is reached immediately
from its own entrance, after one refusal from the third, or after two refusals from
the second. Normalize by the probability that someone accepts. Rotate the inputs
to compute the other two conditional shares.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, concerns randomized
choices. The fixed rotation and first-acceptance rule are specified here. -/
def received (p q r x y z : ℝ) :=
  p * (x + (1 - r) * z + (1 - r) * (1 - q) * y) / (1 - (1 - p) * (1 - q) * (1 - r))

/-- **The fairest entrance lottery can leave an entrance entirely unused.** Assume
mutually independent acceptances with probabilities $0<p,q,r<1$, as in `received`. The
scheduler mixes only the three rotations of the list, independently of the acceptance vector. For
the first recipient form $A$ as the maximum of $1/p$, $(1-r)/r$ and $(1-r)(1-q)/q$; form $B,C$ by
rotation. The largest simultaneous floor on all three conditional shares is $t=1/(pA+qB+rC)$. At
this floor their shares are uniquely $tpA,tqB,trC$. The starting probabilities are also unique: the
first is $t(A-(1-r)C)$, and the others follow by rotation. In particular an entrance is unused
exactly when its preceding refusal can already supply its required reach.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the randomized
choice context. The conditional fairness bound and entrance probabilities are derived here. -/
theorem fairness (p q r : ℝ) (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (hr : r ∈ Set.Ioo 0 1) :
    let reach := fun i j k : ℝ => max (1 / i) (max ((1 - k) / k) ((1 - k) * (1 - j) / j))
    let A := reach p q r; let B := reach q r p; let C := reach r p q
    let t := 1 / (p * A + q * B + r * C)
    let X := t * (A - (1 - r) * C); let Y := t * (B - (1 - p) * A); let Z := t * (C - (1 - q) * B)
    let ok := fun x y z e : ℝ => 0≤x ∧ 0≤y ∧ 0≤z ∧ x + y + z=1 ∧
      e≤received p q r x y z ∧ e≤received q r p y z x ∧ e≤received r p q z x y
    ok X Y Z t ∧ (∀ e, (∃ x y z, ok x y z e) ↔ e≤t) ∧
      ∀ x y z, ok x y z t ↔ x=X ∧ y=Y ∧ z=Z := by
  intro reach A B C t X Y Z ok; have pp := hp.1; have qp := hq.1; have rp := hr.1
  have vP := sub_pos.mpr hp.2; have vQ := sub_pos.mpr hq.2; have vR := sub_pos.mpr hr.2
  let d := 1 - (1 - p) * (1 - q) * (1 - r)
  have full : 0<d := by
    have l := mul_lt_mul_of_pos_right (show 1 - p<1 by linarith) vQ
    have m := mul_lt_mul_of_pos_right (show (1 - p) * (1 - q)<1 by linarith) vR
    dsimp [d]; linarith
  have close i j k (ip : i ∈ Set.Ioo (0 : ℝ) 1) (jp : j ∈ Set.Ioo (0 : ℝ) 1)
      (kp : k ∈ Set.Ioo (0 : ℝ) 1) : (1 - k) * reach k i j≤reach i j k := by
    have a := sub_pos.mpr ip.2; have b := sub_pos.mpr jp.2; have c := sub_pos.mpr kp.2
    have cycle : (1 - k) * (1 - j) * (1 - i)≤1 := by
      have s := mul_le_mul_of_nonneg_right (show 1 - k≤1 by linarith only [kp.1]) b.le
      have l := mul_le_mul_of_nonneg_right
        (show (1 - k) * (1 - j)≤1 by linarith only [s, jp.1]) a.le
      linarith only [l, ip.1]
    dsimp [reach]; rw [mul_max_of_nonneg _ _ c.le, mul_max_of_nonneg _ _ c.le]; apply max_le
    · apply le_trans _ ((le_max_left ..).trans (le_max_right ..)); ring_nf; exact le_rfl
    · apply max_le
      · apply le_trans _ ((le_max_right ..).trans (le_max_right ..)); ring_nf; exact le_rfl
      · apply le_trans _ (le_max_left ..); rw [div_eq_mul_inv, one_div];
        nlinarith only [mul_le_mul_of_nonneg_right cycle (inv_nonneg.mpr ip.1.le)]
  have pA : 0<A := (one_div_pos.mpr pp).trans_le (le_max_left ..)
  have pB : 0<B := (one_div_pos.mpr qp).trans_le (le_max_left ..)
  have pC : 0<C := (one_div_pos.mpr rp).trans_le (le_max_left ..)
  have mass : t * (p * A + q * B + r * C)=1 := one_div_mul_cancel (by positivity)
  have tp : 0<t := one_div_pos.mpr (by positivity)
  let u := fun x y z : ℝ => (x + (1 - r) * z + (1 - r) * (1 - q) * y) / d
  let v := fun x y z : ℝ => (y + (1 - p) * x + (1 - p) * (1 - r) * z) / d
  let w := fun x y z : ℝ => (z + (1 - q) * y + (1 - q) * (1 - p) * x) / d
  have data x y z : received p q r x y z=p * u x y z ∧ received q r p y z x=q * v x y z ∧
      received r p q z x y=r * w x y z ∧ u x y z - (1 - r) * w x y z=x ∧
      v x y z - (1 - p) * u x y z=y ∧
      w x y z - (1 - q) * v x y z=z := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [received, u, d]; ring
    · dsimp [received, v, d]
      rw [show (1 - q) * (1 - r) * (1 - p)=(1 - p) * (1 - q) * (1 - r) by ring]; ring
    · dsimp [received, w, d]
      rw [show (1 - r) * (1 - p) * (1 - q)=(1 - p) * (1 - q) * (1 - r) by ring]; ring
    all_goals dsimp only [u, v, w]; field_simp [full.ne']; dsimp [d]; ring
  have out : u X Y Z=t * A ∧ v X Y Z=t * B ∧ w X Y Z=t * C := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [u, v, w, X, Y, Z] <;> apply (div_eq_iff full.ne').2 <;>
      dsimp only [d] <;> ring
  have self : ok X Y Z t := by
    obtain ⟨i, j, k, _, _, _⟩ := data X Y Z
    refine ⟨mul_nonneg tp.le (sub_nonneg.mpr (close _ _ _ hp hq hr)),
      mul_nonneg tp.le (sub_nonneg.mpr (close _ _ _ hq hr hp)),
      mul_nonneg tp.le (sub_nonneg.mpr (close _ _ _ hr hp hq)),
      by dsimp [X, Y, Z]; nlinarith only [mass], ?_, ?_, ?_⟩
    all_goals first | rw [i, out.1] | rw [j, out.2.1] | rw [k, out.2.2]
    · have bound : 1 / p≤A := le_max_left ..
      nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pp).1 bound) tp.le]
    · have bound : 1 / q≤B := le_max_left ..
      nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ qp).1 bound) tp.le]
    · have bound : 1 / r≤C := le_max_left ..
      nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ rp).1 bound) tp.le]
  have dominates i j k a b c e (ip : 0 < i) (jp : 0<j) (kp : 0<k) (jn : 0≤1 - j) (kn : 0≤1 - k)
      (en : 0≤e) (l : e ≤ i * a) (m : e≤j * b) (h : e≤k * c)
      (g : (1 - k) * c≤a) (f : (1 - j) * b≤c) :
      e * reach i j k≤a := by
    dsimp [reach]; rw [mul_max_of_nonneg _ _ en, mul_max_of_nonneg _ _ en]
    refine max_le ?_ (max_le ?_ ?_)
    · rw [one_div,← div_eq_mul_inv]; apply (div_le_iff₀ ip).2; linarith only [l]
    · have z := mul_le_mul_of_nonneg_left ((div_le_iff₀ kp).2 (by linarith only [h]) : e / k≤c) kn
      calc e * ((1 - k) / k) = (1 - k) * (e / k) := by ring
           _ ≤ a := z.trans g
    · have z := mul_le_mul_of_nonneg_left ((div_le_iff₀ jp).2 (by linarith only [m]) : e / j≤b) jn
      have zz := mul_le_mul_of_nonneg_left (z.trans f) kn
      calc e * ((1 - k) * (1 - j) / j) = (1 - k) * ((1 - j) * (e / j)) := by ring
           _ ≤ a := zz.trans g
  have opt e x y z (en : 0≤e) (h : ok x y z e) : e≤t ∧ (e=t → x=X ∧ y=Y ∧ z=Z) := by
    obtain ⟨xx, yy, zz, m, lo, mi, hi⟩ := h; obtain ⟨i, j, k, ex, ey, ez⟩ := data x y z
    rw [i] at lo; rw [j] at mi; rw [k] at hi
    have l := dominates _ _ _ _ _ _ e pp qp rp vQ.le vR.le en lo mi hi (by linarith) (by linarith)
    have u0 := dominates _ _ _ _ _ _ e qp rp pp vR.le vP.le en mi hi lo (by linarith) (by linarith)
    have v0 := dominates _ _ _ _ _ _ e rp pp qp vP.le vQ.le en hi lo mi (by linarith) (by linarith)
    change e * A≤_ at l; change e * B≤_ at u0; change e * C≤_ at v0
    have total : p * u x y z + q * v x y z + r * w x y z=1 := by linarith only [ex, ey, ez, m]
    have low := mul_le_mul_of_nonneg_left l pp.le; have mid := mul_le_mul_of_nonneg_left u0 qp.le
    have high := mul_le_mul_of_nonneg_left v0 rp.le
    refine ⟨?_, ?_⟩
    · by_contra no; nlinarith only [low, mid, high, total, mass,
        mul_pos (sub_pos.mpr (lt_of_not_ge no)) (show 0<p * A + q * B + r * C by positivity)]
    · rintro rfl
      have a0 : u x y z=t * A := by
        by_contra ne
        nlinarith only [mid, high, total, mass,
          mul_lt_mul_of_pos_left (lt_of_le_of_ne l (Ne.symm ne)) pp]
      have b0 : v x y z=t * B := by
        by_contra ne
        nlinarith only [low, high, total, mass,
          mul_lt_mul_of_pos_left (lt_of_le_of_ne u0 (Ne.symm ne)) qp]
      have c0 : w x y z=t * C := by
        by_contra ne
        nlinarith only [low, mid, total, mass,
          mul_lt_mul_of_pos_left (lt_of_le_of_ne v0 (Ne.symm ne)) rp]
      rw [a0, c0] at ex; rw [a0, b0] at ey; rw [b0, c0] at ez
      dsimp [X, Y, Z]
      exact ⟨by nlinarith only [ex], by nlinarith only [ey], by nlinarith only [ez]⟩
  refine ⟨self, fun e => ⟨fun ⟨x, y, z, h⟩ => ?_, fun et => ⟨X, Y, Z, ?_⟩⟩, ?_⟩
  · by_cases en : 0≤e
    · exact (opt e _ _ _ en h).1
    · linarith only [en, tp]
  · obtain ⟨x, y, z, s, a, b, c⟩ := self; exact ⟨x, y, z, s, et.trans a, et.trans b, et.trans c⟩
  · intro x y z; constructor
    · exact fun h => (opt t x y z tp.le h).2 rfl
    · rintro ⟨rfl, rfl, rfl⟩; exact self

end MathlibExt.GameTheory.CyclicOfferStartFairness
