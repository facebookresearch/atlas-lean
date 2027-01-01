/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Calibrating backtrack bias from return-only records

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan defines finite walk transitions. The
incoming-edge odds tilt, the doubled probe and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.BacktrackOddsProbeCalibration
open Finset

/-- **A return-only reading at a vertex with a tilted incoming edge.** If the
unguided row assigns $p$ to the neighbor from which the walk arrived, multiply its
weight by $k$ and renormalize the row. A detector reports a fixed multiple $e$ of the
resulting return probability. All other departures are indistinguishable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan gives the finite walk transition model. The
tilted return and its observation gain are defined here. -/
noncomputable def reading (p k e : ℝ) := e * (k*p/(k*p+(1-p)))

/-- **One doubled return probe calibrates a gain shared across all incoming edges.**
For two strictly interior normalized rows on the same finite set, suppose both backtrack
multipliers and reporting gains are positive. Equal ordinary readings for every incoming
neighbor and one additional equal reading with doubled multiplier at one named neighbor
force identical gains, multipliers and rows. The gain need not be bounded by one if the
readings are treated as intensities rather than probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–37. Vadhan studies powers of finite transition tables.
Calibration from binary return probes with an unknown reporting gain is proved here. -/
theorem identify {I : Type*} [Fintype I] (a b : I → ℝ) (i : I) (k l e g : ℝ)
    (pa : ∀ j, 0 < a j ∧ a j < 1) (pb : ∀ j, 0 < b j ∧ b j < 1)
    (sa : ∑ j, a j = 1) (sb : ∑ j, b j = 1)
    (pk : 0 < k) (pl : 0 < l) (pe : 0 < e) (pg : 0 < g) :
    ((∀ j,reading (a j) k e=reading (b j) l g) ∧
      reading (a i) (2*k) e=reading (b i) (2*l) g) ↔ a=b ∧ k=l ∧ e=g := by
  have pos (p K : ℝ) (hp : 0 < p ∧ p < 1) (hK : 0 < K) : 0 < K*p+(1-p) :=
    add_pos (mul_pos hK hp.1) (sub_pos.mpr hp.2)
  have gain (p K E : ℝ) (hp : 0 < p ∧ p < 1) (hK : 0 < K) (hE : 0 < E) :
      let u := reading p K E; let v := reading p (2*K) E
      0 < 2*u-v ∧ E*(2*u-v)=u*v := by
    dsimp only [reading]; have h := pos p K hp hK; have t := pos p (2*K) hp (by positivity)
    constructor
    · have eq : 2*(E*(K*p/(K*p+(1-p))))-E*(2*K*p/(2*K*p+(1-p)))=
          2*E*(K*p)^2/((K*p+(1-p))*(2*K*p+(1-p))) := by field_simp [h.ne',t.ne']; ring
      rw [eq]; exact div_pos (mul_pos (mul_pos (by norm_num) hE) (pow_pos (mul_pos hK hp.1) 2))
        (mul_pos h t)
    · field_simp [h.ne',t.ne']; ring
  constructor
  · rintro ⟨all,extra⟩; obtain ⟨nz,one⟩ := gain _ k e (pa i) pk pe
    have two := (gain _ l g (pb i) pl pg).2; rw [← all i,← extra] at two
    have eg : e=g := mul_right_cancel₀ nz.ne' (one.trans two.symm)
    subst g; have same j := mul_left_cancel₀ pe.ne' (all j)
    have cross j : k*a j*(1-b j)=l*b j*(1-a j) := by
      have h := (div_eq_div_iff (pos _ _ (pa j) pk).ne' (pos _ _ (pb j) pl).ne').mp (same j)
      linear_combination h
    have force (x y : I → ℝ) (K L : ℝ) (py : ∀ j,0 < y j ∧ y j < 1)
        (px : ∀ j,0 < x j ∧ x j < 1) (hp : 0 < K) (xy : ∀ j,K*x j*(1-y j)=L*y j*(1-x j))
        (small : K<L) : ∑ j,y j < ∑ j,x j := by
      let _ : Nonempty I := ⟨i⟩
      apply sum_lt_sum_of_nonempty univ_nonempty; intro j _
      have lt := mul_lt_mul_of_pos_right small (mul_pos (py j).1 (sub_pos.mpr (px j).2))
      apply (mul_lt_mul_iff_right₀ hp).mp; nlinarith only [xy j,lt]
    have kl : k=l := by
      rcases lt_trichotomy k l with h|h|h
      · have := force a b k l pb pa pk cross h; linarith
      · exact h
      · have := force b a l k pa pb pl (fun j ↦ (cross j).symm) h; linarith
    subst l; refine ⟨funext fun j ↦ ?_,rfl,rfl⟩; apply mul_left_cancel₀ pk.ne'
    linear_combination cross j
  · rintro ⟨rfl,rfl,rfl⟩; exact ⟨fun _ ↦ rfl,rfl⟩

end MathlibExt.Probability.BacktrackOddsProbeCalibration
