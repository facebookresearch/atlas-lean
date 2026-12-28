/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.JointPropagation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the physical duration before its mesh. The cost of the propagation is bounded
by an exponential in the duration, not an exponential in the number of mesh points. -/

@[expose] public section

namespace FourFiveColouring

namespace NibbleStability

/-- **Coefficient for accumulated trajectory error.** For geometric cap $K$, one-step error cap
$A$ and initial density cap $U$, use $3A+120K^2+3K+12(1+U)(8+3U)^2+1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def speed (K A U : ℝ) := 3*A+120*K^2+3*K+ExposureSchedule.defect U+1

/-- **Error allowance at finite mesh time.** Given growth coefficient $C$, mesh width $\eta$ and
integer time $i$, the allowance is $(1+C\eta)^i(\eta+Ci\eta^2)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
def tube (C η : ℝ) (i : ℕ) := (1+C*η)^i * (η+C*i*η^2)

/-- **Growth of the tracking allowance.** For $C,\eta\geq0$, multiplying the allowance at time $i$
by $1+C\eta$ and adding $C\eta^2$ gives at most the allowance at time $i+1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem tube_next {C η : ℝ} (C0 : 0 ≤ C) (p : 0 ≤ η) (i : ℕ) :
    (1 + C*η) * tube C η i + C*η^2 ≤ tube C η (i+1) := by
  have g : 1 ≤ 1+C*η := by linarith only [mul_nonneg C0 p]
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := i+1) g) (mul_nonneg C0 (sq_nonneg η))
  unfold tube; rw [pow_succ (1+C*η) i] at h ⊢; push_cast; linarith only [h]

/-- **Window length for a target uncovered fraction.** Given $b>0$, there is a duration $h>0$ with
$8e^{-h/4}<b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem duration {b : ℝ} (hb : 0 < b) : ∃ h : ℝ, 0 < h ∧ 8 * Real.exp (-h / 4) < b := by
  let h := 4*(1+|Real.log (b/8)|)
  have p : 0 < h := by dsimp [h]; positivity
  refine ⟨h,p,?_⟩
  have lt : -h/4 < Real.log (b/8) := by dsimp [h]; linarith only [neg_abs_le (Real.log (b/8))]
  have e := Real.exp_lt_exp.mpr lt
  rw [Real.exp_log (by positivity)] at e; linarith only [e]

/-- **Choosing two windows at fixed duration.** Suppose $h,f>0$, $C,K\geq1$, $U\geq0$ and
$8e^{-h/4}<b$. There are $m$ and $0<\eta\leq1/2$ with $m\eta=h$, $\eta(8+3U)\leq1/4$,
$K^2\eta\leq1/48$ and $0\leq1-\eta/4<1$. Moreover $8(1-\eta/4)^m<b$ and the tracking allowance is
at most both $1$ and $f/2$ through time $2m$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mesh {h f C K U b : ℝ} (hh : 0 < h) (hf : 0 < f) (hC : 1 ≤ C) (hK : 1 ≤ K)
    (hU : 0 ≤ U) (dur : 8 * Real.exp (-h / 4) < b) :
    ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ (m:ℝ)*η = h ∧ η*(8+3*U) ≤ 1/4 ∧
      K^2*η ≤ 1/48 ∧ 0 ≤ 1-η/4 ∧ 1-η/4 < 1 ∧ 8*(1-η/4)^m < b ∧
      ∀ i ≤ 2*m, tube C η i ≤ 1 ∧ tube C η i ≤ f/2 := by
  let G := Real.exp (2*h*C) * (1+2*h*C)
  let cap := min (1/2:ℝ) (min (1/(4*(8+3*U))) (min (1/(48*K^2)) (min 1 (f/2)/G)))
  have C0 := zero_lt_one.trans_le hC
  have K0 := zero_lt_one.trans_le hK
  have G0 : 0 < G := by dsimp [G]; positivity
  have p : 0 < cap := by dsimp [cap]; positivity
  obtain ⟨m,nm⟩ := exists_nat_gt (h/cap)
  have mp : 0 < (m:ℝ) := (div_pos hh p).trans nm
  let η := h/m
  have pη : 0 < η := div_pos hh mp
  have ec : η ≤ cap := (div_le_iff₀ mp).mpr (by have hmesh := (div_lt_iff₀ p).mp nm; linarith)
  have e : (m:ℝ)*η = h := by dsimp [η]; field_simp
  have half : η ≤ 1/2 := ec.trans (min_le_left ..)
  have x := ec.trans (min_le_right ..)
  have a := (le_div_iff₀ (by positivity)).mp (x.trans (min_le_left ..))
  have yy := x.trans (min_le_right ..)
  have r := (le_div_iff₀ (by positivity)).mp (yy.trans (min_le_left ..))
  have s := (le_div_iff₀ G0).mp (yy.trans (min_le_right ..))
  have non : 0 ≤ 1-η/4 := by linarith
  refine ⟨m,η,pη,half,e,by linarith only [a],by linarith only [r],non,by linarith,?_,?_⟩
  · have base : 1-η/4 ≤ Real.exp (-η/4) := by linarith only [Real.add_one_le_exp (-η/4)]
    have pow := pow_le_pow_left₀ non base m
    rw [← Real.exp_nat_mul, show (m:ℝ)*(-η/4) = -h/4 by linarith only [e]] at pow
    linarith only [pow,dur]
  · intro i hi
    have time : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
    have e0 := mul_le_mul_of_nonneg_right time pη.le
    have b0 : 0 ≤ 1+C*η := by positivity
    have base : 1+C*η ≤ Real.exp (C*η) := by linarith only [Real.add_one_le_exp (C*η)]
    have pow := pow_le_pow_left₀ b0 base i
    rw [← Real.exp_nat_mul] at pow
    have bound : tube C η i ≤ min 1 (f/2) := by
      refine le_trans (b := G*η) ?_ ((mul_comm ..).le.trans s)
      dsimp [tube,G]
      rw [mul_assoc (Real.exp (2*h*C))]
      apply mul_le_mul (pow.trans (Real.exp_le_exp.mpr ?_)) _ (by positivity) (Real.exp_pos _).le
      · nlinarith only [mul_le_mul_of_nonneg_right e0 C0.le,congrArg (fun x : ℝ => 2*x*C) e]
      · nlinarith only [mul_le_mul_of_nonneg_right e0 (mul_nonneg C0.le pη.le),
          congrArg (fun x : ℝ => 2*x*C*η) e]
    exact ⟨bound.trans (min_le_left ..), bound.trans (min_le_right ..)⟩

end NibbleStability

attribute [inherit_doc NibbleStability.tube] NibbleStability.tube.eq_1

end FourFiveColouring
