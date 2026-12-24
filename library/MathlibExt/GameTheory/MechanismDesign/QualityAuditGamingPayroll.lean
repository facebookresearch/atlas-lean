/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Paying for real quality when a failed check can be promoted -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QualityAuditGamingPayroll

/-- **Net worker payoff under a quality bonus and an independent audit.** Effort $x$
produces genuine success with probability $x$. A failed check can be promoted with
probability $y$ and passes only if not audited, with independent probability $g$.
Both efforts lie in the unit interval. A passing check pays $B$; effort costs are
$(x²+y²)/2$. Genuine success is paid even when the check is audited.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, considers
unilateral payoff comparisons. The quality check and audit are specified here. -/
def net (B g x y : ℝ) := B * (x + (1 - x) * y * g) - (x ^ 2 + y ^ 2) / 2

/-- **An audit can optimally allow false passes even at arbitrarily small positive cost.**
Fix genuine quality $0<t<1/2$. Index contracts by desired promotion effort $z$ in
$[0,t]$. The no-audit probability is $g=z/(t(1-t)+z²)$ and the bonus is
$B=t+z²/(1-t)$. These contracts cover every audit frequency and each uniquely
induces $(t,z)$. Count the expected bonus and an additional cost $a$ per audit.
At $a=0$ full audit is cheapest. Every interior $z$ is uniquely cheapest at one
positive marginal price $L(z)$ given below, and these prices cover the interval
between zero and $L(t)$. For $a≥L(t)$ no audit is uniquely cheapest. Thus no
strictly positive inspection cost justifies auditing every observation.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares own-action
payoffs. The quality implementation and optimal audit bill are derived here. -/
theorem audits (t : ℝ) (target : t ∈ Set.Ioo 0 (1 / 2)) :
    let T := t * (1 - t); let J := Set.Icc (0 : ℝ) t; let d := fun z : ℝ => T + z ^ 2
    let g := fun z : ℝ => z / d z; let B := fun z : ℝ => t + z ^ 2 / (1 - t)
    let L := fun z : ℝ => 2 * z * (d z) ^ 2 / ((1 - t) * (T - z ^ 2))
    let cost := fun a z => B z * (t + (1 - t) * z * g z) + a * (1 - g z)
    let best := fun a z => z ∈ J ∧ ∀ y ∈ J, cost a z≤cost a y
    (∀ z ∈ J,∀ x y : ℝ, net (B z) (g z) x y≤net (B z) (g z) t z ∧
      (net (B z) (g z) x y=net (B z) (g z) t z ↔ x=t ∧ y=z)) ∧
      g 0=0 ∧ g t=1 ∧ StrictMonoOn g J ∧ (∀ a ∈ Set.Icc (0 : ℝ) 1,∃ z ∈ J, g z=a) ∧
      StrictMonoOn L J ∧ L 0=0 ∧
        (∀ a ∈ Set.Icc (0 : ℝ) (L t),∃ z ∈ J, L z=a ∧ ∀ y, best a y ↔ y=z) ∧
          ∀ a≥L t,∀ y, best a y ↔ y=t := by
  intro T J d g B L cost best; have tp := target.1; have th := target.2
  have rem : 0<1 - t := by linarith
  have Tp : 0<T := mul_pos tp rem
  have delta z : 0<d z := by dsimp [d]; positivity
  have width z (hz : z ∈ J) : 0<T - z ^ 2 := by
    dsimp [T]; nlinarith only [mul_nonneg (sub_nonneg.mpr hz.2) (show 0≤t + z by linarith [hz.1]),
      mul_pos tp (show 0<1 - 2 * t by linarith)]
  have prod z : B z * g z=z / (1 - t) := by
    dsimp [B, g, d, T]; field_simp [show t * (1 - t) + z ^ 2≠0 from (delta z).ne']
  have payroll a z : cost a z=t ^ 2 + z ^ 2 / (1 - t) + a * (1 - g z) := by
    dsimp only [cost]; have h := prod z; dsimp [B] at h ⊢
    field_simp [rem.ne'] at h ⊢; nlinarith only [congrArg ((1 - t) * z*·) h, h]
  have inc : StrictMonoOn g J := by
    intro x hx y hy lt; apply (div_lt_div_iff₀ (delta _) (delta _)).2
    have pos : 0<T - x * y := by nlinarith only [width y hy, mul_nonneg hy.1 (sub_nonneg.mpr lt.le)]
    dsimp [d]; nlinarith only [mul_pos (sub_pos.mpr lt) pos]
  have denom z (hz : z ∈ J) := mul_pos rem (width z hz)
  have Lup : StrictMonoOn L J := by
    intro x hx y hy lt; apply (div_lt_div_iff₀ (denom x hx) (denom y hy)).2
    have sq : x ^ 2≤y ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr lt.le) (add_nonneg hx.1 hy.1)]
    have dl : d x≤d y := by dsimp [d]; linarith only [sq]
    have xx := mul_lt_mul_of_pos_right lt (sq_pos_of_pos (delta x))
    have yy := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (delta x).le dl) hy.1
    have numer : 2 * x * (d x) ^ 2<2 * y * (d y) ^ 2 := by nlinarith only [xx, yy]
    have ds : (1 - t) * (T - y ^ 2)≤(1 - t) * (T - x ^ 2) := by gcongr
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos numer ds
      (mul_nonneg (by linarith [hx.1]) (sq_nonneg _)) (denom x hx)
  have support z (hz : z ∈ J) y (hy : y ∈ J) :
      (y - z) ^ 2 / (1 - t)≤cost (L z) y - cost (L z) z := by
    rw [payroll, payroll]; have id :
        (y ^ 2 - z ^ 2) / (1 - t) - (L z) * (g y - g z) - (y - z) ^ 2 / (1 - t)=
          2 * z * (y - z) ^ 2 * (y * (T - z ^ 2) + 2 * z * T) / ((1 - t) * (T - z ^ 2) * d y) := by
      dsimp [L, g, d]; have a := (delta y).ne'; have b := (delta z).ne'
      dsimp [d] at a b; field_simp [rem.ne', (width z hz).ne', a, b]; ring
    have nn : 0≤2 * z * (y - z) ^ 2 * (y * (T - z ^ 2) + 2 * z * T)/
        ((1 - t) * (T - z ^ 2) * d y) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith [hz.1]) (sq_nonneg _))
        (add_nonneg (mul_nonneg hy.1 (width _ hz).le) (by positivity [hz.1])))
          (mul_nonneg (denom _ hz).le (delta _).le)
    rw [sub_div] at id; nlinarith only [id, nn]
  have z0 : (0 : ℝ) ∈ J := ⟨le_rfl, tp.le⟩; have zt : t ∈ J := ⟨tp.le, le_rfl⟩
  have criterion z (hz : z ∈ J) a (adv : ∀ y ∈ J, (L z - a) * (g y - g z)≥0) :
      ∀ y, best a y ↔ y=z := by
    have strict y (hy : y ∈ J) (ne : y≠z) : cost a z<cost a y := by
      have h := support z hz y hy; rw [payroll, payroll] at h ⊢
      nlinarith only [h, adv y hy, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) rem]
    intro y; constructor
    · rintro ⟨hy, minimal⟩; by_contra ne; exact (strict y hy ne).not_ge (minimal _ hz)
    · intro same; rw [same]; refine ⟨hz, ?_⟩; intro y hy; by_cases eq : y=z
      · rw [eq]
      · exact (strict _ hy eq).le
  have L0 : L 0=0 := by simp [L]
  have start : g 0=0 := by simp [g]
  have last : g t=1 := by dsimp [g, d, T]; apply (div_eq_iff (delta t).ne').2; ring
  refine ⟨?_, start, last, inc, ?_, Lup, L0, ?_, ?_⟩
  · intro z hz x y; let m := g z * B z
    have m0 : 0≤m := by dsimp [m]; rw [mul_comm, prod]; exact div_nonneg hz.1 rem.le
    have m1 : m<1 := by dsimp [m]; rw [mul_comm, prod]; apply (div_lt_iff₀ rem).2; linarith [hz.2]
    have mz : m * (1 - t)=z := by
      dsimp [m]; rw [mul_comm (g z) (B z), prod, div_mul_cancel₀ _ rem.ne']
    have bz : B z=t + m * z := by dsimp [B, m]; rw [mul_comm (g z), prod]; ring
    have gap : net (B z) (g z) t z - net (B z) (g z) x y=
        (1 - m) * ((x - t) ^ 2 + (y - z) ^ 2) / 2 + m * ((x - t) + (y - z)) ^ 2 / 2 := by
      dsimp [net]; dsimp only [m] at bz mz ⊢
      nlinarith only [congrArg (x*·) bz, congrArg (t*·) bz, congrArg (y*·) mz, congrArg (z*·) mz]
    have nx := mul_nonneg (sub_nonneg.mpr m1.le) (sq_nonneg (x - t))
    have ny := mul_nonneg (sub_nonneg.mpr m1.le) (sq_nonneg (y - z))
    have both := mul_nonneg m0 (sq_nonneg ((x - t) + (y - z)))
    refine ⟨by nlinarith only [gap, nx, ny, both], ?_, ?_⟩
    · intro tie; constructor <;> by_contra ne
      · nlinarith only [gap, tie, ny, both,
          mul_pos (sub_pos.mpr m1) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · nlinarith only [gap, tie, nx, both,
          mul_pos (sub_pos.mpr m1) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro ⟨rfl, rfl⟩; rfl
  · intro a ha; apply intermediate_value_Icc tp.le (f := g)
    · dsimp [g, d]; fun_prop (disch := intro z _; exact (delta z).ne')
    · rwa [start, last]
  · intro a ha; have cont : ContinuousOn L J := by
      dsimp [L, d]; fun_prop (disch := intro z hz; exact (denom z hz).ne')
    obtain ⟨z, hz, eq⟩ := intermediate_value_Icc tp.le cont
      (show a ∈ Set.Icc (L 0) (L t) by rwa [L0])
    exact ⟨z, hz, eq, criterion _ hz a (by rw [eq]; simp)⟩
  · intro a high; apply criterion _ zt; intro y hy
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr high)
      (sub_nonpos.mpr (inc.monotoneOn hy zt hy.2))

end MathlibExt.GameTheory.QualityAuditGamingPayroll
