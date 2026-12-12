/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.Analysis.Approximation.Equioscillation
import Mathlib.Tactic.IntervalCases

/-! # The best affine approximation to the exponential on an interval -/

public section

open Set Polynomial MathlibExt.Analysis.Approximation.Equioscillation

namespace Real

/-- **Best uniform affine approximation to the exponential.** Let $a<b$ and set
$m=(e^b-e^a)/(b-a)$, $u=\log m$, and $E=(e^a+m(u-a)-m)/2$. Then $a<u<b$ and $E>0$.
The line $p(x)=e^a+m(x-a)-E$ approximates $e^x$ on $[a,b]$ with maximum absolute error $E$.
Every real polynomial of degree at most one has uniform error at least $E$ there, and the
only such polynomial attaining this error is $p$.

Source: proved here. Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf),
v6.3, §5.4, Exercise 5.4.8, p. 212, asks to prove convexity of the exponential via its chord
inequality. The optimal shift of the chord, its error and uniqueness are derived here. -/
theorem exp_affine_minimax {a b : ℝ} (hab : a < b) :
    let m := (exp b - exp a) / (b - a)
    let u := log m
    let E := (exp a + m * (u - a) - m) / 2
    let p : ℝ[X] := C m * X + C (exp a - m * a - E)
    u ∈ Ioo a b ∧ 0 < E ∧ (∀ x ∈ Icc a b, |exp x - p.eval x| ≤ E) ∧
      (∃ x ∈ Icc a b, |exp x - p.eval x| = E) ∧
      ∀ q : ℝ[X], q.natDegree ≤ 1 → ∀ e : ℝ, (∀ x ∈ Icc a b, |exp x - q.eval x| ≤ e) →
        E ≤ e ∧ (e = E → q = p) := by
  intro m u E p
  have hm : m * (b - a) = exp b - exp a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  obtain ⟨z, hz, hez⟩ := exists_hasDerivAt_eq_slope exp exp hab continuous_exp.continuousOn
    (fun x _ => hasDerivAt_exp x)
  change exp z = m at hez
  have hzu : z = u := by change z = log m; rw [← hez, log_exp]
  subst z
  have hex : exp u = m := hez
  have hpos : 0 < m := hex ▸ exp_pos u
  let line (x : ℝ) := exp a + m * (x - a)
  have hl (x : ℝ) : p.eval x = line x - E := by simp [p, line]; ring
  have hla : line a = exp a := by simp [line]
  have hlb : line b = exp b := by dsimp [line]; linarith
  have hE : line u - exp u = 2 * E := by dsimp [line,E]; rw [hex]; ring
  have hchord (x : ℝ) (hx : x ∈ Icc a b) : exp x ≤ line x := by
    rcases hx.1.eq_or_lt with e | hax
    · rw [← e, hla]
    rcases hx.2.eq_or_lt with e | hxb
    · rw [e, hlb]
    have h := convexOn_exp.secant_mono_aux2 (mem_univ a) (mem_univ b) hax hxb
    exact (show exp x ≤ exp a + m * (x - a) by linarith [(div_le_iff₀ (sub_pos.mpr hax)).mp h])
  have htan (x : ℝ) : line x - exp x ≤ line u - exp u := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x - u)) hpos.le
    rw [← hex, ← exp_add, show u + (x - u) = x by ring] at h
    dsimp [line]; rw [← hex]; linarith
  have hEp : 0 < E := by
    have h := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr hz.1.ne)) hpos
    rw [← hex, ← exp_add, show u + (a - u) = a by ring] at h
    dsimp [line] at hE; rw [← hex] at hE; linarith
  have herr (x : ℝ) (hx : x ∈ Icc a b) : |exp x - p.eval x| ≤ E := by
    rw [hl, abs_le]; constructor <;> linarith [hchord x hx, htan x]
  have prA : exp a - p.eval a = E := by rw [hl, hla]; ring
  have prB : exp b - p.eval b = E := by rw [hl, hlb]; ring
  have prU : exp u - p.eval u = -E := by rw [hl]; linarith
  let nodes : ℕ → ℝ := fun i => if i = 0 then a else if i = 1 then u else b
  have halt : Equioscillates exp a b 1 p E 1 nodes := by
    refine ⟨Or.inl rfl, (natDegree_add_le _ _).trans (max_le ?_ ?_), ?_, ?_, ?_, herr⟩
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · change (C (exp a - m * a - E)).natDegree ≤ 1
      rw [natDegree_C]; decide
    · intro i hi j hj hij
      obtain ⟨_, hi⟩ := hi; obtain ⟨_, hj⟩ := hj
      interval_cases i <;> interval_cases j <;> simp_all [nodes]
    · intro i hi; obtain ⟨_, hi⟩ := hi
      interval_cases i <;> simp [nodes, hab.le, hz.1.le, hz.2.le]
    · intro i hi; obtain ⟨_, hi⟩ := hi
      interval_cases i <;> simp [nodes, prA, prU, prB]
  refine ⟨hz, hEp, herr, ⟨a, left_mem_Icc.mpr hab.le, by rw [prA, abs_of_pos hEp]⟩, ?_⟩
  intro q hq e he
  refine ⟨le_of_not_gt (fun h => not_lt_of_equioscillates halt hq
    (fun y hy => (he y hy).trans_lt h)), ?_⟩
  rintro rfl; exact eq_of_equioscillates halt hq fun i hi => he _ (halt.2.2.2.1 i hi)

end Real
