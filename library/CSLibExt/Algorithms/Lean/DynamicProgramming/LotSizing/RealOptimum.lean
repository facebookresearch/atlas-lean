/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LotSizing
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-!
# A computed rational plan is optimal among real purchase quantities

Real orders are not assumed rational or integral. Apply the real exchange theorem
first, then lift its block cuts back to the original rational rows. Only the cut
indices are transported: arbitrary competitor order quantities are never rounded.
-/

public section
namespace Cslib.Algorithms.Lean.LotSizing

/-- **Interpret a rational input period in the real inventory model.**

Source: exact scalar extension of the four original coefficients. -/
@[expose] def realPeriod (p : Period ℚ) : Period ℝ := ⟨p.demand,p.setup,p.price,p.hold⟩

/-- **Interpret an original rational order and stock pair without rounding.**

Source: exact embedding of rational quantities in the reals. -/
@[expose] def realAction (a : ℚ × ℚ) : ℝ × ℝ := (a.1,a.2)

private theorem real_fee (k x : ℚ) :
    ((FixedCharge.fee k x : ℚ) : ℝ) = FixedCharge.fee (k : ℝ) x := by
  by_cases h : 0 < x <;> simp [FixedCharge.fee,h,Rat.cast_pos]

private theorem real_charge (p : Period ℚ) (q z : ℚ) : ((charge p q z : ℚ) : ℝ) =
    charge (realPeriod p) q z := by simp [charge,realPeriod,real_fee]

private theorem real_need (ps : List (Period ℚ)) :
    need (ps.map realPeriod) = ((need ps : ℚ) : ℝ) := by
  induction ps with
  | nil => simp [need]
  | cons p ps ih =>
    change (p.demand : ℝ) + need (ps.map realPeriod) = ((p.demand + need ps : ℚ) : ℝ)
    rw [ih,Rat.cast_add]

private theorem real_carry (ps : List (Period ℚ)) (z : ℚ) :
    carry (ps.map realPeriod) (z : ℝ) = ((carry ps z : ℚ) : ℝ) := by
  induction ps with
  | nil => simp [carry]
  | cons p ps ih =>
    simp only [List.map_cons,carry,real_need,realPeriod,ih,Rat.cast_add,Rat.cast_mul]

private def realLot (b : Lot ℚ) : Lot ℝ := ⟨realPeriod b.first,b.later.map realPeriod⟩

private theorem real_bill (b : Lot ℚ) (z : ℚ) : (realLot b).bill (z : ℝ) = (b.bill z : ℝ) := by
  change FixedCharge.fee (b.first.setup : ℝ) (need (b.rows.map realPeriod) + z) +
    b.first.price*(need (b.rows.map realPeriod)+z) + carry (b.rows.map realPeriod) z = _
  simp only [Lot.bill,real_need,real_carry,Rat.cast_add,Rat.cast_mul,real_fee]

private theorem real_value (bs : List (Lot ℚ)) (z : ℚ) :
    value (bs.map realLot) (z : ℝ) = ((value bs z : ℚ) : ℝ) := by
  induction bs generalizing z with
  | nil => simp [value]
  | cons b bs ih => simpa only [List.map_cons,value,Rat.cast_add,real_bill,Rat.cast_zero] using
                      congrArg (· + (b.bill z : ℝ)) (ih 0)

private theorem lift_cuts (bs : List (Lot ℝ)) (ps : List (Period ℚ))
    (eq : ps.map realPeriod = horizon bs) :
    ∃ qs, horizon qs = ps ∧ qs.map realLot = bs := by
  induction bs generalizing ps with
  | nil =>
    have nil : ps = [] := by simpa [horizon] using eq
    subst ps; exact ⟨[],rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨pre,last,rfl,hpre,hlast⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨qs,cov,rfl⟩ := ih pre hpre; cases last with
    | nil => contradiction
    | cons x xs =>
      have h := List.cons.inj hlast; let q : Lot ℚ := ⟨x,xs⟩
      have beq : realLot q = b := by cases b; simp_all [realLot,q,Lot.rows]
      exact ⟨q::qs,by simp [horizon,cov,q,Lot.rows],by simp [beq]⟩

/-- **Rational execution replays as a real execution at exactly the cast cost.**

Source: preservation of balance, nonnegativity, setup activation and period charges. -/
theorem Run.toReal {b : Bool} {i : ℚ} {ps a t C} (h : Run b i ps a t C) :
    Run b (i : ℝ) (ps.map realPeriod) (a.map realAction) (t : ℝ) (C : ℝ) := by
  induction h with
  | nil => simpa using (Run.nil (strict := b) (initial := (i : ℝ)))
  | @snoc ps acts t C p q z _ hq hz bal rule ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,Rat.cast_add,real_charge,realAction]
    apply ih.snoc (by exact_mod_cast hq) (by exact_mod_cast hz) (by
      change (t : ℝ)+q=(p.demand : ℝ)+z; exact_mod_cast bal)
    intro strict; rcases rule strict with e|e <;> simp [e]

-- Competitors meet demand without backlog and pay a setup precisely on positive orders; they need
-- not be block plans.
/-- **The actual rational solver output attains the real optimum.** If every period of `ps`
satisfies `Good`, then the actions of `solve ps`, read as real numbers, form a real run on the real
periods that starts and ends with zero stock, costs `(solve ps).1`, and orders positively only on
entering with zero stock; and every real run on those periods that starts and ends with zero stock
costs at least `(solve ps).1`.

Source: real zero-inventory exchange followed by transport of the block cuts to the
rational prefix DP; direct bridge proved here. -/
theorem real_optimal (ps : List (Period ℚ)) (ok : ∀ p ∈ ps, Good p) :
    Run true 0 (ps.map realPeriod) ((solve ps).2.map realAction) 0 ((solve ps).1 : ℝ) ∧
      ∀ qs C, Run false 0 (ps.map realPeriod) qs 0 C → ((solve ps).1 : ℝ) ≤ C := by
  refine ⟨by simpa using ((solve_spec ps ok).1.toReal),?_⟩
  intro qs C exec
  have pos : ∀ p ∈ ps.map realPeriod, Good p := by
    intro p m; obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m; obtain ⟨a,b,c⟩ := ok r mem
    change 0 ≤ (r.demand : ℝ) ∧ 0 ≤ (r.setup : ℝ) ∧ 0 ≤ (r.hold : ℝ)
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩
  obtain ⟨bs,cov,_,le⟩ := normalize exec pos
  obtain ⟨Q,hQ,rfl⟩ := lift_cuts bs ps cov.symm
  have best : Best ps (record ps) := by
    simpa [record] using table_best ps ps.length ps.length le_rfl le_rfl
  have lower : ((solve ps).1 : ℝ) ≤ (value Q 0 : ℚ) := by exact_mod_cast best.2.2 Q hQ
  exact lower.trans (by simpa only [← real_value Q 0,Rat.cast_zero] using le)

end Cslib.Algorithms.Lean.LotSizing
