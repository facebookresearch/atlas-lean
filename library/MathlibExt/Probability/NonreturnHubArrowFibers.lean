/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Unoriented nonreturn traces at a hub

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan evolves probabilities by walking between vertices. Here even the direction
of each recorded trace is missing and no out-and-back trace is supplied.
-/

@[expose] public section
namespace MathlibExt.Probability.NonreturnHubArrowFibers
open Finset Function

/-- **Unoriented passage across two different ports of a hub.** Each port has
opposed flows $a+x,a-x$ or $b+y,b-y$, where $a,b$ are the known traffic
midpoints and $x,y$ are signed half-currents. The score adds the two path
products. For edge flows of a stationary time-homogeneous Markov chain, dividing by the positive
hub probability gives the total probability of these two paths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan follows a walk through a vertex. The sparse unoriented port comparisons
here use no paths returning through the entering port. -/
noncomputable def pass (a b x y : ℝ) := (a+x)*(b-y)+(a-x)*(b+y)

/-- **Balance and capacity constrain reciprocal rescalings.**
A finite hub has alternating banks of ports, indexed by one successor orbit
with a named starting index. Fix their traffic midpoints. Every reference
half-current is nonzero, and the two banks balance together. For a traffic
interpretation their magnitudes must fit the midpoints. A rival must balance,
stay within the same capacities and
match the two unoriented comparisons at every index. Exactly one nonzero
factor multiplies all first-bank currents and divides all second-bank currents.
Unless the first bank balances on its own the factor is one or minus one. If
it balances, only the two displayed capacity bounds restrict the factor. Four
ports allow a factor of two while all opposed flows stay nonnegative.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan studies walk transitions. Which currents are identified when only adjacent
distinct ports can be compared is a separate question. -/
theorem scales {I : Type*} [Fintype I] (o : I) (f : I → I)
    (reach : ∀ i, ∃ n : ℕ, f^[n] o = i) (a b x y X Y : I → ℝ)
    (active : ∀ i, x i ≠ 0 ∧ y i ≠ 0)
    (bal : (∑ i, x i) + (∑ i, y i) = 0) :
    (((∑ i, X i) + (∑ i, Y i) = 0 ∧ (∀ i, |X i| ≤ a i ∧ |Y i| ≤ b i) ∧
      ∀ i, pass (a i) (b i) (x i) (y i) = pass (a i) (b i) (X i) (Y i) ∧
        pass (b i) (a (f i)) (y i) (x (f i)) = pass (b i) (a (f i)) (Y i) (X (f i))) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ((∑ i, x i) = 0 ∨ c = 1 ∨ c = -1) ∧
        (∀ i, X i = c*x i ∧ Y i = y i/c) ∧
        ∀ i, |c| * |x i| ≤ a i ∧ |y i| ≤ b i * |c|) ∧
      (∃ c : ℝ, c ≠ 1 ∧ c ≠ -1 ∧ ∀ i : Bool,
        let t : ℝ := if i then 1 else -1
        |c*t| ≤ 3 ∧ |t/c| ≤ 2 ∧ pass 3 2 t t = pass 3 2 (c*t) (t/c) ∧
          pass 2 3 t (-t) = pass 2 3 (t/c) (c*(-t))) := by
  have key (a b x y X Y : ℝ) : pass a b x y=pass a b X Y ↔ x*y=X*Y := by
    unfold pass; constructor <;> intro h
    · linear_combination -h/2
    · linear_combination -2*h
  constructor
  · constructor
    · rintro ⟨balance,bounds,h⟩
      have e i := (key ..).mp (h i).1
      have d i := (key ..).mp (h i).2
      have nz i : X i ≠ 0 ∧ Y i ≠ 0 := by
        have p : X i * Y i ≠ 0 := (e i) ▸ mul_ne_zero (active i).1 (active i).2
        exact ⟨left_ne_zero_of_mul p,right_ne_zero_of_mul p⟩
      let c := X o/x o
      have nc : c ≠ 0 := div_ne_zero (nz o).1 (active o).1
      have rows i : X i=c*x i := by
        obtain ⟨n,rfl⟩ := reach i
        induction n with
        | zero => exact (div_mul_cancel₀ _ (active o).1).symm
        | succ n ih =>
          rw [iterate_succ_apply']; let j := f^[n] o
          have t := e j; change X j=c*x j at ih; rw [ih] at t
          have v : y j=c*Y j := by apply mul_left_cancel₀ (active j).1; linear_combination t
          apply mul_left_cancel₀ (nz j).2
          have s := d j; rw [v] at s; linear_combination -s
      have cols i : Y i=y i/c := by
        apply (eq_div_iff nc).mpr; apply mul_left_cancel₀ (active i).1
        have t := e i; rw [rows] at t; linear_combination -t
      simp_rw [rows,cols] at balance; rw [←mul_sum,←sum_div] at balance
      have z : ((∑ i,x i)*(c-1))*(c+1)=0 := by
        field_simp [nc] at balance; linear_combination balance-bal
      refine ⟨c,nc,?_,fun i ↦ ⟨rows i,cols i⟩,?_⟩
      · rcases mul_eq_zero.mp z with h|h
        · rcases mul_eq_zero.mp h with h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl (sub_eq_zero.mp h))
        · exact Or.inr (Or.inr (by linarith only [h]))
      · intro i; have t := bounds i; rw [rows i,cols i,abs_mul,abs_div (y i) c] at t
        exact ⟨t.1,(div_le_iff₀ (abs_pos.mpr nc)).mp t.2⟩
    · rintro ⟨c,nc,sign,shape,bound⟩
      refine ⟨?_,?_,?_⟩
      · simp_rw [(fun i ↦ (shape i).1),(fun i ↦ (shape i).2)]
        rw [←mul_sum,←sum_div]; rcases sign with e|e|e
        · have z : (∑ i,y i)=0 := by linarith only [e,bal]
          simp [e,z]
        · simpa [e] using bal
        · rw [e]; linear_combination -bal
      · intro i; rw [(shape i).1,(shape i).2,abs_mul,abs_div]
        exact ⟨(bound i).1,(div_le_iff₀ (abs_pos.mpr nc)).mpr (bound i).2⟩
      · intro i; rw [(key ..),(key ..),(shape i).1,(shape i).2,(shape (f i)).1]
        constructor <;> field_simp
  · refine ⟨2,by norm_num,by norm_num,?_⟩; intro i; cases i <;> norm_num [pass]

end MathlibExt.Probability.NonreturnHubArrowFibers
