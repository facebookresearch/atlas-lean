/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Minimum welfare cost of recovering overhead from separate services -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ServiceMarkupFrontier
open Finset

/-- **Contribution and surplus loss from affine service demands.** At marginal cost,
service $i$ sells $a_i>0$ units. Raising its unit price by $x_i$ cuts demand by $b_ix_i$
with $b_i>0$. Restrict the markup to $[0,a_i/b_i]$. The receipts available for fixed costs
are the markup times the remaining sales. The deadweight loss is the triangular surplus
on units no longer bought, not the receipts collected on units still sold.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates joint
surplus. The service markup accounts with overhead recovery are defined here. -/
def accounts {I : Type*} [Fintype I] (a b x : I → ℝ) : ℝ × ℝ :=
  (∑ i, x i * (a i - b i * x i),∑ i, b i * (x i) ^ 2 / 2)

/-- **Least-distorting markups at a prescribed nonnegative revenue target.** In a finite
nonempty service pool let $S=\sum_i a_i^2/b_i$. Recovering at least $R$ is feasible
exactly up to $R=S/4$. Throughout this range the unique welfare-loss-minimizing markups are
$x_i=\lambda a_i/b_i$ with $\lambda=(1-\sqrt{1-4R/S})/2$. Each service therefore loses
the same fraction of its marginal-cost demand. The optimum recovers exactly $R$ and
loses $S\lambda^2/2$ of surplus. The full bound includes both zero overhead and the
revenue maximum where the two revenue roots coincide.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The constrained markup frontier and all equality cases are proved here. -/
theorem frontier {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) (pa : ∀ i, 0 < a i)
    (pb : ∀ i, 0 < b i) (R : ℝ) (nr : 0 ≤ R) :
    let S := ∑ i, (a i) ^ 2 / b i; let scale := fun t i => t * (a i / b i)
    let l := (1 - Real.sqrt (1 - 4 * R / S)) / 2; let X := scale l
    let ok := fun x : I → ℝ => (∀ i, x i ∈ Set.Icc 0 (a i / b i)) ∧ R ≤ (accounts a b x).1
    ((∃ x, ok x) ↔ R ≤ S / 4) ∧ (R ≤ S / 4 → ok X ∧ (accounts a b X)=(R, S * l ^ 2 / 2) ∧
      ∀ x, ok x → (accounts a b X).2 ≤ (accounts a b x).2 ∧
        ((accounts a b X).2=(accounts a b x).2 ↔ X=x)) := by
  classical
  intro S scale l X ok
  have sp : 0 < S := sum_pos (fun i _ => div_pos (sq_pos_of_pos (pa i)) (pb i)) univ_nonempty
  have slope t i : scale t i * b i=t * a i := by dsimp [scale]; field_simp [(pb i).ne']
  have acct t : accounts a b (scale t)=(t * (1 - t) * S, t ^ 2 / 2 * S) := by
    apply Prod.ext <;> dsimp [accounts, S, scale] <;> rw [mul_sum] <;>
      apply sum_congr rfl <;> intro i _ <;> field_simp [(pb i).ne']
  let Q := fun x : I → ℝ => ∑ i, b i * (x i - X i) ^ 2
  have qn x : 0 ≤ Q x := sum_nonneg (fun i _ => mul_nonneg (pb i).le (sq_nonneg _))
  have vanish x (h : Q x=0) : X=x := by
    funext i; have z := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) =>
      mul_nonneg (pb j).le (sq_nonneg (x j - X j)))).1 h i (mem_univ i)
    by_contra ne; exact (mul_pos (pb i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))).ne' z
  have upper x : (accounts a b x).1 ≤ S / 4 := by
    dsimp [accounts, S]; rw [sum_div]; apply sum_le_sum; intro i _
    apply (mul_le_mul_iff_left₀ (pb i)).1; rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (pb i).ne'];
      nlinarith only [sq_nonneg (2 * b i * x i - a i)]
  have cost x : (1 - 2 * l) * ((accounts a b x).2 - (accounts a b X).2)=
      l * ((accounts a b x).1 - (accounts a b X).1) + Q x / 2 := by
    dsimp [accounts, Q]
    rw [← sum_sub_distrib,← sum_sub_distrib, mul_sum, mul_sum, sum_div,← sum_add_distrib]
    apply sum_congr rfl; intro i _; change _=l * (_ - X i * _) + _ ; have h := slope l i
    change X i * b i=l * a i at h; linear_combination (x i - X i) * h
  have attain (h : R ≤ S / 4) : ok X ∧ accounts a b X=(R, S * l ^ 2 / 2) := by
    have z : 0 ≤ 1 - 4 * R / S := by rw [sub_nonneg, div_le_one sp]; linarith
    have ez := Real.sq_sqrt z; have nn := Real.sqrt_nonneg (1 - 4 * R / S)
    have cancel := div_mul_cancel₀ (4 * R) sp.ne'; have small : Real.sqrt (1 - 4 * R / S) ≤ 1 := by
      nlinarith only [ez, div_nonneg (show 0 ≤ 4 * R by linarith) sp.le]
    have e : l * (1 - l) * S=R := by dsimp [l]; linear_combination -S / 4 * ez + 1 / 4 * cancel
    have fixed : accounts a b X=(R, S * l ^ 2 / 2) := by
      rw [show X=scale l from rfl, acct, e]; congr 1; ring
    refine ⟨⟨?_, by rw [fixed]⟩, fixed⟩; intro i
    have ll : 0 ≤ l ∧ l ≤ 1 := by dsimp [l]; constructor <;> linarith
    exact ⟨mul_nonneg ll.1 (div_pos (pa i) (pb i)).le,
      (mul_le_mul_of_nonneg_right ll.2 (div_pos (pa i) (pb i)).le).trans_eq (one_mul _)⟩
  refine ⟨⟨fun ⟨x, h⟩ => h.2.trans (upper x), fun h => ⟨X, (attain h).1⟩⟩, ?_⟩; intro h
  obtain ⟨feas, eq⟩ := attain h; refine ⟨feas, eq, ?_⟩; intro x valid
  have residual := cost x; have earn := valid.2
  have rev : (accounts a b X).1=R := congrArg Prod.fst eq
  rw [← rev] at earn; have ll : 0 ≤ l := by
    let i : I := Classical.choice inferInstance
    exact nonneg_of_mul_nonneg_left (feas.1 i).1 (div_pos (pa i) (pb i))
  have gap : 0 ≤ 1 - 2 * l := by dsimp [l]; linarith [Real.sqrt_nonneg (1 - 4 * R / S)]
  by_cases same : X=x
  · subst x; simp
  · have strict : 0 < Q x := lt_of_le_of_ne (qn x) (Ne.symm (fun e => same (vanish x e)))
    have inc := mul_nonneg ll (sub_nonneg.mpr earn)
    have gt : (accounts a b X).2 < (accounts a b x).2 := by
      by_contra! no
      linarith only [residual, strict, inc, mul_nonpos_of_nonneg_of_nonpos gap (sub_nonpos.mpr no)]
    exact ⟨gt.le, by grind⟩

end MathlibExt.GameTheory.ServiceMarkupFrontier
