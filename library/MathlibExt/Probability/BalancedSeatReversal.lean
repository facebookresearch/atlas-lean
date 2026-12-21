/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic

/-!
# Maximize the chance of reversing every seat pair in an independent second assignment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169.
-/

@[expose] public section

namespace MathlibExt.Probability.BalancedSeatReversal
open Finset Real

/-- **Relative weight of a complete assignment to paired seats.**
A finite roster has two named seats per index. A draw assigns its labels bijectively to
all seats. Each label has a real field: putting it in the true seat contributes that
field, putting it in the false seat contributes its negative. The weight of the draw
is the exponential of the total contribution; divide by the sum over permutations for
its probability. Seat order matters even between seats on the same side.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares finite output laws through events. This balanced
assignment law is defined here. -/
noncomputable def weight {J : Type*} [Fintype J] (a : J × Bool → ℝ)
    (σ : Equiv.Perm (J × Bool)) : ℝ :=
  exp (∑ j, (a (σ (j,true)) - a (σ (j,false))))

/-- **Exchange the two seats at each selected index.**
The assignment uses two seats at every index. This permutation fixes both seats when
its flag is false and interchanges them when true; applying it twice restores the seats.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Local definition for sampling paired assignments, inspired by
Vadhan's finite event tests. -/
def switches {J : Type*} (q : J → Bool) : Equiv.Perm (J × Bool) where
  toFun x := (x.1, if q x.1 then !x.2 else x.2)
  invFun x := (x.1, if q x.1 then !x.2 else x.2)
  left_inv := by rintro ⟨i,b⟩; cases h : q i <;> simp [h]
  right_inv := by rintro ⟨i,b⟩; cases h : q i <;> simp [h]

private noncomputable def kernel (x y : ℝ) := exp (x-y)+exp (y-x)

private theorem symmetrize {J : Type*} [Fintype J] [DecidableEq J] (a : J × Bool → ℝ) :
    (Fintype.card (J → Bool) : ℝ)*(∑ σ, weight a σ) =
      ∑ σ : Equiv.Perm (J × Bool), ∏ j, kernel (a (σ (j,true))) (a (σ (j,false))) := by
  classical
  let C := fun (σ : Equiv.Perm (J × Bool)) j (b : Bool) ↦
    if b then exp (a (σ (j,false))-a (σ (j,true))) else exp (a (σ (j,true))-a (σ (j,false)))
  have one (σ : Equiv.Perm (J × Bool)) (q : J → Bool) :
      weight a (σ*switches q) = ∏ j, C σ j (q j) := by
    rw [weight,exp_sum]; apply prod_congr rfl; intro j _
    cases h : q j <;> simp [switches,Equiv.Perm.mul_apply,C,h]
  have row (σ : Equiv.Perm (J × Bool)) : (∑ q : J → Bool,weight a (σ*switches q)) =
      ∏ j,kernel (a (σ (j,true))) (a (σ (j,false))) := by
    simp_rw [one]; rw [← Fintype.prod_sum]; simp [C,kernel,add_comm]
  have col (q : J → Bool) : (∑ σ, weight a (σ*switches q))=∑ σ,weight a σ :=
    Equiv.sum_comp (Equiv.mulRight (switches q)) (weight a)
  simp_rw [←row]; rw [sum_comm]; simp [col]

private theorem place {S : Type*} (u v i j : S) (uv : u ≠ v) (ij : i ≠ j) :
    ∃ σ : Equiv.Perm S, σ u=i ∧ σ v=j := by
  classical
  let τ := Equiv.swap u i
  have eq : τ u=i := Equiv.swap_apply_left ..
  have vi : τ v≠i := fun h ↦ uv ((τ.injective (eq.trans h.symm)))
  refine ⟨Equiv.swap (τ v) j * τ,?_,?_⟩
  · rw [Equiv.Perm.mul_apply,eq,Equiv.swap_apply_of_ne_of_ne vi.symm ij]
  · exact Equiv.swap_apply_left ..

/-- **Making all fields have one sign maximizes the chance of a complete seat reversal.**
Draw two independent complete assignments to a nonempty finite set of seat pairs under
the balanced assignment law. A reversal means the second draw interchanges the two
occupants of every pair in the first draw, with no relabelling or movement between pairs.
For any real fields, keep all their absolute magnitudes but make them all nonnegative.
This can only increase the reversal probability. It leaves that probability unchanged
exactly when the original fields were already all nonnegative or all nonpositive. Zero
fields are allowed, and no distinctness of magnitudes is required. The absolute reversal
event is measured, not odds conditional on which pair of labels changed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan compares random outcomes by events on a finite space. The
extremum and its equality cases for complete reversals in balanced assignments are proved here.
-/
theorem extremum {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J] (a : J × Bool → ℝ) :
    let rev := fun f : J × Bool → ℝ ↦
      (∑ σ : Equiv.Perm (J × Bool), weight f σ * weight f (σ*switches (fun _ ↦ true))) /
        (∑ σ : Equiv.Perm (J × Bool), weight f σ)^2
    rev a ≤ rev (fun i ↦ |a i|) ∧ (rev a = rev (fun i ↦ |a i|) ↔
      (∀ i, 0 ≤ a i) ∨ ∀ i, a i ≤ 0) := by
  classical
  intro rev
  let absA := fun i ↦ |a i|
  let Z := fun f : J × Bool → ℝ ↦ ∑ σ, weight f σ
  let P := fun (f : J × Bool → ℝ) (σ : Equiv.Perm (J × Bool)) ↦
    ∏ j,kernel (f (σ (j,true))) (f (σ (j,false)))
  have zpos (f) : 0 < Z f := sum_pos (fun σ _ ↦ exp_pos _) univ_nonempty
  have closed (f) : rev f=(Fintype.card (Equiv.Perm (J × Bool)) : ℝ)/(Z f)^2 := by
    have pair (σ : Equiv.Perm (J × Bool)) : weight f σ*weight f (σ*switches (fun _ ↦ true))=1 := by
      simp only [weight,←exp_add,Equiv.Perm.mul_apply]; dsimp [switches]
      rw [←sum_add_distrib]; convert exp_zero using 1; congr 1; apply sum_eq_zero; intro j _; simp
    dsimp only [rev]; simp only [pair,sum_const,nsmul_eq_mul,card_univ,mul_one]; rfl
  have cos (x y) : kernel x y=2*cosh (x-y) := by rw [kernel,cosh_eq,neg_sub]; ring
  have order (i j) : kernel (absA i) (absA j)≤kernel (a i) (a j) := by
    rw [cos,cos]
    exact mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr (abs_abs_sub_abs_le_abs_sub ..))
      (by norm_num)
  have pos (f : J × Bool → ℝ) (i j) : 0<kernel (f i) (f j) := add_pos (exp_pos _) (exp_pos _)
  have logP (f σ) : log (P f σ) = ∑ j,log (kernel (f (σ (j,true))) (f (σ (j,false)))) :=
    log_prod (fun _ _ ↦ (pos f _ _).ne')
  have Ppos (f σ) : 0 < P f σ := prod_pos (fun _ _ ↦ pos f _ _)
  have logle (i j) := (log_le_log_iff (pos absA i j) (pos a i j)).mpr (order i j)
  have weak (σ) : P absA σ≤P a σ := by
    apply (log_le_log_iff (Ppos _ _) (Ppos _ _)).mp
    rw [logP,logP]; exact sum_le_sum (fun _ _ ↦ logle ..)
  have cp : (0:ℝ)<Fintype.card (J → Bool) := by positivity
  have zp : Z absA≤Z a := by
    apply (mul_le_mul_iff_right₀ cp).mp
    rw [show (Fintype.card (J → Bool):ℝ)*Z absA = _ from symmetrize absA,
      show (Fintype.card (J → Bool):ℝ)*Z a = _ from symmetrize a]
    exact sum_le_sum (fun σ _ ↦ weak σ)
  have count : (0:ℝ)<Fintype.card (Equiv.Perm (J × Bool)) := by positivity
  rw [closed,closed]; constructor
  · apply div_le_div_of_nonneg_left count.le (sq_pos_of_pos (zpos _))
    nlinarith only [zp,zpos a,zpos absA]
  · constructor
    · intro eq; by_contra! notOne
      obtain ⟨⟨i,neg⟩,j,positive⟩ := notOne
      have ij : i≠j := fun h ↦ (not_lt_of_ge positive.le) (h ▸ neg)
      obtain ⟨z⟩ := ‹Nonempty J›
      obtain ⟨σ,si,sj⟩ := place (z,true) (z,false) i j (by simp) ij
      have strict : kernel (absA i) (absA j)<kernel (a i) (a j) := by
        rw [cos,cos]; apply mul_lt_mul_of_pos_left _ (by norm_num); apply cosh_lt_cosh.mpr
        dsimp only [absA]
        rw [abs_of_neg neg,abs_of_pos positive,abs_of_neg (sub_neg.mpr (neg.trans positive))]
        exact abs_lt.mpr ⟨by linarith,by linarith⟩
      have product : P absA σ < P a σ := by
        apply (log_lt_log_iff (Ppos _ _) (Ppos _ _)).mp
        rw [logP,logP]; apply sum_lt_sum (fun _ _ ↦ logle ..)
        refine ⟨z,mem_univ _,?_⟩; rw [si,sj]
        exact (log_lt_log_iff (pos absA _ _) (pos a _ _)).mpr strict
      have diff := sum_lt_sum (s := univ) (fun θ _ ↦ weak θ) ⟨σ,mem_univ _,product⟩
      change (∑ σ,P absA σ)<∑ σ,P a σ at diff
      have s₁ := symmetrize a; have s₂ := symmetrize absA
      change (Fintype.card (J → Bool):ℝ)*Z a=∑ σ,P a σ at s₁
      change (Fintype.card (J → Bool):ℝ)*Z absA=∑ σ,P absA σ at s₂
      rw [←s₁,←s₂] at diff; have zd := (mul_lt_mul_iff_right₀ cp).mp diff
      exact (ne_of_gt (div_lt_div_of_pos_left count (sq_pos_of_pos (zpos _))
        (by nlinarith only [zd,zpos a,zpos absA] : (Z absA)^2<(Z a)^2))) eq.symm
    · rintro (h|h)
      · have same : absA=a := funext (fun i ↦ abs_of_nonneg (h i))
        change _ = _ / (Z absA)^2; rw [same]
      · have same (σ) : P absA σ=P a σ := by
          dsimp only [P]; apply prod_congr rfl; intro j _
          dsimp only [absA]; rw [abs_of_nonpos (h _),abs_of_nonpos (h _),cos,cos]
          rw [show -a _ - -a _ = -(a (σ (j,true))-a (σ (j,false))) by ring,cosh_neg]
        have e := sum_congr (s₁ := univ) rfl (fun σ _ ↦ same σ)
        change (∑ σ,P absA σ)=∑ σ,P a σ at e
        apply congrArg (fun z : ℝ ↦ (Fintype.card (Equiv.Perm (J × Bool)):ℝ)/z^2)
        apply (mul_right_inj' cp.ne').mp
        exact (symmetrize a).trans (e.symm.trans (symmetrize absA).symm)

end MathlibExt.Probability.BalancedSeatReversal
