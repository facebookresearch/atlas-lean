/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Inversion of the adjacent-repeat terminal label law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated randomized trials, pp. 19–23; §4.1.1, collision probability, p. 85. Vadhan
discusses repeated trials and pair collisions. The categorical adjacent-repeat clock and inverse
based only on its terminal labels are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentRepeatWinnerCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Adjacent-repeat winning weight.** For iid categorical labels, divide the squared mass of a
label by one plus that mass. The weights must be normalized across labels to obtain the terminal
law. Conditioning a fixed pair on equality instead gives normalized masses proportional to
$p_i^2$, generally different unless the label law is uniform on its support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated randomized trials, pp. 19–23; §4.1.1, collision probability, p. 85. Vadhan
discusses pair collisions and repeated trials. These weights arise when an iid stream is stopped
at its first adjacent agreement. -/
noncomputable def weight (p : ℝ) := p^2/(1+p)

/-- **Bellman solutions and inversion for adjacent-repeat winners.** With iid
categorical draws, stop at the first pair of consecutive equal labels. From a known last
label, the next draw either wins immediately or changes the last label. The resulting
first-step equations uniquely prescribe the fresh-start mean total read count and every
fresh-start winner mass, including labels of mass zero. The normalized winner law alone
identifies the original categorical law; the read count is not an input to that inverse.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, repeated randomized trials, pp. 19–23; §4.1.1, collision probability, p. 85. Vadhan
uses independent repeated draws and the pair collision statistic. The categorical stopping
equations and uniqueness from terminal labels are proved here. -/
theorem clock (p : I → ℝ) (np : ∀ i, 0 ≤ p i) (unit : (∑ i, p i) = 1) :
    let W := ∑ i,weight (p i); let win := fun i ↦ weight (p i)/W
    let E := fun f : I → ℝ ↦ ∑ i,p i*f i
    (0<W ∧ (∑ i,win i)=1) ∧
      (∀ h : I → ℝ,(∀ i,h i=1+∑ j,if j=i then 0 else p j*h j) ↔
        ∀ i,h i=1/(W*(1+p i))) ∧
      (∀ H : I → I → ℝ,(∀ i a,H i a=(if i=a then p i else 0)+
        ∑ j,if j=i then 0 else p j*H j a) ↔
        ∀ i a,H i a=((if i=a then p i else 0)+win a)/(1+p i)) ∧
      (∀ q : I → ℝ,(∀ i,0≤q i) → (∑ i,q i)=1 →
        ((∀ i,weight (q i)/(∑ j,weight (q j))=win i) ↔ q=p)) ∧
      (1+E (fun i ↦ 1/(W*(1+p i)))=1/W ∧
        ∀ a,E (fun i ↦ ((if i=a then p i else 0)+win a)/(1+p i))=win a) := by
  classical
  intro W win E
  have posSum (v : I → ℝ) (nn : ∀ i,0≤v i) (tot : (∑ i,v i)=1) : 0<∑ i,weight (v i) := by
    have ex : ∃ i,0<v i := by
      by_contra! no; have van i := le_antisymm (no i) (nn i); simp [van] at tot
    obtain ⟨i,pi⟩ := ex
    apply sum_pos' (fun j _ ↦ div_nonneg (sq_nonneg _) (by linarith [nn j])) ⟨i,mem_univ _,?_⟩
    exact div_pos (sq_pos_of_pos pi) (by linarith)
  have pw : 0<W := posSum p np unit
  have den i : 0<1+p i := by linarith [np i]
  have split i : p i/(1+p i)=p i-weight (p i) := by dsimp [weight]; field_simp [(den i).ne']; ring
  have total : (∑ i,p i/(1+p i))=1-W := by simp_rw [split,sum_sub_distrib,unit]; rfl
  have missing (f : I → ℝ) i : (∑ j,if j=i then 0 else p j*f j)=E f-p i*f i := by
    have cell j : (if j=i then 0 else p j*f j)=p j*f j-(if j=i then p j*f j else 0) := by
      split_ifs <;> ring
    simp_rw [cell,sum_sub_distrib]; simp [E]
  have integrate (c : ℝ) (a : I → ℝ) : E (fun i ↦ (a i+c)/(1+p i))=
      (∑ i,p i*a i/(1+p i))+c*(1-W) := by
    have cell i : p i*((a i+c)/(1+p i))=p i*a i/(1+p i)+c*(p i/(1+p i)) := by ring
    dsimp only [E]; simp_rw [cell,sum_add_distrib,← mul_sum,total]
  have solve (a f : I → ℝ) : (∀ i,f i=a i+(∑ j,if j=i then 0 else p j*f j)) ↔
      ∀ i,f i=(a i+((∑ j,p j*a j/(1+p j))/W))/(1+p i) := by
    simp_rw [missing]; let A := ∑ i,p i*a i/(1+p i)
    have point : (∀ i,f i=a i+(E f-p i*f i)) ↔ ∀ i,f i=(a i+E f)/(1+p i) := by
      constructor <;> intro all i <;> have z := all i
      · apply (eq_div_iff (den i).ne').mpr; linarith only [z]
      · have m := (eq_div_iff (den i).ne').mp z; linarith only [m]
    rw [point]; constructor
    · intro h; have m := integrate (E f) a; rw [← funext h] at m
      have ev : E f=A/W := (eq_div_iff pw.ne').mpr (by dsimp [A]; linarith only [m])
      intro i; rw [← ev,h i]
    · intro h; have m := integrate (A/W) a; rw [← funext h] at m
      have ev : E f=A/W := by rw [m]; change A+A/W*(1-W)=A/W; field_simp [pw.ne']; ring
      intro i; rw [ev,h i]
  have waitCost : ∀ h : I → ℝ,(∀ i,h i=1+∑ j,if j=i then 0 else p j*h j) ↔
      ∀ i,h i=1/(W*(1+p i)) := by
    intro h; rw [solve (fun _ ↦ 1)]; simp_rw [mul_one,total]
    have eq i : (1+(1-W)/W)/(1+p i)=1/(W*(1+p i)) := by field_simp [pw.ne',(den i).ne']; ring
    simp_rw [eq]
  let flag := fun a i ↦ if i=a then p i else 0
  have sumFlag a : (∑ j,p j*flag a j/(1+p j))=weight (p a) := by
    simp [flag,mul_ite,ite_div,weight,sq]
  have winRule (H : I → I → ℝ) : (∀ i a,H i a=flag a i+∑ j,if j=i then 0 else p j*H j a) ↔
      ∀ i a,H i a=(flag a i+win a)/(1+p i) := by
    constructor <;> intro h i a
    · simpa only [sumFlag] using (solve (flag a) (fun j ↦ H j a)).mp (fun j ↦ h j a) i
    · apply (solve (flag a) (fun j ↦ H j a)).mpr _ i; simpa only [sumFlag] using (fun k ↦ h k a)
  have strict : StrictMonoOn weight (Set.Ici (0:ℝ)) := by
    intro x hx y hy h; change 0≤x at hx; change 0≤y at hy
    dsimp [weight]; apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    have fac : y^2*(1+x)-x^2*(1+y)=(y-x)*(x+y+x*y) := by ring
    apply sub_pos.mp; rw [fac]; exact mul_pos (sub_pos.mpr h)
      (add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg hx hy))
  refine ⟨⟨pw,by dsimp only [win]; rw [← sum_div]; exact div_self pw.ne'⟩,waitCost,winRule,?_,?_⟩
  · intro q nq sq; constructor
    · intro same; let V := ∑ i,weight (q i); have vp : 0<V := posSum q nq sq
      have cross i : weight (q i)*W=weight (p i)*V := (div_eq_div_iff vp.ne' pw.ne').mp (same i)
      by_contra ne
      have larger (u v : I → ℝ) (a : (∑ i,u i)=1) (b : (∑ i,v i)=1) (diff : u≠v) :
          ∃ i,v i<u i := by
        by_contra! le; apply diff; funext i; apply (le i).eq_of_not_lt; intro h
        exact (sum_lt_sum (fun j _ ↦ le j) ⟨i,mem_univ _,h⟩).ne (a.trans b.symm)
      obtain ⟨i,qi⟩ := larger q p sq unit ne; obtain ⟨j,pj⟩ := larger p q unit sq (Ne.symm ne)
      have get (a b A B : ℝ) (ap : 0<A) (le : 0≤a) (lt : a<b) (eq : b*A=a*B) : A<B := by
        by_contra! h; nlinarith [mul_nonneg le (sub_nonneg.mpr h),mul_pos (sub_pos.mpr lt) ap]
      have nn v (h : 0≤v) : 0≤weight v := div_nonneg (sq_nonneg _) (by linarith)
      have p1 := get _ _ _ _ pw (nn _ (np i)) (strict (np i) (nq i) qi) (cross i)
      have p2 := get _ _ _ _ vp (nn _ (nq j)) (strict (nq j) (np j) pj) (cross j).symm
      linarith
    · rintro rfl i; rfl
  · constructor
    · have eq := integrate ((1-W)/W) (fun _ ↦ 1); simp_rw [mul_one,total] at eq
      have cell i : 1/(W*(1+p i))=(1+(1-W)/W)/(1+p i) := by field_simp [pw.ne',(den i).ne']; ring
      simp_rw [cell,eq]; field_simp [pw.ne']; ring
    · intro a; rw [integrate,sumFlag]; dsimp [win]; field_simp [pw.ne']; ring

end MathlibExt.Probability.AdjacentRepeatWinnerCalibration
