/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Median estimation with a report chosen before or after the honest pair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan amplifies estimation by repetitions and a median. The two error
intensities and the timing of a third report are imposed here.
-/

@[expose] public section
namespace MathlibExt.Probability.LookaheadMedianEffortSplit
open Finset Real

/-- **Median error probability under a rule for placing the third report at either extreme.**
Indices zero, one and two encode negative, accurate and positive honest
reports. Each nonzero sign has half of that source's error probability, and
the two sources are independent. A high third report takes the maximum of
the first two as median, a low report their minimum. Charge one for either
incorrect sign and zero for an accurate median.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan discusses median amplification. The asymmetric information here is
whether the third report knows the honest observed signs. -/
noncomputable def loss (p q : ℝ) (high : Fin 3 → Fin 3 → Bool) :=
  let w := fun (r : ℝ) (i : Fin 3) ↦ if i=1 then 1-r else r/2
  ∑ i : Fin 3,∑ j : Fin 3,w p i*w q j*(if (if high i j then max i j else min i j)=1 then 0 else 1)

private theorem split (a b x : ℝ) (pa : 0 < a) (pb : 0 < b) (px : 0 < x) (lx : x < 1) :
    (a+b)^2≤a^2/x+b^2/(1-x) ∧ ((a+b)^2=a^2/x+b^2/(1-x) ↔ x=a/(a+b)) := by
  have d := sub_pos.mpr lx; have c := add_pos pa pb
  have id : (a^2/x+b^2/(1-x)-(a+b)^2)*(x*(1-x))=(a-(a+b)*x)^2 := by field_simp [px.ne',d.ne']; ring
  have z := mul_pos px d; constructor
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (id ▸ sq_nonneg _) z)
  · constructor
    · intro h; rw [←h,sub_self,zero_mul] at id; apply (eq_div_iff c.ne').mpr; nlinarith only [id]
    · intro h
      have eq := (eq_div_iff c.ne').mp h
      rw [show a-(a+b)*x=0 by linarith only [eq],zero_pow (by decide)] at id
      exact (sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_right z.ne')).symm

/-- **Observing the two honest reports moves optimal effort toward the noisier stream.**
Split one unit of effort at $x$ strictly between zero and one. The honest
error rates are $a^2/x$ and $b^2/(1-x)$, each at most one. Assume $0<b<a$
and $a+b<1$. A third report committed to an extreme has the same risk at
either extreme; choosing the extreme after seeing both signs attains their
union error probability. The unique minimizing first shares are respectively
$a/(a+b)$ and $A/(A+B)$, where $A=a\sqrt{1-b^2}$ and $B=b\sqrt{1-a^2}$.
Both are feasible and the latter is strictly greater than the former.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan repeats estimators before taking a median. Information timing and
inverse-effort error rates are additional assumptions of this allocation problem. -/
theorem timing (a b : ℝ) (pb : 0 < b) (ab : b < a) (small : a + b < 1) :
    let A := a*sqrt (1-b^2); let B := b*sqrt (1-a^2)
    let x := a/(a+b); let y := A/(A+B)
    let ok := fun z : ℝ ↦ 0<z ∧ z<1 ∧ a^2≤z ∧ b^2≤1-z
    let spy := fun i j : Fin 3 ↦ decide (i=2 ∨ j=2)
    ok x ∧ ok y ∧ x<y ∧ ∀ z : ℝ,ok z → let p := a^2/z; let q := b^2/(1-z)
      (∀ c : Bool,loss p q (fun _ _ ↦ c)=(p+q)/2) ∧
      IsGreatest {v | ∃ s,loss p q s=v} (loss p q spy) ∧ loss p q spy=p+q-p*q ∧
      ((p+q≤(a+b)^2) ↔ z=x) ∧ ((loss p q spy≤(A+B)^2) ↔ z=y) := by
  intro A B x y ok spy; have pa := pb.trans ab; have a1 : a<1 := by linarith
  have b1 := ab.trans a1
  have aa : 0<1-a^2 := by
    nlinarith only [mul_pos (sub_pos.mpr a1) (by linarith : 0<1+a)]
  have bb : 0<1-b^2 := by nlinarith only [mul_pos (sub_pos.mpr b1) (by linarith : 0<1+b)]
  have pA := mul_pos pa (sqrt_pos_of_pos bb); have pB := mul_pos pb (sqrt_pos_of_pos aa)
  have sA : A^2=a^2*(1-b^2) := by dsimp [A]; rw [mul_pow,sq_sqrt bb.le]
  have sB : B^2=b^2*(1-a^2) := by dsimp [B]; rw [mul_pow,sq_sqrt aa.le]
  have both : a^2+b^2<1 := by
    nlinarith only [mul_pos pa (sub_pos.mpr a1),mul_pos pb (sub_pos.mpr b1),small]
  have feasible (u v : ℝ) (pu : 0<u) (pv : 0<v) (hu : u^2=a^2*(1-b^2)) (hv : v^2=b^2*(1-a^2)) :
      a^2*(u+v)≤u := by
    have h : (a^2*v)^2<((1-a^2)*u)^2 := by
      rw [mul_pow,mul_pow,hv,hu]
      nlinarith only [mul_pos (mul_pos (sq_pos_of_pos pa) aa) (sub_pos.mpr both)]
    nlinarith only [h,mul_pos (sq_pos_of_pos pa) pv,mul_pos aa pu]
  have fa := feasible A B pA pB sA sB
  have fb : b^2*(A+B)≤B := by
    have h : (b^2*A)^2<((1-b^2)*B)^2 := by
      rw [mul_pow (b^2),mul_pow (1-b^2),sA,sB]
      nlinarith only [mul_pos (mul_pos (sq_pos_of_pos pb) bb) (sub_pos.mpr both)]
    nlinarith only [h,mul_pos (sq_pos_of_pos pb) pA,mul_pos bb pB]
  have s := add_pos pa pb; have S := add_pos pA pB
  have bounds (u v : ℝ) (pu : 0<u) (pv : 0<v) (hu : a^2*(u+v)≤u) (hv : b^2*(u+v)≤v) : ok
      (u/(u+v)) := by
    have pos := add_pos pu pv
    refine ⟨div_pos pu pos,(div_lt_one pos).mpr (by linarith),(le_div_iff₀ pos).mpr hu,?_⟩
    rw [show 1-u/(u+v)=v/(u+v) by field_simp; ring]; exact (le_div_iff₀ pos).mpr hv
  have capA : a^2*(a+b)≤a := by
    nlinarith only [mul_lt_mul_of_pos_left small (sq_pos_of_pos pa),mul_pos pa (sub_pos.mpr a1)]
  have capB : b^2*(a+b)≤b := by
    nlinarith only [mul_lt_mul_of_pos_left small (sq_pos_of_pos pb),mul_pos pb (sub_pos.mpr b1)]
  have xa := bounds a b pa pb capA capB
  have xy : x<y := by
    apply (div_lt_div_iff₀ s S).mpr; dsimp only [A,B]
    have diff : 1-a^2<1-b^2 := by nlinarith only [mul_pos (sub_pos.mpr ab) (add_pos pa pb)]
    have h := Real.sqrt_lt_sqrt aa.le diff
    nlinarith only [mul_pos (mul_pos pa pb) (sub_pos.mpr h)]
  refine ⟨xa,bounds A B pA pB fa fb,xy,?_⟩; intro z h p q
  have zp := h.1; have dp := sub_pos.mpr h.2.1
  have pp : p∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sq_nonneg _) zp.le,(div_le_one zp).mpr h.2.2.1⟩
  have pq : q∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sq_nonneg _) dp.le,(div_le_one dp).mpr h.2.2.2⟩
  have calcSpy : loss p q spy=p+q-p*q := by norm_num [loss,spy,Fin.sum_univ_succ]; ring
  have optA := split a b z pa pb zp h.2.1; have optB := split A B z pA pB zp h.2.1
  have trans : loss p q spy=A^2/z+B^2/(1-z) := by
    rw [calcSpy,sA,sB]
    dsimp [p,q]
    field_simp [zp.ne',dp.ne']
    ring
  refine ⟨?_,⟨⟨spy,rfl⟩,?_⟩,calcSpy,?_,?_⟩
  · intro c; cases c <;> norm_num [loss,Fin.sum_univ_succ] <;> ring
  · rintro _ ⟨s,rfl⟩; apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
    have weight (w : ℝ) (pw : w∈Set.Icc (0:ℝ) 1) (k : Fin 3) :
        0≤(if k=1 then 1-w else w/2) := by split <;> linarith only [pw.1,pw.2]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (weight p pp i) (weight q pq j))
    fin_cases i <;> fin_cases j <;> cases h : s _ _ <;> norm_num [spy]
  · exact ⟨fun le ↦ optA.2.mp (le_antisymm optA.1 le), fun eq ↦ (optA.2.mpr eq).ge⟩
  · rw [trans]; exact ⟨fun le ↦ optB.2.mp (le_antisymm optB.1 le),fun eq ↦ (optB.2.mpr eq).ge⟩

end MathlibExt.Probability.LookaheadMedianEffortSplit
