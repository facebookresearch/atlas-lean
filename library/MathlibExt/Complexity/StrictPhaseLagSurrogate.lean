/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real

private noncomputable def skipMass (r a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,b)
  | k+1 => let z := skipMass r a b k
           (r*z.1+(1-r)*z.2,(1-r)*z.1+r*z.2)

private theorem skipForm (r a b : ℝ) (k : ℕ) :
    skipMass r a b k = ((a+b)/2+(2*r-1)^k*((a-b)/2),(a+b)/2-(2*r-1)^k*((a-b)/2)) := by
  induction k with
  | zero => simp only [skipMass,pow_zero,one_mul]; apply Prod.ext <;> dsimp <;> ring
  | succ n ih => rw [skipMass,ih,pow_succ]; apply Prod.ext <;> dsimp <;> ring

/-- **A strictly alternating surrogate has a sharp finite-lag error for a two-phase recorder.**
Starting in a fair phase, a recorder in phase one or two reports a symbol from the finite
laws $u$ or $v$. On symbol $i$, the joint mass for reporting it and staying in the same
phase is $d_i$ in either row, with $0\le d_i\le\min(u_i,v_i)$. All other mass switches
phase. A surrogate must alternate after every reading and preserve the one-symbol law,
but may choose both of its phase-specific output laws. Compare the joint readings at
lags one through $n+2$, using total variation on ordered pairs. Write $r=\sum_i d_i$,
$t=1-2r$, and $L=\min(t,t^{n+1})$. The least possible worst error is
$(1-L)\operatorname{TV}(u,v)^2/4$. Thus when the stay chance exceeds one half, the
first two lags already fix the entire approximation cost; below one half the farthest
lag and the adjacent readings are the restrictive ones. The index in the recursion
counts the skipped reports between the two measured symbols.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite choices for random
transitions. The lag-error bound and its attainable fit are proved here. -/
theorem strict_phase_lag_surrogate {I : Type*} [Fintype I] (n : ℕ) (u v d : I → ℝ)
    (unit : (∑ i, u i) = 1 ∧ (∑ i, v i) = 1) (valid : ∀ i, 0 ≤ d i ∧ d i ≤ u i ∧ d i ≤ v i) :
    let move := fun (r : ℝ) (a b : ℝ) (k : ℕ) => Nat.rec (motive := fun _ => ℝ × ℝ) (a,b)
      (fun _ z => (r*z.1+(1-r)*z.2,(1-r)*z.1+r*z.2)) k
    let pairs := fun (a b : I → ℝ) (r : ℝ) (k : ℕ) i j =>
      let z := move r (b i/2) (a i/2) k; z.1*a j+z.2*b j
    let r := ∑ i,d i; let t := 1-2*r; let L := min t (t^(n+1))
    let Z := (∑ i,|(u i-v i)/2|)^2
    let err := fun a b k => (∑ i,∑ j,|pairs u v r k i j-pairs a b 0 k i j|)/2
    IsLeast {e : ℝ | ∃ a b : I → ℝ,(∀ i,0≤a i ∧ 0≤b i ∧ a i+b i=u i+v i) ∧
      (∑ i,a i)=1 ∧ (∑ i,b i)=1 ∧ ∀ k≤n+1,err a b k≤e} ((1-L)*Z/4) := by
  classical
  intro move pairs r t L Z err
  have mr (R x y : ℝ) (k : ℕ) : move R x y k=skipMass R x y k := by
    induction k with
    | zero => rfl
    | succ k ih => change (_,_) = _; rw [skipMass,←ih]
  let m := fun i => (u i+v i)/2; let c := fun i => (u i-v i)/2
  have rr : 0≤r ∧ r≤1 := ⟨sum_nonneg (fun i _ => (valid i).1),
    unit.1 ▸ sum_le_sum (fun i _ => (valid i).2.1)⟩
  have bounds : -1≤t ∧ t≤1 := by dsimp only [t]; constructor <;> linarith only [rr.1,rr.2]
  have absT k : |t^k|≤1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr bounds)
  have lb : -1≤L := le_min bounds.1 (abs_le.mp (absT _)).1
  have upper : L≤1 := (min_le_left ..).trans bounds.2
  have inside k (hk : k≤n+1) : L≤t^k ∧ t^k≤1 := by
    refine ⟨?_,(abs_le.mp (absT k)).2⟩
    by_cases pos : 0≤t
    · obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le hk
      apply (min_le_right t (t^(n+1))).trans; rw [eq,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg pos _) (pow_le_one₀ pos bounds.2)
    · apply (min_le_left t _).trans; cases k with
      | zero => simpa only [pow_zero] using bounds.2
      | succ k =>
        rw [pow_succ]
        have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (abs_le.mp (absT k)).2)
          (le_of_not_ge pos)
        nlinarith only [h]
  obtain ⟨l,bl,el⟩ : ∃ l≤n+1,t^l=L := by
    by_cases h : t≤t^(n+1)
    · exact ⟨1,by omega,by simp [L,min_eq_left h]⟩
    · exact ⟨n+1,le_rfl,(min_eq_right (le_of_not_ge h)).symm⟩
  have read (a b : I → ℝ) (R : ℝ) k i j : pairs a b R k i j=
      ((a i+b i)/2)*((a j+b j)/2)-(2*R-1)^k*((a i-b i)/2)*((a j-b j)/2) := by
    dsimp only [pairs]; rw [mr,skipForm]; dsimp; ring
  have dist (a b : I → ℝ) (cal : ∀ i,a i+b i=u i+v i) (k : ℕ) :
      2*err a b k=∑ i,∑ j,|t^k*c i*c j-((a i-b i)/2)*((a j-b j)/2)| := by
    dsimp only [err]; rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [read,read,cal,cal]; have e : 2*r-1= -t := by dsimp only [t]; ring
    rw [e,neg_pow]; norm_num only [mul_zero,zero_mul,zero_sub]
    let A := ((a i-b i)/2)*((a j-b j)/2)
    have eq : ((u i+v i)/2*((u j+v j)/2)-(-1:ℝ)^k*t^k*c i*c j)-
        ((u i+v i)/2*((u j+v j)/2)-(-1:ℝ)^k*A)=
        -((-1:ℝ)^k)*(t^k*c i*c j-A) := by ring
    rw [mul_assoc ((-1:ℝ)^k) ((a i-b i)/2) ((a j-b j)/2)]
    change |((u i+v i)/2*((u j+v j)/2)-(-1:ℝ)^k*t^k*c i*c j)-
      ((u i+v i)/2*((u j+v j)/2)-(-1:ℝ)^k*A)|=_
    rw [eq,abs_mul,abs_neg,abs_pow]; norm_num [A]
  have product (x : ℝ) : (∑ i,∑ j,|x*c i*c j|)=|x| * Z := by
    simp_rw [abs_mul]; rw [show Z=(∑ i,|c i|)*(∑ i,|c i|) by dsimp [Z,c]; ring]
    simp_rw [←mul_sum]; rw [←sum_mul,←mul_sum]; ring
  constructor
  · let w := √((1+L)/2); have wp : 0≤w := sqrt_nonneg _
    have wu : w≤1 := sqrt_le_one.mpr (by linarith)
    have ws : w^2=(1+L)/2 := sq_sqrt (by linarith)
    let a := fun i => m i+w*c i; let b := fun i => m i-w*c i
    have cal i : a i+b i=u i+v i := by dsimp [a,b,m]; ring
    have pos i : 0≤a i ∧ 0≤b i := by
      have pu := (valid i).1.trans (valid i).2.1; have pv := (valid i).1.trans (valid i).2.2
      dsimp [a,b,c,m]; constructor
      · nlinarith only [mul_nonneg (by linarith : 0≤1+w) pu,mul_nonneg (sub_nonneg.mpr wu) pv]
      · nlinarith only [mul_nonneg (sub_nonneg.mpr wu) pu,mul_nonneg (by linarith : 0≤1+w) pv]
    have sm : (∑ i,m i)=1 := by
      dsimp only [m]; rw [←sum_div,sum_add_distrib,unit.1,unit.2]; norm_num
    have sc : (∑ i,c i)=0 := by dsimp only [c]; rw [←sum_div,sum_sub_distrib,unit.1,unit.2]; ring
    refine ⟨a,b,fun i => ⟨(pos i).1,(pos i).2,cal i⟩,?_,?_,?_⟩
    · dsimp only [a]; rw [sum_add_distrib,←mul_sum,sc,sm]; ring
    · dsimp only [b]; rw [sum_sub_distrib,←mul_sum,sc,sm]; ring
    · intro k hk; have e := dist a b cal k
      have part i : (a i-b i)/2=w*c i := by dsimp only [a,b]; ring
      have fac i j : t^k*c i*c j-w*c i*(w*c j)=(t^k-w^2)*c i*c j := by ring
      simp_rw [part,fac] at e; rw [product] at e
      have bound : |t^k-w^2|≤(1-L)/2 := abs_le.mpr ⟨by linarith only [ws,(inside k hk).1],
        by linarith only [ws,(inside k hk).2]⟩
      nlinarith only [e,mul_le_mul_of_nonneg_right bound (sq_nonneg (∑ i,|c i|))]
  · rintro e ⟨a,b,cal,_,_,bound⟩
    let f := fun i j => ((a i-b i)/2)*((a j-b j)/2)
    have hi := dist a b (fun i => (cal i).2.2) 0
    have lo := dist a b (fun i => (cal i).2.2) l
    simp only [pow_zero,one_mul] at hi; rw [el] at lo
    have diff i j : |(1-L)*c i*c j| ≤ |c i*c j-f i j| + |L*c i*c j-f i j| := by
      rw [show (1-L)*c i*c j=(c i*c j-f i j)-(L*c i*c j-f i j) by ring]
      exact abs_sub _ _
    have all := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => diff i j))
    simp_rw [sum_add_distrib] at all; rw [product,abs_of_nonneg (sub_nonneg.mpr upper)] at all
    dsimp only [f] at all; linarith only [all,hi,lo,bound 0 (by omega),bound l bl]

end MathlibExt.Probability
