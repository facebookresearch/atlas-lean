/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Relocating two exceptional ticks under a one-tick cooldown

Interpretation (not stated by the declaration below). A detector skips exactly the tick after
each report. Independent attempts repeat an odd period: the input $u$, then $2i$ ordinary
ticks of probability $q$, then the input $v$, then $2(m-i)+1$ ordinary ticks. In periodic
operation the report probability at a tick of input $p$ is $p(1-r)$ if the preceding report
probability is $r$. Then $x_i,y_i$ below are the deviations of the report probabilities at the
two exceptional ticks from the ordinary equilibrium $q/(1+q)$, and the expected period total is
$(2m+3)q/(1+q)+W_i$. Moving two ordinary ticks from the odd arc to the even arc changes the
total by $\mathrm{step}_i$. The test file checks this reading on one instance.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, opening paragraph of Chapter 8, p. 207, for product distributions
$\pi_1\otimes\cdots\otimes\pi_n$. The model and its periodic response are set up here.
-/

@[expose] public section
namespace MathlibExt.Probability

/-- **Signs and least magnitude of the steps of a closed form in two exceptional inputs.**
Let $m\ge2$ be a natural number and $q,u,v$ reals with $0<q<1$, $u>0$, $v>0$. For natural
$i$ put $A_i=q^{2i}$, $B_i=q^{2(m-i)+1}$ (truncated subtraction), $K=(1+q)(1+uvq^{2m+1})$,
$d=(u-q)(v-q)$,
$$x_i=\frac{u-q+uB_i(v-q)}{K},\quad y_i=\frac{v-q-vA_i(u-q)}{K},\quad
W_i=\frac{x_i(1+qA_i)+y_i(1-qB_i)}{1+q},$$
and $\mathrm{step}_i=W_{i+1}-W_i$. Write $h=\lfloor m/2\rfloor$. Then:
1. for every $i\le m$ and all reals $a,b$, the equations $a=(u-q)/(1+q)+uB_ib$ and
   $b=(v-q)/(1+q)-vA_ia$ hold if and only if $a=x_i$ and $b=y_i$;
2. for every $i<m$, $\mathrm{step}_i$ is positive, zero or negative exactly when $d$ is;
3. if $d\ne0$, then for every $i<m-1$, $|\mathrm{step}_{i+1}|<|\mathrm{step}_i|$ if and only
   if $i<h$, and $|\mathrm{step}_i|<|\mathrm{step}_{i+1}|$ if and only if $h\le i$;
4. if $d\ne0$, then $0<h<m$ and $|\mathrm{step}_h|<|\mathrm{step}_i|$ for every $i<m$ with
   $i\ne h$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, opening paragraph of Chapter 8, p. 207, for product distributions
$\pi_1\otimes\cdots\otimes\pi_n$. The theorem is proved here. -/
theorem cooldown_arc_relocation (m : ℕ) (hm : 2 ≤ m) (q u v : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (pu : 0 < u) (pv : 0 < v) :
    let A := fun i : ℕ => q^(2*i); let B := fun i : ℕ => q^(2*(m-i)+1)
    let K := (1+q)*(1+u*v*q^(2*m+1)); let d := (u-q)*(v-q)
    let x := fun i => (u-q+u*B i*(v-q))/K; let y := fun i => (v-q-v*A i*(u-q))/K
    let W := fun i => (x i*(1+q*A i)+y i*(1-q*B i))/(1+q)
    let step := fun i => W (i+1)-W i
    (∀ i≤m,∀ a b : ℝ,(a=(u-q)/(1+q)+u*B i*b ∧ b=(v-q)/(1+q)-v*A i*a) ↔ a=x i ∧ b=y i) ∧
      (∀ i<m,(0<step i ↔ 0<d) ∧ (step i=0 ↔ d=0) ∧ (step i<0 ↔ d<0)) ∧
      (d≠0 → ∀ i<m-1,(|step (i+1)| < |step i| ↔ i < m/2) ∧
        (|step i| < |step (i+1)| ↔ m/2 ≤ i)) ∧
      (d≠0 → m/2 ∈ Set.Ioo 0 m ∧ ∀ i<m,i≠m/2 → |step (m/2)| < |step i|) := by
  intro A B K d x y W step
  have pq := hq.1; have uq := hq.2; have h1 : 0<1+q := by linarith
  let P := q^(2*m+1); have pp : 0<P := pow_pos pq _
  have dk : 0<1+u*v*P := by positivity
  have pk : 0<K := mul_pos h1 dk
  have prod i (hi : i≤m) : A i*B i=P := by
    dsimp only [A,B,P]; rw [←pow_add]; congr 1; omega
  have xy i (hi : i≤m) : x i=(u-q)/(1+q)+u*B i*y i ∧ y i=(v-q)/(1+q)-v*A i*x i := by
    have c : K=(1+q)*(1+u*v*P) := rfl
    dsimp only [x,y]; constructor <;> field_simp [pk.ne',h1.ne'] <;> rw [c]
    · linear_combination (1+q)*u*v*(u-q)*(prod i hi)
    · linear_combination (1+q)*u*v*(v-q)*(prod i hi)
  let C := u+v-2*q+q*(u*(v-q)+v*(u-q))*P
  have form i (hi : i≤m) : W i*(K*(1+q))=C-d*(A i-B i) := by
    dsimp only [W,x,y,C,d]; field_simp [pk.ne',h1.ne']
    linear_combination q*(u*(v-q)+v*(u-q))*(prod i hi)
  let rad := fun i => q^(2*i)+q^(2*(m-1-i)+1)
  let k := (1-q^2)/(K*(1+q))
  have pk2 : 0<k := div_pos (by nlinarith only [mul_pos (sub_pos.mpr uq) h1]) (mul_pos pk h1)
  have increase i (hi : i<m) : step i=k*d*rad i := by
    have h := form i hi.le; have g := form (i+1) (by omega)
    let b := q^(2*(m-1-i)+1)
    have t : B (i+1)=b := by dsimp only [B,b]; congr 1; omega
    have a : B i=b*q^2 := by dsimp only [B,b]; rw [←pow_add]; congr 1; omega
    have f : A (i+1)=A i*q^2 := by dsimp only [A]; rw [←pow_add]; ring_nf
    rw [a] at h; rw [t,f] at g
    change W (i+1)-W i=(1-q^2)/(K*(1+q))*d*(A i+b)
    field_simp [pk.ne',h1.ne']; linear_combination g-h
  have pos i : 0<rad i := add_pos (pow_pos pq _) (pow_pos pq _)
  have turn (ne : d≠0) (i : ℕ) (hi : i<m-1) :
      (|step (i+1)| < |step i| ↔ i < m/2) ∧ (|step i| < |step (i+1)| ↔ m/2 ≤ i) := by
    have absStep j (hj : j<m) : |step j|=|k*d| * rad j := by
      rw [increase j hj,abs_mul,abs_of_pos (pos j)]
    have nz := abs_pos.mpr (mul_ne_zero pk2.ne' ne)
    rw [absStep i (by omega),absStep (i+1) (by omega),mul_lt_mul_iff_right₀ nz,
      mul_lt_mul_iff_right₀ nz]
    have dec : StrictAnti (fun j : ℕ => q^j) := pow_right_strictAnti₀ pq uq
    let h := 2*(m-2-i)+1
    have id : rad (i+1)-rad i=(1-q^2)*(q^h-q^(2*i)) := by
      dsimp only [rad]; rw [show 2*(i+1)=2*i+2 by omega,show 2*(m-1-(i+1))+1=h by dsimp [h]; omega,
        show 2*(m-1-i)+1=h+2 by dsimp [h]; omega,pow_add,pow_add]; ring
    have positive : 0<1-q^2 := by nlinarith only [mul_pos (sub_pos.mpr uq) h1]
    by_cases l : i < m/2
    · have less := dec (show 2*i<h by dsimp [h]; omega)
      have lt := mul_neg_of_pos_of_neg positive (sub_neg.mpr less)
      have g : rad (i+1)<rad i := by linarith only [id,lt]
      exact ⟨iff_of_true g l,iff_of_false g.not_gt l.not_ge⟩
    · have less := dec (show h<2*i by dsimp [h]; omega)
      have lt := mul_pos positive (sub_pos.mpr less)
      have g : rad i<rad (i+1) := by linarith only [id,lt]
      exact ⟨iff_of_false g.not_gt l,iff_of_true g (le_of_not_gt l)⟩
  refine ⟨?_,?_,fun ne i hi => turn ne i hi,?_⟩
  · intro i hi a b; have h := xy i hi; constructor
    · rintro ⟨left,right⟩
      have id : (1+u*v*P)*(a-x i)=0 := by
        rw [←prod i hi]; linear_combination left-h.1+u*B i*(right-h.2)
      have ax := sub_eq_zero.mp ((mul_eq_zero.mp id).resolve_left dk.ne')
      exact ⟨ax,by rw [right,ax,←h.2]⟩
    · rintro ⟨rfl,rfl⟩; exact h
  · intro i hi; rw [increase i hi,mul_comm k d,mul_assoc]
    have plus := mul_pos pk2 (pos i)
    exact ⟨⟨fun h => pos_of_mul_pos_left h plus.le,fun h => mul_pos h plus⟩,
      ⟨fun h => (mul_eq_zero.mp h).resolve_right plus.ne',fun h => by rw [h,zero_mul]⟩,
      ⟨fun h => lt_of_not_ge fun z => h.not_ge (mul_nonneg z plus.le),
        fun h => mul_neg_of_neg_of_pos h plus⟩⟩
  · intro ne; refine ⟨⟨by omega,by omega⟩,?_⟩; intro i hi different
    by_cases small : i < m/2
    · have down j (ij : i < j) (bound : j ≤ m/2) : |step j| < |step i| := by
        induction j,ij using Nat.le_induction with
        | base => exact (turn ne i (by omega)).1.mpr small
        | succ j hj ih => exact ((turn ne j (by omega)).1.mpr (by omega)).trans (ih (by omega))
      exact down _ small le_rfl
    · have up j (ij : m/2 < j) (bound : j < m) : |step (m/2)| < |step j| := by
        induction j,ij using Nat.le_induction with
        | base => exact (turn ne (m/2) (by omega)).2.mpr le_rfl
        | succ j hj ih => exact (ih (by omega)).trans ((turn ne j (by omega)).2.mpr (by omega))
      exact up i (by omega) hi

end MathlibExt.Probability
