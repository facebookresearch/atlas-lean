/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

namespace MetaMathlibExt
local notation "cent" => Nat.centralBinom
namespace ReflectionCycle
open Polynomial Function

/-- The first interpolation constant. -/
@[expose] public def b (d : ℕ) : ℚ := d-d*((d:ℚ)^2+1)/((d+1:ℚ)*cent d-d)
/-- The second interpolation constant. -/
@[expose] public def c (d : ℕ) : ℚ := b d-d^2-1
-- Linear factors for the positive and nonpositive interpolation arguments.
private noncomputable def block (pos : Bool) (d : ℕ) : ℚ[X] :=
  if pos then (descPochhammer ℚ d).comp (X-1) else ascPochhammer ℚ d
private lemma block_zero (pos : Bool) : block pos 0 = 1 := by cases pos <;> simp [block]
private lemma block_succ (pos : Bool) (n : ℕ) :
    block pos (n+1) = block pos n*(X+C (if pos then -((n:ℚ)+1) else n)) := by
  cases pos
  · simp [block, ascPochhammer_succ_right]
  · simp only [block, ite_true, descPochhammer_succ_right, mul_comp, sub_comp, X_comp,
      natCast_comp, map_neg, map_add, map_natCast, map_one]
    congr 1
    ring
/-- The two polynomials with respective shifts b and c. -/
public noncomputable def side (d : ℕ) (pos : Bool) :=
  (X+C (if pos then b d else c d))*block pos d
/-- Reduced denominator. -/
public noncomputable def H (d : ℕ) := side d true-side d false
/-- Reduced numerator. -/
public noncomputable def N (d : ℕ) := side d true-X*H d
/-- The map N/H evaluated away from its poles. -/
public noncomputable def f (d : ℕ) (x : ℚ) := (N d).eval x/(H d).eval x
private lemma growth (d : ℕ) : 2*cent d≤cent (d+1) := by
  cases d with
  | zero => decide
  | succ n =>
    simp only [Nat.centralBinom, two_mul]
    rw [show n+1+1+(n+1+1)=(n+1+(n+1))+1+1 by omega,Nat.choose_succ_succ,
      Nat.choose_succ_succ (n+1+(n+1)) n,Nat.choose_succ_succ (n+1+(n+1)) (n+1)]
    simp only [Nat.succ_eq_add_one]; omega
private lemma lower (d : ℕ) (h : 2 ≤ d) : d ^ 2 + 1 ≤ cent d := by
  induction d,h using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih => have g := growth n; nlinarith [Nat.zero_le ((n-2)^2),Nat.sub_add_cancel hn]
private lemma bounds (d : ℕ) (h : 2 ≤ d) : (d:ℚ) - 1<b d ∧ b d<d ∧ (d:ℚ)< -(c d) := by
  have hn : (2:ℚ)≤d := by exact_mod_cast h
  have lo : (d:ℚ)^2+1≤cent d := by exact_mod_cast lower d h
  have big : (d:ℚ)*((d:ℚ)^2+1)<(d+1:ℚ)*cent d-d := by
    nlinarith [mul_nonneg (by linarith : (0:ℚ)≤d+1) (sub_nonneg.mpr lo),sq_nonneg ((d:ℚ)-1)]
  have den : 0<(d+1:ℚ)*cent d-d := lt_trans (by positivity) big
  have low : 0<(d:ℚ)*((d:ℚ)^2+1)/((d+1:ℚ)*cent d-d) := div_pos (by positivity) den
  have hi := (div_lt_one den).mpr big
  have lb : (d:ℚ)-1<b d := by unfold b; linarith
  have ub : b d<d := by unfold b; linarith
  exact ⟨lb,ub,by unfold c; nlinarith [sq_nonneg ((d:ℚ)-1)]⟩
private lemma degB (d : ℕ) (p : Bool) : (block p d).IsMonicOfDegree d := by
  induction d with
  | zero => simp [block_zero]
  | succ n ih => rw [block_succ]; exact ih.mul ⟨natDegree_X_add_C _,monic_X_add_C _⟩
private lemma shiftDeg (d : ℕ) (p : Bool) : (side d p).IsMonicOfDegree (d+1) := by
  unfold side; rw [Nat.add_comm]
  exact (show (X+C (if p then b d else c d)).IsMonicOfDegree 1 from
    ⟨natDegree_X_add_C _,monic_X_add_C _⟩).mul (degB d p)
private lemma nextDiff (d : ℕ) : (block true d).nextCoeff-(block false d).nextCoeff= -(d:ℚ)^2 := by
  induction d with
  | zero => simp [block_zero]
  | succ n ih =>
    simp only [block_succ,Monic.nextCoeff_mul (degB n _).monic (monic_X_add_C _),nextCoeff_X_add_C,
      ite_true,Bool.false_eq_true,ite_false,Nat.cast_succ]; linear_combination ih
private lemma degree (d : ℕ) : (H d).IsMonicOfDegree d ∧ (N d).natDegree≤d := by
  have deg (p : Bool) := shiftDeg d p
  have bh : (H d).natDegree≤d :=
    Nat.le_of_lt_succ ((deg true).natDegree_sub_lt (by omega) (deg false))
  have cf (p : Bool) : (side d p).coeff d=(if p then b d else c d)+(block p d).nextCoeff := by
    have n := nextCoeff_of_natDegree_pos
      (show 0<(side d p).natDegree by rw [(deg p).natDegree_eq]; omega)
    rw [(deg p).natDegree_eq,Nat.add_sub_cancel] at n
    rw [←n,side,Monic.nextCoeff_mul (monic_X_add_C _)
      (degB d p).monic,nextCoeff_X_add_C]
  have hd : (H d).IsMonicOfDegree d := (isMonicOfDegree_iff ..).mpr ⟨bh,by
    rw [H,coeff_sub,cf,cf]; dsimp [c]; linear_combination nextDiff d⟩
  refine ⟨hd,Nat.le_of_lt_succ ((deg true).natDegree_sub_lt (by omega) ?_)⟩
  change (X*H d).IsMonicOfDegree (d+1); rw [Nat.add_comm]
  exact (show (X:ℚ[X]).IsMonicOfDegree 1 from ⟨natDegree_X,monic_X⟩).mul hd
private lemma evalBlock (p : Bool) (n : ℕ) (x : ℚ) : (block p n).eval x=0 ↔
    ∃ i<n,x=(if p then ((i:ℚ)+1) else -(i:ℚ)) := by
  induction n with
  | zero => simp [block_zero]
  | succ n ih =>
    rw [block_succ,eval_mul,mul_eq_zero,ih,eval_add,eval_C,eval_X]
    simp only [Nat.lt_succ_iff]; constructor
    · rintro (⟨i,hi,eq⟩|e)
      · exact ⟨i,hi.le,eq⟩
      · exact ⟨n,le_rfl,by cases p <;> simp_all <;> linarith⟩
    · rintro ⟨i,hi,e⟩; rcases hi.eq_or_lt with rfl|hi
      · right; cases p <;> simp [e]
      · exact Or.inl ⟨_,hi,e⟩
private lemma endRatio (d : ℕ) :
    (block true d).eval (-(d:ℚ))=cent d*(block false d).eval (-(d:ℚ)) := by
  have A (n : ℕ) : (block true n).eval (-(d:ℚ))=(-1:ℚ)^n*(Nat.ascFactorial (d+1) n) := by
    induction n with
    | zero => simp [block_zero]
    | succ n ih =>
      simp only [block_succ,eval_mul,eval_add,eval_X,eval_C,ite_true,ih,
        Nat.ascFactorial_succ,pow_succ]; push_cast; ring
  have B (n : ℕ) (le : n≤d) : (block false n).eval (-(d:ℚ))=(-1:ℚ)^n*(d.descFactorial n) := by
    induction n with
    | zero => simp [block_zero]
    | succ n ih =>
      rw [block_succ,eval_mul,ih (by omega),Nat.descFactorial_succ,
        Nat.cast_mul,Nat.cast_sub (by omega)]; simp; ring
  rw [A,B d le_rfl,Nat.descFactorial_self,Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast; simp only [Nat.centralBinom, two_mul]; ring
private lemma cp (d : ℕ) (h : 2 ≤ d) : IsCoprime (N d) (H d) := by
  obtain ⟨lo,hi,ch⟩ := bounds d h
  have linear (a b : ℚ) (ne : a≠b) : IsCoprime (X+C a) (X+C b) := by
    have u : IsUnit (-a- -b) := isUnit_iff_ne_zero.mpr (by intro e; apply ne; linarith)
    simpa using isCoprime_X_sub_C_of_isUnit_sub u
  have all (a : ℚ) (p : Bool) (n : ℕ) (ne : ∀ i<n,a≠if p then -((i:ℚ)+1) else i) :
      IsCoprime (X+C a) (block p n) := by
    induction n with
    | zero => exact ⟨0,1,by simp [block_zero]⟩
    | succ n ih =>
      rw [block_succ]
      exact (ih (fun i less => ne i (by omega))).mul_right (linear _ _ (ne n (by omega)))
  have ab (n : ℕ) : IsCoprime (block true n) (block false d) := by
    induction n with
    | zero => exact ⟨1,0,by simp [block_zero]⟩
    | succ n ih =>
      rw [block_succ]
      apply ih.mul_left; apply all; intro i _; simp
      linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) n]
  have left := linear (b d) (c d) (by unfold c; nlinarith [sq_nonneg (d:ℚ)])
  have ea := all (b d) false d (by
    intro i lt e; simp only [Bool.false_eq_true,ite_false] at e
    have l : (i:ℚ)+1≤d := by exact_mod_cast lt
    linarith)
  have ec := all (c d) true d (by
    intro i lt e; simp only [ite_true] at e
    have l : (i:ℚ)+1≤d := by exact_mod_cast lt
    linarith)
  obtain ⟨u,v,eq⟩ := (left.mul_right ea).mul_left (ec.symm.mul_right (ab d))
  refine ⟨u+v,(u+v)*X-v,?_⟩; change u*side d true+v*side d false=1 at eq
  unfold N H; linear_combination eq

private lemma values (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : ℕ, 0 < i → i ≤ d → (H d).eval (i:ℚ)≠0 ∧ f d i= -(i:ℚ)) ∧
    (∀ i : ℕ,i<d → (H d).eval (-(i:ℚ))≠0 ∧ f d (-(i:ℚ))=i+1) ∧
    (H d).eval (-(d:ℚ))≠0 ∧ f d (-(d:ℚ))=0 := by
  obtain ⟨lo,hi,ch⟩ := bounds d hd
  have sideA (x : ℚ) : (side d true).eval x=(x+b d)*(block true d).eval x := by simp [side]
  have sideB (x : ℚ) : (side d false).eval x=(x+c d)*(block false d).eval x := by simp [side]
  have posA (i : ℕ) : (block true d).eval (-(i:ℚ))≠0 := by
    intro z; obtain ⟨k,_,e⟩ := (evalBlock ..).mp z; simp only [ite_true] at e
    linarith [Nat.cast_nonneg (α:=ℚ) k,Nat.cast_nonneg (α:=ℚ) i]
  constructor
  · intro i pi le; have x1 : (block true d).eval (i:ℚ)=0 :=
      (evalBlock ..).mpr ⟨i-1,by omega,by simp [Nat.cast_sub (show 1 ≤ i by omega)]⟩
    have x2 : (block false d).eval (i:ℚ)≠0 := by
      intro z; obtain ⟨k,_,e⟩ := (evalBlock ..).mp z
      simp only [Bool.false_eq_true,ite_false] at e
      linarith [Nat.cast_nonneg (α:=ℚ) k,show (0:ℚ) < i by exact_mod_cast pi]
    have ne : (i:ℚ)+c d≠0 := by
      have q : (i:ℚ)≤d := by exact_mod_cast le
      linarith
    have den : (H d).eval (i:ℚ)≠0 := by simp [H,sideA,sideB,x1,ne,x2]
    exact ⟨den,by unfold f; apply (div_eq_iff den).mpr; simp [N,sideA,x1]⟩
  constructor
  · intro i lt; have x2 : (block false d).eval (-(i:ℚ))=0 := (evalBlock ..).mpr ⟨i,lt,rfl⟩
    have ne : -(i:ℚ)+b d≠0 := by
      have q : (i:ℚ)+1≤d := by exact_mod_cast lt
      linarith
    have den : (H d).eval (-(i:ℚ))≠0 := by simp [H,sideA,sideB,x2,ne,posA]
    refine ⟨den,(div_eq_iff den).mpr ?_⟩; simp [N,H,side, x2]; ring
  · have dn : (d+1:ℚ)*cent d-d≠0 := by
      have low : (d:ℚ)^2+1≤cent d := by exact_mod_cast lower d hd
      intro z
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℚ) d) (sub_nonneg.mpr low),sq_nonneg (d:ℚ)]
    have en : (N d).eval (-(d:ℚ))=0 := by
      simp only [N,H,eval_sub,eval_mul,eval_X,sideA,sideB,endRatio]; unfold c b
      field_simp [dn]; ring
    have nz : -(d:ℚ)+b d≠0 := by linarith
    have den : (H d).eval (-(d:ℚ))≠0 := by
      intro z; rw [N,eval_sub,eval_mul,z,mul_zero,sub_zero,sideA] at en
      exact (mul_ne_zero nz (posA d)) en
    exact ⟨den,by simp [f,en]⟩
private lemma orbit (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : ℕ,i≤d → (f d)^[2*i] 0= -(i:ℚ)) ∧
    (∀ i : ℕ,i<d → (f d)^[2*i+1] 0=i+1) ∧ minimalPeriod (f d) 0=2*d+1 := by
  obtain ⟨a,b,_,last⟩ := values d hd
  have ev (i : ℕ) (h : i≤d) : (f d)^[2*i] 0= -(i:ℚ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2*(i+1)=2*i+1+1 by omega,iterate_succ_apply',iterate_succ_apply',ih (by omega),
        (b _ (by omega)).2,←Nat.cast_one (R:=ℚ),←Nat.cast_add,(a (i+1) (by omega) h).2]
  have od (i : ℕ) (h : i<d) : (f d)^[2*i+1] 0=i+1 := by rw [iterate_succ_apply',ev _ h.le,(b _ h).2]
  have per : IsPeriodicPt (f d) (2*d+1) 0 := by
    change (f d)^[2*d+1] 0=0; rw [iterate_succ_apply',ev d le_rfl,last]
  let m := minimalPeriod (f d) 0
  have pos : 0<m := minimalPeriod_pos_of_mem_periodicPts ⟨_,by omega,per⟩
  have le := per.minimalPeriod_le (by omega); refine ⟨ev,od,le_antisymm le ?_⟩
  by_contra! lt; change m<2*d+1 at lt
  have ret : (f d)^[m] 0=0 := isPeriodicPt_minimalPeriod ..
  by_cases even : m%2=0
  · let i := m/2; have mi : m=2*i := by dsimp [i]; omega
    rw [mi,ev _ (by omega)] at ret; have z : (i:ℚ)=0 := by linarith
    have i0 : i=0 := by exact_mod_cast z
    omega
  · let i := m/2; have mi : m=2*i+1 := by dsimp [i]; omega
    rw [mi,od _ (by omega)] at ret; linarith [Nat.cast_nonneg (α:=ℚ) i]
/-- The rational function with reduced numerator N and monic denominator H. -/
public noncomputable def frac (d : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (N d)/algebraMap ℚ[X] (RatFunc ℚ) (H d)
private lemma reduced (d : ℕ) (hd : 2 ≤ d) : (frac d).num = N d ∧ (frac d).denom = H d := by
  have mon := (degree d).1.monic
  have eq := (RatFunc.num_mul_eq_mul_denom_iff (x:=frac d) mon.ne_zero).mpr rfl
  have dvd := (cp d hd).symm.dvd_of_dvd_mul_left
    (show H d∣N d*(frac d).denom from ⟨_,by rw [←eq,mul_comm]⟩)
  have other := (RatFunc.denom_dvd (x:=frac d) mon.ne_zero).mpr ⟨N d,rfl⟩
  have h := Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom (frac d)) mon
    (associated_of_dvd_dvd other dvd)
  exact ⟨mul_right_cancel₀ mon.ne_zero (h ▸ eq),h⟩
end ReflectionCycle
open ReflectionCycle Function Polynomial
local notation "block" => (fun (pos : Bool) (d : ℕ) =>
  cond pos (Polynomial.comp (descPochhammer ℚ d) (X-1)) (ascPochhammer ℚ d))

/-- **An explicit rational cycle of length twice the degree plus one.**
For every integer d≥2, put A(z)=∏ᵢ₌₁ᵈ(z−i), B(z)=∏ᵢ₌₀ᵈ⁻¹(z+i) and C=binom(2d,d).
Set b=d−d(d²+1)/((d+1)C−d) and c=b−d²−1. The map is f(z)=N(z)/H(z), where
H(z)=(z+b)A(z)−(z+c)B(z) and N(z)=(z+b)A(z)−zH(z). Its degree is d: H is monic of
degree d, N has degree at most d, and the two have no common factor of positive degree.
Indeed C≥d²+1 gives d−1<b<d and −c>d. The identity A(−d)=C B(−d) gives N(−d)=0.
Each denominator on the orbit is nonzero. The values f(i)=−i for 1≤i≤d,
f(−i)=i+1 for 0≤i<d and f(−d)=0 give the rational cycle
0→1→−1→2→−2→⋯→d→−d→0, of exact period 2d+1. For d=2 the map is
f(z)=(22−39z−25z²)/(22+12z+8z²), with cycle 0→1→−1→2→−2→0.

Source: posed as an exercise in J. H. Silverman, *Lecture Notes on Arithmetic Dynamics*, Arizona
Winter School 2010,
[§5.3, Exercise L, p. 16](https://swc-math.github.io/aws/2010/2010SilvermanNotes.pdf#page=16).
The exercise asks for existence; the coefficients and cycle are constructed here. -/
public theorem an_explicit_rational_cycle_of_length_twice_the_degree_plus_one :
    (∀ d : ℕ,2≤d → d^2+1≤cent d ∧ ((d:ℚ)-1<b d ∧ b d<d ∧ (d:ℚ)< -c d) ∧
      (H d).IsMonicOfDegree d ∧ (N d).natDegree≤d ∧ IsCoprime (N d) (H d) ∧
      ((frac d).num=N d ∧ (frac d).denom=H d) ∧
      (block true d).eval (-(d:ℚ))=cent d*(block false d).eval (-(d:ℚ)) ∧
      (∀ i : ℕ, 0 < i → i ≤ d → (H d).eval (i:ℚ)≠0 ∧ f d i= -(i:ℚ)) ∧
      (∀ i : ℕ,i<d → (H d).eval (-(i:ℚ))≠0 ∧ f d (-(i:ℚ))=i+1) ∧
      ((H d).eval (-(d:ℚ))≠0 ∧ f d (-(d:ℚ))=0) ∧
      (∀ i : ℕ,i≤d → (f d)^[2*i] 0= -(i:ℚ)) ∧
      (∀ i : ℕ,i<d → (f d)^[2*i+1] 0=i+1) ∧ minimalPeriod (f d) 0=2*d+1) ∧
    (∀ x : ℚ,f 2 x=(22-39*x-25*x^2)/(22+12*x+8*x^2)) := by
  constructor
  · intro d hd; obtain ⟨a,b,c⟩ := values d hd
    exact ⟨lower d hd,bounds d hd,(degree d).1,(degree d).2,cp d hd,reduced d hd,
      endRatio d,a,b,c,orbit d hd⟩
  · intro x
    have n : (N 2).eval x=(22-39*x-25*x^2)/8 := by
      norm_num [N,H,side,block_succ,block_zero,b,c,Nat.centralBinom,
        Nat.choose,eval_ofNat]; ring
    have h : (H 2).eval x=(22+12*x+8*x^2)/8 := by
      norm_num [H,side,block_succ,block_zero,b,c,Nat.centralBinom,
        Nat.choose,eval_ofNat]; ring
    have hpos : 0 < 22+12*x+8*x^2 := by nlinarith [sq_nonneg (4*x+3)]
    unfold f; rw [n,h]; field_simp [hpos.ne']
end MetaMathlibExt
