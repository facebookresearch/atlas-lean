/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-! # Best polynomial approximations to the residue indicators on the ternary integers -/

namespace MetaMathlibExt
open Filter Finset Polynomial Topology PadicInt
private abbrev K := ℚ_[3]
private abbrev Z := ℤ_[3]
private local instance ternaryMahlerBounded : IsBoundedSMul Z K := IsBoundedSMul.of_norm_smul_le
    (fun a x ↦ by change ‖(a:K)*x‖≤‖(a:K)‖*‖x‖;rw [norm_mul])
private def a (r : ZMod 3) : ℤ := if r=0 then -1 else if r=1 then 1 else 0
private def b (r : ZMod 3) : ℤ := if r=1 then -2 else 1
private def coeff (r : ZMod 3) : ℕ → ℤ
  | 0 => if r=0 then 1 else 0
  | n+1 => (-3)^((n/2):ℕ)*(if n%2=0 then a (r-(n/2:ℕ)) else b (r-(n/2:ℕ)))
private lemma step (n : ℕ) (r : ZMod 3) : coeff r (n+1)=coeff (r-1) n-coeff r n := by
  cases n with
  | zero => fin_cases r <;> decide
  | succ n =>
    by_cases e : n%2=0
    · simp only [coeff,show (n+1)/2=n/2 by omega,show (n+1)%2=1 by omega,e];simp only [ite_true,
        one_ne_zero,ite_false];rw [← mul_sub];congr 1
      have H : ∀ s : ZMod 3,b s=a (s-1)-a s := by decide
      convert H (r-(n/2:ℕ)) using 2;ring
    · simp only [coeff,show (n+1)/2=n/2+1 by omega,show (n+1)%2=0 by omega,e,ite_false,ite_true,
        Nat.cast_add,Nat.cast_one,pow_succ]
      have H : ∀ s : ZMod 3, -3*a (s-1)=b (s-1)-b s := by decide
      rw [show r-((n/2:ℕ)+1)=r-(n/2:ℕ)-1 by ring,show r-1-(n/2:ℕ)=r-(n/2:ℕ)-1 by ring,← mul_sub,
          ← H];ring
private noncomputable def ind (r : ZMod 3) : C(Z,K) where
  toFun x := if toZMod x=r then 1 else 0
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr;intro x
    apply ContinuousAt.congr_of_eventuallyEq (f:=fun _ ↦ if toZMod x=r then 1 else 0)
      continuousAt_const
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y h
    have H : toZMod (y-x)=0 := by
      change y-x∈RingHom.ker toZMod;rw [ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton,
          ← norm_lt_one_iff_dvd];exact h
    rw [map_sub,sub_eq_zero] at H;simp [H]
private lemma diff (r : ZMod 3) (n : ℕ) (x : Z) : (fwdDiff 1)^[n] (ind r : Z →
    K) x=(coeff (r-toZMod x) n:K) := by
  induction n generalizing x with
  | zero =>
    change (if toZMod x=r then (1:K) else 0)=((if r-toZMod x=0 then 1 else 0:ℤ):K)
    by_cases H : r=toZMod x
    · simp [H]
    · simp [Ne.symm H,H,sub_eq_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply'];change _-(fwdDiff 1)^[n] (ind r : Z → K) x=_;rw [ih,ih,step,
        map_add,map_one,Int.cast_sub];congr 2;ring
private noncomputable def ev (P : K[X]) : C(Z,K) := ⟨fun x ↦ P.eval (x:K),by fun_prop⟩
private lemma pdiff (P : K[X]) (n : ℕ) (h : P.natDegree < n) : (fwdDiff 1)^[n] (ev P : Z →
    K) 0 = 0 := by
  have gen (i : ℕ) (x : Z) : (fwdDiff 1)^[i] (ev P : Z → K) x=(fwdDiff 1)^[i] (fun x : K ↦
      P.eval x) (x:K) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];change _-_=_-_;rw [ih,ih];rfl
  rw [gen,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h];rfl
private lemma neg3 : ‖(-3:K)‖=(3:ℝ)⁻¹ := by rw [norm_neg];simpa [one_div] using Padic.norm_p (p:=3)
private lemma bound (r : ZMod 3) (n : ℕ) : ‖(coeff r (n+1):K)‖≤((3:ℝ)⁻¹)^(n/2) := by
  rw [coeff,Int.cast_mul,Int.cast_pow];push_cast;rw [norm_mul,norm_pow,show ‖(-3:K)‖=(3:ℝ)⁻¹ from
      neg3]
  apply mul_le_of_le_one_right (by positivity);split_ifs <;> exact Padic.norm_int_le_one (p:=3) _
private lemma witness (r : ZMod 3) (N : ℕ) : ∃ n>N, ‖(coeff r n:K)‖=((3:ℝ)⁻¹)^(N/2) := by
  let m := N/2;refine ⟨2*m+2,by dsimp [m];omega,?_⟩
  rw [show 2*m+2=(2*m+1)+1 by omega,coeff,show (2*m+1)%2=1 by omega,
      show (2*m+1)/2=m by omega];simp only [one_ne_zero,ite_false,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_ofNat,norm_mul,norm_pow,neg3]
  have h (s : ZMod 3) : ‖(b s:K)‖=1 := by
    dsimp only [b];split_ifs
    · push_cast;rw [norm_neg];exact Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
    · simp
  rw [h,mul_one]
private noncomputable def poly (r : ZMod 3) (n : ℕ) : K[X] :=
    C ((coeff r n:K)/(n.factorial:K)) * descPochhammer K n
private lemma rep (r : ZMod 3) (n : ℕ) : ev (poly r n)=mahlerTerm (p:=3) (coeff r n:K) n := by
  ext x;change (poly r n).eval (x:K)=_;rw [poly,eval_mul,eval_C,mahlerTerm_apply,
      mahler_apply];change _=(Ring.choose x n:Z)*(coeff r n:K)
  have B := Ring.map_choose (algebraMap Z K) x n
  change ((Ring.choose x n:Z):K)=Ring.choose (x:K) n at B;rw [B,Ring.choose_eq_smul,smul_eq_mul]
  have P (j : ℕ) : (descPochhammer K j).eval (x:K)=(descPochhammer ℤ j).smeval (x:K) := by
    induction j with | zero => simp | succ j ih => simp [descPochhammer_succ_right,eval_mul,
        smeval_mul,smeval_natCast,ih]
  rw [P];ring
private lemma best (r : ZMod 3) (N : ℕ) : IsLeast {s : ℝ | ∃ P : K[X], P.natDegree≤N ∧
    ‖ind r-ev P‖=s} (((3:ℝ)⁻¹)^(N/2)) := by
  have lower (P : K[X]) (D : P.natDegree≤N) : ((3:ℝ)⁻¹)^(N/2)≤‖ind r-ev P‖ := by
    obtain ⟨n,T,W⟩ := witness r N
    have C := IsUltrametricDist.norm_fwdDiff_iter_apply_le (1:Z) (ind r-ev P) 0 n
    have E := congrFun (fwdDiff_iter_add (1:Z) (⇑(ind r-ev P)) (ev P) n) 0
    rw [ContinuousMap.coe_sub,sub_add_cancel] at E;rw [Pi.add_apply,pdiff P n (by omega),add_zero,
        diff,map_zero,sub_zero] at E
    rw [← W];rwa [E]
  let P := ∑ n∈range (N+1),poly r n
  have deg : P.natDegree≤N := natDegree_sum_le_of_forall_le _ _ (fun n H ↦
      (natDegree_C_mul_le ..).trans (by rw [descPochhammer_natDegree];simpa using H))
  refine ⟨⟨P,deg,le_antisymm ?_ (lower P deg)⟩,?_⟩
  · have M := hasSum_mahler (ind r); simp_rw [diff,map_zero,sub_zero] at M
    have E := M.summable.sum_add_tsum_nat_add (N+1); rw [M.tsum_eq] at E
    have F : ev P=∑ n∈range (N+1),mahlerTerm (p:=3) (coeff r n:K) n := by
      ext x;dsimp only [P,ev,ContinuousMap.coe_mk];rw [eval_finsetSum,ContinuousMap.sum_apply]
      simp_rw [← rep];rfl
    have R : ind r-ev P=∑' n : ℕ,mahlerTerm (p:=3) (coeff r (n+(N+1)):K) (n+(N+1)) := by
      rw [F,sub_eq_iff_eq_add'];exact E.symm
    rw [R];apply (IsUltrametricDist.norm_tsum_le _).trans;apply ciSup_le;intro i
    rw [norm_mahlerTerm,show i+(N+1)=i+N+1 by omega];apply (bound r (i+N)).trans
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · rintro s ⟨P,D,rfl⟩;exact lower P D

/-- **Sharp polynomial approximation to the three ternary residue indicators.**
The Mahler coefficients in degrees $2m+1$ and $2m+2$ are cyclic shifts of
$(-3)^m(-1,1,0)$ and $(-3)^m(1,-2,1)$ respectively. For each residue separately,
the least possible uniform error in degree at most $N$ is $3^{-\lfloor N/2\rfloor}$.

Source: K. Conrad, [*Mahler expansions*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mahlerexpansions.pdf),
Theorems 2.1 and 4.1, pp. 3 and 9. The coefficients and the sharp errors are derived here. -/
public theorem sharp_polynomial_approximation_to_each_ternary_residue_class_indicator (r : ZMod 3) :
    ∃ f : C(ℤ_[3],ℚ_[3]), (∀ x, f x=if PadicInt.toZMod x=r then 1 else 0) ∧
      (∀ m : ℕ, let i := r-(m:ZMod 3)
        (fwdDiff 1)^[2*m+1] (f : ℤ_[3] →
            ℚ_[3]) 0=(-3)^m*(if i=0 then -1 else if i=1 then 1 else 0) ∧
        (fwdDiff 1)^[2*m+2] (f : ℤ_[3] → ℚ_[3]) 0=(-3)^m*(if i=1 then -2 else 1)) ∧
      ∀ N : ℕ, IsLeast {s : ℝ | ∃ P : Polynomial ℚ_[3], P.natDegree≤N ∧
        ‖f-⟨fun x : ℤ_[3] ↦ P.eval (x:ℚ_[3]),by fun_prop⟩‖=s} (((3:ℝ)⁻¹)^(N/2)) := by
  refine ⟨ind r,fun _ ↦ rfl,?_,best r⟩;intro m;dsimp only
  rw [diff,diff,map_zero,sub_zero,show 2*m+2=(2*m+1)+1 by omega];simp only [coeff,
      show (2*m)/2=m by omega,show (2*m+1)/2=m by omega,show 2*m%2=0 by omega,
      show (2*m+1)%2=1 by omega,one_ne_zero,ite_true,ite_false];simp [a,b]

end MetaMathlibExt
