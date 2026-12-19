/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Real Filter
open scoped BigOperators Topology

private def tally {n : ℕ} (x : BoolCube n) : ℤ := ∑ i, if x i then (1:ℤ) else -1
private noncomputable def walk (n : ℕ) : ℝ := (∑ x : BoolCube n, |(tally x:ℝ)|)/2^n
private def enc (n : ℕ) : Finset (Fin n) ≃ BoolCube n where
  toFun s i := decide (i∈s)
  invFun x := univ.filter fun i => x i
  left_inv s := by ext i; simp
  right_inv x := by funext i; simp
private lemma balance {n} (s : Finset (Fin n)) : tally (enc n s)=2*(s.card:ℤ)-n := by
  change (∑ i : Fin n, if decide (i∈s) then (1:ℤ) else -1)=_
  have h i : (if decide (i∈s) then (1:ℤ) else -1)=2*(if i∈s then 1 else 0)-1 := by
    split_ifs <;> simp_all
  simp_rw [h]; rw [sum_sub_distrib, ← mul_sum]; simp
private noncomputable def central (k : ℕ) : ℝ := (k.centralBinom:ℝ)/2^(2*k)
private lemma walk_step n : walk (n+1)=walk n +
    (∑ x : BoolCube n, if tally x=0 then (1:ℝ) else 0)/2^n := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  dsimp only [walk]; rw [← e.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  have proj (b : Bool) (x : BoolCube n) : tally (e (b,x))=(if b then 1 else -1)+tally x := by
    change (∑ i, if Fin.cons (α := fun _ => Bool) b x i then (1:ℤ) else -1)=_
    rw [Fin.sum_univ_succ]; simp [tally]
  simp_rw [proj]
  simp only [Bool.false_eq_true,ite_false,ite_true,Int.cast_add,Int.cast_neg,Int.cast_one]
  rw [pow_succ]
  have eq (z : ℤ) : |1+(z:ℝ)|+|-1+(z:ℝ)|=2*|(z:ℝ)|+2*(if z=0 then 1 else 0) := by
    rcases lt_trichotomy z 0 with neg|zero|pos
    · have h : (z:ℝ)≤ -1 := by exact_mod_cast (show z≤ -1 by omega)
      simp only [neg.ne,↓reduceIte]; rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; ring
    · norm_num [zero]
    · have h : (1:ℝ)≤z := by exact_mod_cast (show 1≤z by omega)
      simp only [pos.ne',↓reduceIte]; rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; ring
  have main := sum_congr (s₁ := (univ : Finset (BoolCube n))) rfl (fun x _ => eq (tally x))
  simp only [sum_add_distrib, ← mul_sum] at main; field_simp; linarith only [main]
private lemma ties (n : ℕ) : (∑ x : BoolCube n, if tally x=0 then (1:ℝ) else 0)=
    if Even n then (Nat.centralBinom (n/2):ℝ) else 0 := by
  rw [← (enc n).sum_comp]; simp_rw [balance]
  rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
  · have h (s : Finset (Fin (k+k))) : 2*(s.card:ℤ)-(k+k:ℕ)=0 ↔ s.card=k := by omega
    simp_rw [h]; rw [sum_boole]; norm_cast
    have eq : (univ.filter fun s : Finset (Fin (k+k)) => s.card=k)=univ.powersetCard k := by
      ext; simp
    simp [eq,Nat.centralBinom,two_mul,show (k+k)/2=k by omega]
  · have h (s : Finset (Fin (2*k+1))) : ¬ 2*(s.card:ℤ)-(2*k+1:ℕ)=0 := by omega
    simp only [show ¬Even (2*k+1) by simp,↓reduceIte]
    exact sum_eq_zero fun s _ => by simp only [h s,↓reduceIte]
private lemma pair_walk (k : ℕ) :
    walk (2*k+1)=(2*k+1:ℝ)*central k ∧ walk (2*k+2)=walk (2*k+1) := by
  have pair (k : ℕ) : walk (2*k+2)=walk (2*k+1) := by rw [walk_step,ties]; simp
  refine ⟨?_,pair k⟩
  induction k with
  | zero =>
    change walk (0+1)=_
    rw [walk_step,ties]; norm_num [walk,central,tally,Nat.centralBinom]
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,walk_step,pair,ih,ties]
    have E : Even (2*k+2) := ⟨k+1,by omega⟩
    simp only [E,↓reduceIte]; rw [show (2*k+2)/2=k+1 by omega]; dsimp only [central]
    have c : ((k:ℝ)+1)*((k+1).centralBinom:ℝ)=2*(2*k+1)*k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    push_cast; rw [show 2*(k+1)=2*k+2 by omega,pow_add]; field_simp; nlinarith only [c]
private lemma central_wallis (k : ℕ) : (2*k+1:ℝ)*(central k)^2=(Wallis.W k)⁻¹ := by
  have h : ((2*k).choose k:ℝ)*(k.factorial:ℝ)*(k.factorial:ℝ)=((2*k).factorial:ℝ) := by
    exact_mod_cast (show (2*k).choose k*k.factorial*k.factorial=(2*k).factorial by
      simpa [show 2*k-k=k by omega] using
        Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega))
  rw [Wallis.W_eq_factorial_ratio]; dsimp only [central,Nat.centralBinom]
  rw [show 4*k=2*k+2*k by omega,pow_add]; field_simp; rw [← h]; ring

/-- **Equal singleton correlations limit the first Fourier level.**
Let a sign-valued rule on $n>0$ independent fair bits have the same Fourier coefficient on
every singleton. Its first-level weight, the sum of those squared coefficients, is at most
$1/W_{\lfloor(n-1)/2\rfloor}$, where $W_k$ is the product for $j=1,\dots,k$ of
$(2j)^2/((2j-1)(2j+1))$. These bounds converge to $2/\pi$ as the input length grows.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.58, p. 60. The book states the asymptotic upper bound; the
finite expression using Wallis products that witnesses its error term is proved here. -/
theorem equal_singleton_limit :
    let B := fun n : ℕ => (Wallis.W ((n-1)/2))⁻¹
    Tendsto B atTop (𝓝 (2/π)) ∧ ∀ n : ℕ, 0<n → ∀ f : BoolCube n → ℝ,
      (∀ x, |f x|=1) → (∀ i j, boolFourierCoeff n f {i}=boolFourierCoeff n f {j}) →
      (∑ i, (boolFourierCoeff n f {i})^2) ≤ B n := by
  intro B
  have top : Tendsto (fun n : ℕ => (n-1)/2) atTop atTop := by
    apply tendsto_atTop.2; intro a; filter_upwards [eventually_ge_atTop (2*a+1)] with n h; omega
  refine ⟨?_,?_⟩
  · simpa [B,inv_div] using (Wallis.tendsto_W_nhds_pi_div_two.comp top).inv₀ pi_div_two_pos.ne'
  intro n hn f sign same
  let c := boolFourierCoeff n f {⟨0,hn⟩}
  have sum : (∑ i : Fin n,boolFourierCoeff n f {i})=(n:ℝ)*c := by simp_rw [same _ ⟨0,hn⟩]; simp [c]
  have sc : |(n:ℝ)*c|≤walk n := by
    rw [← sum]
    simp only [boolFourierCoeff, ← sum_div, Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    rw [sum_comm]
    dsimp only [walk]; push_cast; rw [abs_div,abs_of_nonneg (by positivity : 0≤(2:ℝ)^n)]
    apply div_le_div_of_nonneg_right _ (by positivity); apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum; intro x _; simp only [cubeChi,prod_singleton, ← mul_sum,abs_mul,sign,one_mul]
    have eq : (tally x:ℝ)=∑ i,cubeVal (x i) := by
      dsimp only [tally]; push_cast; apply sum_congr rfl; intro i _; cases x i <;> rfl
    rw [eq]
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  let k := (n-1)/2; have kw := pair_walk k
  have kd : n=2*k+1 ∨ n=2*k+2 := by dsimp only [k]; omega
  have E : walk n=(2*k+1:ℝ)*central k := kd.elim (fun h => h ▸ kw.1) (fun h => h ▸ kw.2.trans kw.1)
  have en : (2*k+1:ℝ)≤n := by exact_mod_cast (show 2*k+1≤n by omega)
  have pos : 0≤central k := by dsimp [central]; positivity
  rw [E,abs_mul,abs_of_nonneg nn.le] at sc
  have t : ((n:ℝ)*|c|)^2 ≤ ((2*k+1:ℝ)*central k)^2 := by gcongr
  have L : (n:ℝ)*c^2 ≤ (2*k+1:ℝ)*(central k)^2 := by
    apply (le_of_mul_le_mul_left (a := (n:ℝ)) _ nn)
    have aux := mul_le_mul_of_nonneg_right en (show 0≤(2*k+1:ℝ)*(central k)^2 by positivity)
    rw [mul_pow,sq_abs] at t; nlinarith only [t,aux]
  have flat (i : Fin n) : boolFourierCoeff n f {i}=c := same _ _
  simp_rw [flat]; rw [central_wallis] at L; simpa [B,k] using L

end BooleanCube
