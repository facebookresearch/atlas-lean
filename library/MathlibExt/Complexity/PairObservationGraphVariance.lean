/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Degree imbalance gives the exact excess variance of a graph of pair observations.**
Take independent fair sign readings and a symmetric real score on a pair of readings. Average
that score over a nonempty simple graph of observed pairs. Let $a$ be either singleton Walsh
coefficient of the pair score and $b$ its two-bit coefficient. With $m$ edges and vertex
degrees $d_i$, the variance is $(a^2\sum_i d_i^2+b^2m)/m^2$. At fixed vertex and edge counts,
the excess over the regular-design bound is $a^2\sum_i(d_i-\bar d)^2/m^2$. On $n$ vertices the
average has mean $(F(+,+)+2F(+,-)+F(-,-))/4$. With $\bar d=2m/n$, its variance equals the bound
$4a^2/n+b^2/m$ if and only if $a=0$ or every vertex has degree $\bar d$, including vertices
never sampled.

Exercise 3.41(a) of the source asks about reusing one batch to estimate low-degree Fourier
coefficients; this motivates the setting. The exact graph-dependent variance of pair averages
and its degree-imbalance penalty are derived here.

Source: [R. O'Donnell, *Analysis of Boolean Functions*
(Exercise 3.41(a), p. 90)][odonnell2021boolean]. -/
theorem pair_observation_graph_variance {n : ℕ} (hn : 0 < n) (F : Bool → Bool → ℝ)
    (sym : ∀ a b, F a b = F b a) (G : Finset (Fin n × Fin n)) (edges : G.Nonempty)
    (simple : ∀ e ∈ G, e.1 < e.2) :
    let m := (G.card:ℝ); let d := fun i => ∑ e∈G,if i=e.1 ∨ i=e.2 then (1:ℝ) else 0
    let mu := (F true true+2*F true false+F false false)/4
    let a := (F true true-F false false)/4; let b := (F true true-2*F true false+F false false)/4
    let score := fun x : BoolCube n => (∑ e∈G,F (x e.1) (x e.2))/m
    let V := 𝔼 x,(score x-mu)^2
    let floorV := 4*a^2/n+b^2/m
    (𝔼 x,score x)=mu ∧ V=(a^2*(∑ i,d i^2)+b^2*m)/m^2 ∧
      V=floorV+(a^2/m^2)*∑ i,(d i-2*m/n)^2 ∧
      (V=floorV ↔ a=0 ∨ ∀ i,d i=2*m/n) := by
  classical
  intro m d mu a b score V floorV
  have mp : 0<m := Nat.cast_pos.mpr (card_pos.mpr edges); have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let tag := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  have unit (i : Fin n) e (he : e∈G) : (if i=e.1 ∨ i=e.2 then (1:ℝ) else 0)=
      (if i=e.1 then 1 else 0)+(if i=e.2 then 1 else 0) := by
    have ne := (simple e he).ne; by_cases l : i=e.1 <;> by_cases r : i=e.2 <;> simp_all
  have weighted (w : Fin n → ℝ) : (∑ i,d i*w i)=∑ e∈G,(w e.1+w e.2) := by
    dsimp only [d]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro e he
    simp_rw [unit _ e he,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true]
  have degrees : (∑ i,d i)=2*m := by simpa [m,two_mul,add_comm] using weighted (fun _ => 1)
  have inject : Set.InjOn tag (G : Set (Fin n × Fin n)) := by
    rintro ⟨i,j⟩ ij ⟨k,l⟩ kl eq; have hij : i<j := simple _ ij; have hkl : k<l := simple _ kl
    change ({i,j} : Finset (Fin n))={k,l} at eq
    have ei : i∈({k,l} : Finset (Fin n)) := eq ▸ by simp
    have ej : j∈({k,l} : Finset (Fin n)) := eq ▸ by simp
    simp only [mem_insert,mem_singleton] at ei ej
    rcases ei with a|a <;> rcases ej with b|b <;> grind
  have chi e (he : e∈G) x : cubeChi n (tag e) x=cubeVal (x e.1)*cubeVal (x e.2) := by
    simp [tag,cubeChi,(simple e he).ne]
  have two (u v : Bool) : F u v=mu+a*(cubeVal u+cubeVal v)+b*(cubeVal u*cubeVal v) := by
    cases u <;> cases v <;> simp [mu,a,b,sym false true] <;> ring
  let A := fun S : Finset (Fin n) => ∑ i : Fin n,if {i}=S then d i else 0
  let B := fun S => if S∈G.image tag then (1:ℝ) else 0
  let h := fun x => m*(score x-mu)
  have value x : h x=a*(∑ i,d i*cubeChi n {i} x)+b*∑ e∈G,cubeChi n (tag e) x := by
    dsimp only [h,score]; rw [mul_sub,mul_div_cancel₀ _ mp.ne']
    simp_rw [two,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    rw [weighted]; simp only [cubeChi_singleton]; rw [sum_congr rfl (fun e he => chi e he x)]
    change m*mu+_+_-m*mu=_; ring
  have cf S : boolFourierCoeff n h S=a*A S+b*B S := by
    rw [boolFourierCoeff_eq_expect]
    simp_rw [value,add_mul,expect_add_distrib,mul_assoc,←mul_expect,sum_mul,expect_sum_comm,
      mul_assoc,←mul_expect,←boolFourierCoeff_eq_expect,boolFourierCoeff_cubeChi]
    dsimp only [A,B]; congr 1
    · simp [mul_ite]
    · have swap := sum_image (s := G) (f := fun U => if U=S then (1:ℝ) else 0) inject
      rw [←swap]; simp only [sum_ite_eq']
  have zero : boolFourierCoeff n h ∅=0 := by
    rw [cf]; have no : ∅∉G.image tag := by simp [tag]
    simp only [A,B,no,ite_false]; simp
  have second : (𝔼 x,h x^2)=a^2*(∑ i,d i^2)+b^2*m := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [cf]
    have A1 (i : Fin n) : A {i}=d i := by simp [A]
    have per S : (a*A S+b*B S)^2=(∑ i,if {i}=S then a^2*(d i)^2 else 0)
        +(if S∈G.image tag then b^2 else 0) := by
      by_cases ex : ∃ i : Fin n,{i}=S
      · obtain ⟨i,rfl⟩ := ex; have notwo : {i}∉G.image tag := by
          rintro he; obtain ⟨e,he,eq⟩ := mem_image.mp he
          have card := congrArg Finset.card eq; simp [tag,(simple e he).ne] at card
        simp only [A1,B,notwo,ite_false,mul_zero,add_zero]; simp [mul_pow]
      · have none i : ({i} : Finset (Fin n))≠S := fun eq => ex ⟨i,eq⟩
        dsimp only [A,B]; simp [none]
    simp_rw [per,sum_add_distrib]; rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,←mul_sum,←sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_image_of_injOn inject]
    dsimp only [m]; ring
  have mean : (𝔼 x,score x)=mu := by
    rw [←expect_eq_boolFourierCoeff_empty] at zero; change (𝔼 x,m*(score x-mu))=0 at zero
    rw [←mul_expect,expect_sub_distrib,Fintype.expect_const] at zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left mp.ne')
  have scaled : V=(a^2*(∑ i,d i^2)+b^2*m)/m^2 := by
    apply (eq_div_iff (pow_ne_zero _ mp.ne')).mpr; change (𝔼 x,(m*(score x-mu))^2)=_ at second
    simp_rw [mul_pow,←mul_expect] at second; linarith only [second]
  have deviations : (∑ i,(d i-2*m/n)^2)=(∑ i,d i^2)-4*m^2/n := by
    simp_rw [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,mul_comm (2:ℝ) (d _),←sum_mul,
      degrees,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp; ring
  have gap : V=floorV+(a^2/m^2)*∑ i,(d i-2*m/n)^2 := by
    rw [scaled,deviations]; dsimp only [floorV]; field_simp; ring
  refine ⟨mean,scaled,gap,?_⟩
  rw [gap,add_eq_left,mul_eq_zero,sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)]
  simp [mp.ne',sub_eq_zero]

end BooleanCube
