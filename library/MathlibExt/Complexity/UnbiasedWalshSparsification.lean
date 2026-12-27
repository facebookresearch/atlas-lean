/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real
open scoped BigOperators

/-- **Capping inclusion probabilities at one minimizes unbiased Walsh sparsification error.**
For nonzero coefficients in a finite band, a positive budget below its size determines a
threshold $t$ with $\sum_S\min(1,|c_S|/t)$ equal to the budget. Independent selection at
those probabilities, rescaling a retained coefficient by its inverse probability, attains
the least expected squared coefficient error of any unbiased finite random table obeying
the expected support budget. By Parseval this is the mean-square error of the Walsh score.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.16, p. 87, asks for deterministic concentration of the
spectrum from its one-norm. The variance-minimizing random unbiased Walsh approximation under an
expected support budget, its capped inclusion probabilities and optimality certificate are
proved here; they do not constitute the exercise's deterministic truncation bound. -/
theorem unbiased_walsh_sparsification {n : ℕ} (B : Finset (Finset (Fin n))) (c : B → ℝ)
    (nz : ∀ i, c i ≠ 0) (b : ℝ) (hb : 0 < b) (small : b < B.card) :
    ∃ t : ℝ,0<t ∧
      let p := fun i => min 1 (|c i|/t)
      let μ := fun x : B → Bool => ∏ i,if x i then p i else 1-p i
      let g := fun (x : B → Bool) i => if x i then c i/p i else 0
      (∑ i,p i)=b ∧ (∀ x,0≤μ x) ∧ (∑ x,μ x)=1 ∧ (∀ i,(∑ x,μ x*g x i)=c i) ∧
      (∑ x,μ x*((univ.filter (fun i => g x i≠0)).card:ℝ))=b ∧
      ∀ {J : Type} [Fintype J] (q : J → ℝ) (u : J → B → ℝ),
        (∀ j,0≤q j) → (∑ j,q j)=1 → (∀ i,(∑ j,q j*u j i)=c i) →
        (∑ j,q j*((univ.filter (fun i => u j i≠0)).card:ℝ))≤b →
        (∑ x,μ x*(∑ i,(g x i-c i)^2))≤∑ j,q j*(∑ i,(u j i-c i)^2) := by
  classical
  have npos : 0<B.card := by exact_mod_cast hb.trans small
  obtain ⟨j,hj⟩ := card_pos.mp npos
  have nonempty : Nonempty B := ⟨⟨j,hj⟩⟩
  obtain ⟨i,_,mi⟩ := exists_min_image univ (fun i => |c i|) univ_nonempty
  let l := |c i|; let U := (∑ j,|c j|)/b+l
  have lp : 0<l := abs_pos.mpr (nz _)
  have sumpos : 0≤∑ j,|c j| := sum_nonneg fun _ _ => abs_nonneg _
  have lu : l≤U := le_add_of_nonneg_left (div_nonneg sumpos hb.le)
  have up := lp.trans_le lu
  let F := fun t : ℝ => ∑ j,min 1 (|c j|/t)
  have low : F l=B.card := by
    dsimp only [F]; simp_rw [min_eq_left ((one_le_div lp).mpr (mi _ (mem_univ _)))]; simp
  have high : F U≤b := by
    calc
      F U ≤ ∑ j,|c j|/U := sum_le_sum (fun j _ => min_le_right 1 (|c j|/U))
      _ ≤ b := by
        rw [←sum_div,div_le_iff₀ up]
        dsimp only [U]; rw [mul_add,mul_comm b (_/b),div_mul_cancel₀ _ hb.ne']
        linarith only [mul_pos hb lp]
  have cont : ContinuousOn F (Set.Icc l U) := by
    apply continuousOn_finsetSum; intro j _
    exact ContinuousOn.inf continuousOn_const (continuousOn_const.div continuousOn_id
      (fun x hx => (lp.trans_le hx.1).ne'))
  obtain ⟨t,ht,mass⟩ := intermediate_value_Icc' lu cont
    (show b∈Set.Icc (F U) (F l) from ⟨high,low ▸ small.le⟩)
  have tp := lp.trans_le ht.1; refine ⟨t,tp,?_⟩; intro p μ g
  have pp i : 0<p i := lt_min one_pos (div_pos (abs_pos.mpr (nz i)) tp)
  have p1 i : p i≤1 := min_le_left ..
  let W := fun i (s : Bool) => if s then p i else 1-p i
  have norm i : (∑ s,W i s)=1 := by simp [W]
  have exp (H : B → Bool → ℝ) : (∑ x : B → Bool,μ x*∏ j,H j (x j))=∏ j,(∑ s,W j s*H j s) := by
    dsimp only [μ,W]
    simp_rw [←prod_mul_distrib,←Fintype.prod_sum (fun i s => (if s then p i else 1-p i)*H i s)]
  have single i (h : Bool → ℝ) : (∑ x,μ x*h (x i))=p i*h true+(1-p i)*h false := by
    let H := fun j s => if j=i then h s else 1
    have e := exp H; have a (x : B → Bool) : (∏ j,H j (x j))=h (x i) := by simp [H]
    have d j : (∑ s,W j s*H j s)=if j=i then p j*h true+(1-p j)*h false else 1 := by
      by_cases l : j=i <;> simp [H,W,l]
    simp_rw [a,d] at e; simpa using e
  have μp x : 0≤μ x := prod_nonneg fun j _ => by
    split_ifs <;> first | exact (pp _).le | exact sub_nonneg.mpr (p1 _)
  have μ1 : (∑ x,μ x)=1 := by
    dsimp only [μ]; change (∑ x : B → Bool,∏ j,W j (x j))=1
    rw [←Fintype.prod_sum W]; simp_rw [norm]; simp
  have m i : (∑ x,μ x*g x i)=c i := by
    rw [single i (fun s => if s then c i/p i else 0)]; simp; field_simp [(pp i).ne']
  let cost := fun (i : B) (v : ℝ) => if v=0 then (0:ℝ) else 1
  have count (v : B → ℝ) : ((univ.filter (fun i => v i≠0)).card:ℝ)=∑ i,cost i (v i) := by
    have e i : cost i (v i)=(if v i≠0 then 1 else 0) := by dsimp [cost]; split_ifs <;> simp_all
    simp_rw [e]; rw [←sum_filter]; simp
  have prob i : (∑ x,μ x*cost i (g x i))=p i := by
    rw [single i (fun s => cost i (if s then c i/p i else 0))]
    simp [cost,div_ne_zero (nz i) (pp i).ne']
  have budget : (∑ x,μ x*((univ.filter (fun i => g x i≠0)).card:ℝ))=b := by
    simp_rw [count,mul_sum]; rw [sum_comm]; simp_rw [prob]; exact mass
  refine ⟨mass,μp,μ1,m,budget,?_⟩; intro J _ q u qp q1 ub lim
  let z := fun i => c i/p i
  have term i (v : ℝ) : 0 ≤ (v-z i)^2+t^2*cost i v-t^2 := by
    by_cases eq : v=0
    · subst v; simp only [cost,ite_true,zero_sub,even_two.neg_pow,mul_zero,add_zero]
      have le : t≤|z i| := by
        dsimp only [z]; rw [abs_div,abs_of_pos (pp i),le_div_iff₀ (pp i)]
        exact (mul_le_mul_of_nonneg_left (min_le_right 1 (|c i|/t)) tp.le).trans_eq (by field_simp)
      nlinarith only [le,sq_abs (z i),mul_nonneg (sub_nonneg.mpr le) (by positivity : 0≤|z i|+t)]
    · simp [cost,eq,sq_nonneg]
  let penalty := fun i (v : ℝ) => (v-z i)^2+t^2*cost i v-t^2
  have flat i : (∑ x,μ x*penalty i (g x i))=0 := by
    rw [single i (fun s => penalty i (if s then z i else 0))]
    have zn : z i≠0 := div_ne_zero (nz i) (pp i).ne'
    suffices (1-p i)*((z i)^2-t^2)=0 by simpa [penalty,cost,zn] using this
    by_cases cap : 1≤|c i|/t
    · have id : p i=1 := min_eq_left cap; simp [id]
    · have id : p i=|c i|/t := min_eq_right (le_of_lt (lt_of_not_ge cap))
      have eq : (z i)^2=t^2 := by
        dsimp only [z]; rw [id,div_div_eq_mul_div,div_pow,sq_abs]; field_simp [nz i]
      simp [eq]
  have decomp {I : Type} [Fintype I] (m : I → ℝ) (v : I → B → ℝ) (u1 : (∑ x,m x)=1)
      (um : ∀ i,(∑ x,m x*v x i)=c i) :
      (∑ x,m x*(∑ i,penalty i (v x i)))=(∑ x,m x*(∑ i,(v x i-c i)^2))+
        t^2*(∑ x,m x*((univ.filter (fun i => v x i≠0)).card:ℝ))+
        (∑ i,((z i)^2-(c i)^2+2*(c i-z i)*c i-t^2)) := by
    have id x i : m x*penalty i (v x i)=m x*(v x i-c i)^2+t^2*(m x*cost i (v x i))+
        m x*((z i)^2-(c i)^2-t^2)+(2*(c i-z i))*(m x*v x i) := by dsimp [penalty]; ring
    simp_rw [count,mul_sum,id,sum_add_distrib]
    rw [sum_comm (f := fun x i => m x*((z i)^2-(c i)^2-t^2)),
      sum_comm (f := fun x i => (2*(c i-z i))*(m x*v x i))]
    simp_rw [←sum_mul,←mul_sum,u1,one_mul,um]
    simp only [sum_sub_distrib,sum_add_distrib]; ring
  have score : (∑ x,μ x*(∑ i,penalty i (g x i)))=0 := by
    simp_rw [mul_sum]; rw [sum_comm]; simp_rw [flat]; simp
  have other : 0≤∑ j,q j*(∑ i,penalty i (u j i)) :=
    sum_nonneg fun j _ => mul_nonneg (qp _) (sum_nonneg fun i _ => term i _)
  have v := decomp μ g μ1 m; have s := decomp q u q1 ub; rw [score,budget] at v
  linarith only [v,s,other,mul_le_mul_of_nonneg_left lim (sq_nonneg t)]

end BooleanCube
