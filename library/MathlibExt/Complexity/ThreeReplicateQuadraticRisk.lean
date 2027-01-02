/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Uniform minimum variance for a quadratic estimator from three independent replicates.**
The readings share mean $m$ and have positive noise variances $v_i$. Assign real
coefficient $x_i$ to the product of the two readings other than $i$, with coefficients
summing to one so that the estimate is unbiased for $m^2$. Its variance criterion is
$Q(x)+m^2 L(x)$, where $Q=\sum_i v_0v_1v_2 x_i^2/v_i$ and
$L=\sum_i v_i(1-x_i)^2$. A single choice minimizes this criterion at *every* signal
level exactly when all three variances are equal. In that case each pair gets one
third. Otherwise the unique minimum at zero and the unique minimum of the leading
large-signal coefficient differ; allowing signed coefficients cannot reconcile them.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, relates variance to the squared difference of
independent copies. The uniform-optimality obstruction for quadratic estimation from three
heteroskedastic replicates is proved here. -/
theorem three_replicate_quadratic_risk (v : Fin 3 → ℝ) (pv : ∀ i, 0 < v i) :
    let T := ∑ i,v i
    let H := ∑ i,1/v i
    let B := ∏ i,v i
    let Q := fun x : Fin 3 → ℝ => ∑ i,(B/v i)*(x i)^2
    let L := fun x : Fin 3 → ℝ => ∑ i,v i*(1-x i)^2
    let X := fun i => v i/T; let Y := fun i => 1-2/(H*v i)
    let ok := fun x : Fin 3 → ℝ => (∑ i,x i)=1
    let best := fun x => ok x ∧ ∀ (m : ℝ) y,ok y → Q x+m^2*L x≤Q y+m^2*L y
    ok X ∧ ok Y ∧ (∀ x,ok x → (Q x-Q X=∑ i,(B/v i)*(x i-X i)^2) ∧
      (L x-L Y=∑ i,v i*(x i-Y i)^2)) ∧
      ((∃ x,best x) ↔ v 0=v 1 ∧ v 1=v 2) ∧ ∀ x,best x → ∀ i,x i=1/3 := by
  intro T H B Q L X Y ok best
  have pt : 0<T := sum_pos (fun i _ => pv _) univ_nonempty
  have ph : 0<H := sum_pos (fun i _ => one_div_pos.mpr (pv _)) univ_nonempty
  have pb : 0<B := prod_pos (fun i _ => pv _)
  have px : ok X := by dsimp only [ok,X]; rw [←sum_div]; exact div_self pt.ne'
  have py : ok Y := by
    have e i : 2/(H*v i)=(2/H)*(1/v i) := by ring_nf
    dsimp only [ok,Y]; simp_rw [sum_sub_distrib,e,←mul_sum]; change (∑ _i : Fin 3,(1:ℝ))-(2/H)*H=1
    rw [div_mul_cancel₀ _ ph.ne']; norm_num
  have gaps x (h : ok x) : (Q x-Q X=∑ i,(B/v i)*(x i-X i)^2) ∧
      L x-L Y=∑ i,v i*(x i-Y i)^2 := by
    have sx : (∑ i,(x i-X i))=0 := by rw [sum_sub_distrib,h,px,sub_self]
    have sy : (∑ i,(x i-Y i))=0 := by rw [sum_sub_distrib,h,py,sub_self]
    have dot i : (B/v i)*X i=B/T := by dsimp only [X]; field_simp [(pv i).ne',pt.ne']
    have dy i : v i*(1-Y i)=2/H := by dsimp only [Y]; field_simp [(pv i).ne',ph.ne']; ring
    have a i : (B/v i)*(x i)^2-(B/v i)*(X i)^2=
        (B/v i)*(x i-X i)^2+(2*B/T)*(x i-X i) := by linear_combination 2*(x i-X i)*(dot i)
    have b i : v i*(1-x i)^2-v i*(1-Y i)^2=
        v i*(x i-Y i)^2+(-2*(2/H))*(x i-Y i) := by linear_combination -2*(x i-Y i)*(dy i)
    constructor
    · dsimp only [Q]; rw [←sum_sub_distrib]
      simp_rw [a,sum_add_distrib,←mul_sum,sx,mul_zero,add_zero]
    · dsimp only [L]; rw [←sum_sub_distrib]
      simp_rw [b,sum_add_distrib,←mul_sum,sy,mul_zero,add_zero]
  have z (a : Fin 3 → ℝ) (pa : ∀ i,0<a i) (x y : Fin 3 → ℝ) :
      (∑ i,a i*(x i-y i)^2)=0 ↔ x=y := by
    constructor
    · intro e; funext i; have eq := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (pa i).le
        (sq_nonneg (x i-y i)))).mp e i (mem_univ i)
      have zero := (mul_eq_zero.mp eq).resolve_left (pa i).ne'
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp zero)
    · rintro rfl; simp
  have forced x (h : best x) : x=X ∧ x=Y := by
    obtain ⟨e,f⟩ := gaps x h.1
    have a := h.2 0 X px; simp only [zero_pow (by decide : 2≠0),zero_mul,add_zero] at a
    have nn := sum_nonneg (s := univ)
      (fun i _ => mul_nonneg (div_pos pb (pv i)).le (sq_nonneg (x i-X i)))
    have xx := (z _ (fun i => div_pos pb (pv i)) x X).mp (by linarith only [e,a,nn])
    refine ⟨xx, (z _ pv x Y).mp ?_⟩
    have non := sum_nonneg (s := univ) (fun i _ => mul_nonneg (pv i).le (sq_nonneg (x i-Y i)))
    by_contra! ne; have d : 0<L x-L Y := f ▸ non.lt_of_ne (Ne.symm ne)
    let m := 1+|(Q Y-Q x)/(L x-L Y)|
    let u := (Q Y-Q x)/(L x-L Y)
    have big : u<m^2 := by
      change u<(1+|u|)^2; nlinarith only [abs_nonneg u,le_abs_self u,sq_nonneg |u|]
    linarith only [(div_lt_iff₀ d).mp big,h.2 m Y py]
  have equal (e : X=Y) : v 0=v 1 ∧ v 1=v 2 := by
    have const i : v i*(T-v i)=2*T/H := by
      have eq := congrFun e i; dsimp only [X,Y] at eq
      field_simp [pt.ne',ph.ne',(pv i).ne'] at eq ⊢; linarith only [eq]
    have sum : T=v 0+v 1+v 2 := by simp [T,Fin.sum_univ_succ,add_assoc]
    have fac i j : (v i-v j)*(T-v i-v j)=0 := by nlinarith only [const i,const j]
    have a := fac 0 1; have b := fac 1 2
    rw [show T-v 0-v 1=v 2 by linarith only [sum]] at a
    rw [show T-v 1-v 2=v 0 by linarith only [sum]] at b
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (pv _).ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_right (pv _).ne')⟩
  have flat (e : v 0=v 1 ∧ v 1=v 2) : (∀ i,X i=1/3) ∧ X=Y := by
    have v0 (i : Fin 3) : v i=v 2 := by fin_cases i <;> simp [e.1,e.2]
    have tt : T=3*v 2 := by dsimp only [T]; simp_rw [v0]; simp
    have hh : H=3/v 2 := by dsimp only [H]; simp_rw [v0]; simp; ring
    have xs i : X i=1/3 := by dsimp only [X]; rw [tt,v0 i]; field_simp [(pv 2).ne']
    refine ⟨xs,funext fun i => ?_⟩; rw [xs]; dsimp only [Y]; rw [hh,v0 i]
    field_simp [(pv 2).ne']; ring
  refine ⟨px,py,gaps,⟨fun ⟨x,h⟩ => equal ((forced x h).1.symm.trans (forced x h).2),fun e => ?_⟩,?_⟩
  · obtain ⟨_,eq⟩ := flat e; refine ⟨X,px,fun m y hy => ?_⟩
    obtain ⟨a,b⟩ := gaps y hy; rw [←eq] at b
    have g := sum_nonneg (s := univ)
      (fun i _ => mul_nonneg (div_pos pb (pv i)).le (sq_nonneg (y i-X i)))
    have l := sum_nonneg (s := univ) (fun i _ => mul_nonneg (pv i).le (sq_nonneg (y i-X i)))
    nlinarith only [a,b,g,mul_nonneg (sq_nonneg m) (b ▸ l)]
  · intro x hx i; obtain ⟨xx,xy⟩ := forced x hx; rw [xx]
    exact (flat (equal (xx.symm.trans xy))).1 _

end MathlibExt.Probability
