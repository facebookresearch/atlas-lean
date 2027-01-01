/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Lost current directions at sparse walk junctions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents walks using directed transitions. The
absolute-current observation, trivalent rigidity and its four-port obstruction are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CubicPortCurrentOrientation
open Finset

/-- **Kirchhoff balance for a signed current on the ports at a junction.** A fixed
orientation supplies a nonzero incidence coefficient on each active port, normally
plus or minus one. A stationary walk has zero total signed net current there. The
same edge label appearing at two junctions carries the same oriented current.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan represents random walks using transition
probabilities. This signed-current balance and the direction-erasing measurement model are
defined here. -/
def balanced {V E : Type*} (ports : V → Finset E) (inc : V → E → ℝ) (f : E → ℝ) :=
  ∀ v,(∑ i∈ports v,inc v i*f i)=0

/-- **Absolute currents fix orientation up to simultaneous reversal on connected active ports.**
Assume the original current is balanced and every port's incidence coefficient is nonzero.
Only nonzero currents are counted as active.
If at most three such ports meet at any junction, a balanced rival with equal magnitudes must
keep or reverse together every two active edges at the same junction. This characterizes all
rivals: the sign is free between components, but propagates along every chain of junctions
meeting via active edges. Degree four can fail: four parallel edges between two vertices have two
balanced full-support unit currents not related by a common sign.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes movement on directed edges. The
sparse-junction inverse from unoriented current magnitudes and the four-port obstruction are
derived here. -/
theorem classify {V E : Type*} (ports : V → Finset E) (inc : V → E → ℝ)
    (f g : E → ℝ) (live : ∀ v, ∀ i ∈ ports v, inc v i ≠ 0) (base : balanced ports inc f)
    (limit : ∀ v, ((ports v).filter (fun i ↦ f i ≠ 0)).card ≤ 3) :
    ((balanced ports inc g ∧ ∀ i,|g i|=|f i|) ↔ ∃ s : E → ℝ,
      (∀ i,s i=1 ∨ s i= -1) ∧ (∀ i,g i=s i*f i) ∧
      ∀ v,∀ i∈ports v,∀ j∈ports v,f i≠0 → f j≠0 → s i=s j) ∧
      (let a : Fin 4 → ℝ := ![1,1,-1,-1]; let b : Fin 4 → ℝ := ![1,-1,1,-1]
       let w := fun (v : Bool) (_ : Fin 4) ↦ if v then (1:ℝ) else -1
       balanced (fun _ ↦ univ) w a ∧ balanced (fun _ ↦ univ) w b ∧
         (∀ i,|a i|=|b i|) ∧ b≠a ∧ b≠ -a) := by
  classical
  constructor
  · constructor
    · rintro ⟨other,mag⟩; let s := fun i ↦ if g i=f i then (1:ℝ) else -1
      have signs i : s i=1 ∨ s i= -1 := by dsimp [s]; split <;> simp
      have val i : g i=s i*f i := by
        rcases abs_eq_abs.mp (mag i) with e|e
        · simp [s,e]
        · by_cases h : g i=f i <;> simp [s,h,e]
      refine ⟨s,signs,val,?_⟩; intro v i hi j hj fi fj
      let U := (ports v).filter (fun i ↦ f i≠0)
      let F := U.filter (fun i ↦ s i=1); let G := U\F; let x := fun i ↦ inc v i*f i
      have sums (z : E → ℝ) (cond : ∀ i,f i=0 → z i=0) : (∑ i∈U,z i)=∑ i∈ports v,z i := by
        dsimp [U]; rw [sum_filter]; apply sum_congr rfl; intro i _; split <;> simp_all
      have cut := sum_sdiff (f:=x) (filter_subset (s:=U) (fun i ↦ s i=1))
      change (∑ i∈G,x i)+(∑ i∈F,x i)=∑ i∈U,x i at cut
      rw [sums x (by intro i e; simp [x,e]),base v] at cut
      let y := fun i ↦ inc v i*g i
      have low i (h : i∈G) : y i= -x i := by
        obtain ⟨u,no⟩ := mem_sdiff.mp h
        have ne : s i≠1 := fun eq ↦ no (mem_filter.mpr ⟨u,eq⟩)
        simp [y,x,val i,(signs i).resolve_left ne]
      have high i (h : i∈F) : y i=x i := by
        simp only [y,x,val i,(mem_filter.mp h).2,one_mul]
      have sep := sum_sdiff (f:=y) (filter_subset (s:=U) (fun i ↦ s i=1))
      change (∑ i∈G,y i)+(∑ i∈F,y i)=∑ i∈U,y i at sep
      rw [sums y (by intro i h; simp [y,val i,h]),other v,sum_congr rfl low,sum_neg_distrib,
        sum_congr rfl high] at sep
      have two (T : Finset E) (sub : T⊆U) (sum : (∑ t∈T,x t)=0) a (ha : a∈T) : 2≤T.card := by
        by_contra! small; have only : ∀ t∈T,t=a := fun t ht ↦ card_le_one.mp (by omega) _ ht _ ha
        have eq := sum_eq_single_of_mem a ha
          (fun t ht ne ↦ (ne (only t ht)).elim : ∀ t∈T,t≠a → x t=0)
        rw [eq] at sum; have h := mem_filter.mp (sub ha); exact mul_ne_zero (live v a h.1) h.2 sum
      have no u w (hu : u∈F) (hw : w∈G) : False := by
        have p := two F (filter_subset ..) (by linarith only [cut,sep]) u hu
        have q := two G sdiff_subset (by linarith only [cut,sep]) w hw
        have c := card_sdiff_add_card_eq_card (filter_subset (s:=U) (fun i ↦ s i=1))
        change G.card+F.card=U.card at c; have cap : U.card≤3 := limit v; omega
      have ui : i∈U := mem_filter.mpr ⟨hi,fi⟩; have uj : j∈U := mem_filter.mpr ⟨hj,fj⟩
      by_cases p : i∈F <;> by_cases q : j∈F
      · exact (mem_filter.mp p).2.trans (mem_filter.mp q).2.symm
      · exact (no i j p (mem_sdiff.mpr ⟨uj,q⟩)).elim
      · exact (no j i q (mem_sdiff.mpr ⟨ui,p⟩)).elim
      · have k := (signs i).resolve_left (fun e ↦ p (mem_filter.mpr ⟨ui,e⟩))
        exact k.trans ((signs j).resolve_left (fun e ↦ q (mem_filter.mpr ⟨uj,e⟩))).symm
    · rintro ⟨s,sg,val,constant⟩; constructor
      · intro v; by_cases ex : ∃ i∈ports v,f i≠0
        · obtain ⟨j,hj,nz⟩ := ex
          have eq i (h : i∈ports v) : inc v i*g i=s j*(inc v i*f i) := by
            rw [val]; by_cases z : f i=0
            · simp [z]
            · rw [constant v i h j hj z nz]; ring
          rw [sum_congr rfl eq,←mul_sum,base v,mul_zero]
        · apply sum_eq_zero; intro i hi; have z : f i=0 := by by_contra ne; exact ex ⟨i,hi,ne⟩
          simp [val i,z]
      · intro i; rw [val]; rcases sg i with e|e <;> simp [e]
  · intro a b w; refine ⟨?_,?_,?_,?_,?_⟩
    · intro v; cases v <;> norm_num [w,a,Fin.sum_univ_succ]
    · intro v; cases v <;> norm_num [w,b,Fin.sum_univ_succ]
    · intro i; fin_cases i <;> norm_num [a,b]
    · intro h; have e := congrFun h 1; norm_num [a,b] at e
    · intro h; have e := congrFun h 0; norm_num [a,b] at e

end MathlibExt.Probability.CubicPortCurrentOrientation
