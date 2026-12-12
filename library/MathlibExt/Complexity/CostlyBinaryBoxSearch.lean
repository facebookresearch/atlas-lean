/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private def weight {I : Type*} [DecidableEq I] (p : I → ℝ) (U : Finset I) (S : Finset I) :=
  ∏ i∈U, if i∈S then p i else 1-p i

private def Ebox {I : Type*} [DecidableEq I] (p : I → ℝ) (U : Finset I) (f : Finset I → ℝ) :=
  ∑ S∈U.powerset,weight p U S*f S

private lemma splitBox {I : Type*} [DecidableEq I] (p : I → ℝ) {U : Finset I} {i : I}
    (h : i ∉ U) (f : Finset I → ℝ) : Ebox p (insert i U) f=
      (1-p i)*Ebox p U f+p i*Ebox p U (fun S => f (insert i S)) := by
  dsimp only [Ebox]; rw [sum_powerset_insert h,mul_sum,mul_sum]; congr 1
  · apply sum_congr rfl; intro S hs; have n : i∉S := fun v => h (mem_powerset.mp hs v)
    simp [weight,prod_insert,h,n,mul_assoc]
  · apply sum_congr rfl; intro S _; rw [show weight p (insert i U) (insert i S)=p i*weight p U S by
      dsimp only [weight]; rw [prod_insert h]; simp only [mem_insert_self,ite_true]; congr 1
      apply prod_congr rfl; intro j hj; simp [ne_of_mem_of_not_mem hj h]]; ring

/-- **Capped prizes give the value and an optimal inspection order for binary boxes.**
Box $i$ pays $b_i$ on success with probability $p_i>0$ and zero otherwise, independently.
Opening it costs $0<c_i<p_i b_i$. The incumbent is nonnegative and can be kept. On every
finite remaining set the optimal net value is the expected maximum of the incumbent and the
successful prizes capped at $r_i=b_i-c_i/p_i$. Stop if all reservation levels are at or
below the incumbent; otherwise a box of highest reservation level is an optimal next
inspection. The capped-prize value uniquely solves the stopping and inspection equations.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, uses independent coordinates in a finite product
law. The reservation order and optimal value with separate one-use inspections are proved here. -/
theorem costly_binary_box_search {I : Type*} [DecidableEq I] (p b c : I → ℝ)
    (prob : ∀ i, p i ∈ Set.Ioc (0 : ℝ) 1) (cost : ∀ i, 0 < c i) (gain : ∀ i, c i < p i * b i) :
    let r := fun i => b i-c i/p i
    let peak := fun (S : Finset I) (x : ℝ) => (insert x (S.image r)).max' (insert_nonempty ..)
    let V := fun U x => ∑ S∈U.powerset,(∏ i∈U,if i∈S then p i else 1-p i)*peak S x
    let more := fun (v : Finset I → ℝ → ℝ) (U : Finset I) x i =>
      (1-p i)*v (U.erase i) x+p i*v (U.erase i) (max x (b i))-c i
    let dp := fun v => ∀ (U : Finset I) x,0≤x →
      IsGreatest (insert x (more v U x '' (U:Set I))) (v U x)
    (∀ i,0<r i) ∧ dp V ∧ (∀ v,dp v → ∀ U x,0≤x → v U x=V U x) ∧ ∀ U x,0≤x →
      ((∀ i∈U,r i≤x) → V U x=x) ∧ ∀ i∈U,(∀ j∈U,r j≤r i) → x≤r i → more V U x i=V U x := by
  classical
  intro r peak V more dp
  have cap i : r i≤b i := sub_le_self _ (div_nonneg (cost i).le (prob i).1.le)
  have diff i : p i*(b i-r i)=c i := by
    dsimp only [r]; rw [sub_sub_cancel]; field_simp [(prob i).1.ne']
  have char S x z : peak S x≤z ↔ x≤z ∧ ∀ i∈S,r i≤z := by simp [peak,max'_le_iff]
  have px S x : x≤peak S x := ((char S x _).mp le_rfl).1
  have py S x i (h : i∈S) : r i≤peak S x := ((char S x _).mp le_rfl).2 i h
  have add S x i : peak (insert i S) x=max (r i) (peak S x) := by
    apply le_antisymm
    · apply (char ..).mpr; refine ⟨(px S x).trans (le_max_right ..),?_⟩
      intro j hj; rcases mem_insert.mp hj with rfl|h
      · exact le_max_left ..
      · exact (py S x j h).trans (le_max_right ..)
    · apply max_le (py _ _ i (mem_insert_self ..)); apply (char ..).mpr
      exact ⟨px ..,fun j h => py _ _ j (mem_insert_of_mem h)⟩
  have join S x a : peak S (max x a)=max a (peak S x) := by
    apply le_antisymm
    · exact (char ..).mpr ⟨max_le ((px S x).trans (le_max_right ..)) (le_max_left ..),
        fun i h => (py S x i h).trans (le_max_right ..)⟩
    · exact max_le ((le_max_right x a).trans (px ..)) ((char ..).mpr
        ⟨(le_max_left x a).trans (px ..),fun i h => py _ _ i h⟩)
  have mass U : Ebox p U (fun _ => 1)=1 := by
    induction U using Finset.induction with
    | empty => simp [Ebox,weight]
    | insert i U h ih => rw [splitBox p h,ih]; ring
  have const U (a : ℝ) : Ebox p U (fun _ => a)=a := by
    have h := mass U; dsimp only [Ebox] at h ⊢; simp only [mul_one] at h; rw [←sum_mul,h,one_mul]
  have mono U (f g : Finset I → ℝ) (h : ∀ S⊆U,f S≤g S) : Ebox p U f≤Ebox p U g :=
    sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (prod_nonneg
      (fun j _ => by split_ifs <;> first | exact (prob j).1.le | exact sub_nonneg.mpr (prob j).2))
  have stop U x : x≤V U x := (const U x).symm.le.trans
    (mono U _ (fun S => peak S x) (fun S _ => px S x))
  have done U x (h : ∀ i∈U,r i≤x) : V U x=x := le_antisymm
    ((mono U _ _ (fun S sub => (char S x x).mpr
    ⟨le_rfl,fun i hi => h i (sub hi)⟩)).trans_eq (const U x)) (stop U x)
  have gap U x i (h : i∈U) :
      V U x-more V U x i=Ebox p (U.erase i)
        (fun S => c i-p i*(max (b i) (peak S x)-max (r i) (peak S x))) := by
    let A := U.erase i; have ins : insert i A=U := insert_erase h
    have e := splitBox p (notMem_erase i U) (fun S => peak S x); rw [insert_erase h] at e
    change V U x=_ at e; rw [e]; dsimp only [more,V]; simp_rw [add,join]
    dsimp only [Ebox,weight]; have m := mass (U.erase i); dsimp only [Ebox,weight] at m
    simp only [mul_one] at m
    have term S : weight p (U.erase i) S*(c i-p i*(max (b i) (peak S x)-max (r i) (peak S x)))=
        weight p (U.erase i) S*c i-p i*(weight p (U.erase i) S*max (b i) (peak S x))+
        p i*(weight p (U.erase i) S*max (r i) (peak S x)) := by ring
    dsimp only [weight] at term
    simp_rw [term,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,m]; ring
  have lower U x i (h : i∈U) : more V U x i≤V U x := by
    apply sub_nonneg.mp; rw [gap U x i h,←const (U.erase i) 0]; apply mono
    intro S _; have e := diff i; rcases le_total (peak S x) (r i) with l|l
    · rw [max_eq_left l,max_eq_left (l.trans (cap i))]; linarith only [e]
    · rw [max_eq_right l]; rcases le_total (peak S x) (b i) with q|q
      · rw [max_eq_left q]; nlinarith only [e,mul_nonneg (prob i).1.le (sub_nonneg.mpr l)]
      · rw [max_eq_right q,sub_self,mul_zero,sub_zero]; exact (cost i).le
  have attain U x i (h : i∈U) (best : ∀ j∈U,r j≤r i) (atx : x≤r i) : more V U x i=V U x := by
    apply Eq.symm; apply sub_eq_zero.mp; rw [gap U x i h,←const (U.erase i) 0]; apply sum_congr rfl
    intro S hs; have l := (char S x (r i)).mpr
      ⟨atx,fun j hj => best j (mem_of_mem_erase (mem_powerset.mp hs hj))⟩
    dsimp only; rw [max_eq_left l,max_eq_left (l.trans (cap i)),diff,sub_self]
  have bell : dp V := by
    intro U x _; constructor
    · by_cases all : ∀ i∈U,r i≤x
      · exact Set.mem_insert_iff.mpr (Or.inl (done U x all))
      · push Not at all; obtain ⟨j,hj,above⟩ := all
        obtain ⟨i,hi,best⟩ := exists_max_image U r ⟨j,hj⟩
        exact Set.mem_insert_iff.mpr (Or.inr ⟨i,hi,attain U x i hi best
          (above.le.trans (best j hj))⟩)
    · intro y h; rcases Set.mem_insert_iff.mp h with rfl|⟨i,hi,rfl⟩
      · exact stop ..
      · exact lower _ _ _ hi
  refine ⟨fun i => sub_pos.mpr ((div_lt_iff₀ (prob i).1).mpr (by linarith only [gain i])),
    bell,?_,fun U x _ => ⟨done U x,attain U x⟩⟩; intro v hv U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro x nx; have e : ∀ i∈U,more v U x i=more V U x i := by
      intro i hi; dsimp only [more]; rw [ih _ (erase_ssubset hi) x nx,
        ih _ (erase_ssubset hi) _ (nx.trans (le_max_left ..))]
    have eq : more v U x '' (U:Set I)=more V U x '' (U:Set I) := Set.image_congr e
    have h := hv U x nx; rw [eq] at h; exact h.unique (bell U x nx)

end MathlibExt.Probability
