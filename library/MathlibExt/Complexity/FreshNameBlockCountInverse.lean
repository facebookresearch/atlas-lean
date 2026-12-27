/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem groupCount {I G : Type*} [Fintype I] [Fintype G] [DecidableEq G]
    (f : I → G) (p : I → ℝ) (live : ∀ j, 0 < ∑ i : I, if f i = j then p i else 0) :
    let s := fun j => ∑ i : I,if f i=j then p i else 0
    (∑ i : I,p i/s (f i))=(Fintype.card G : ℝ) := by
  classical
  intro s
  calc
    _ = ∑ i : I,∑ j : G,if f i=j then p i/s j else 0 := by simp
    _ = ∑ j : G,(∑ i : I,if f i=j then p i else 0)/s j := by
      rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_div]; apply sum_congr rfl
      intro i _; split <;> simp_all
    _ = _ := by simp only [show ∀ j,(∑ i : I,if f i=j then p i else 0)/s j=1 from
                  fun j => div_self (live j).ne',sum_const,card_univ,nsmul_eq_mul,mul_one]

/-- **A known block count calibrates two lost pass rates for same-block fresh-name inspections.**
Draw a positive named law on a finite nonempty roster with a hidden partition. Accept a
proposed name if an independent draw belongs to its block but is not that name. A second
arm makes two independent checks on the same proposed name and requires both to pass;
the checks may match each other. Observe only the normalized proposed-name histogram in
each arm. Both fits use the same known number of nonempty blocks, and every name has
positive other-name mass within its block. The two histograms identify every named source
mass and the total mass of the block containing each name. Conversely these data suffice:
rearrangements preserving each name's block total cannot be detected. If the block count
is unknown, even a nonuniform source with no singleton blocks can permit two distinct sets
of block totals and the same two histograms. No joint table of named checks is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The block-count removal of two unknown pass normalizers is derived here. -/
theorem fresh_name_block_count_inverse {I G : Type*} [Fintype I] [Nonempty I]
    [Finite G] [DecidableEq G]
    (f F : I → G) (p P : I → ℝ) (unit : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1)
    (pos : ∀ i, 0 < p i ∧ 0 < P i)
    (live : ∀ j, 0 < ∑ i : I, (if f i = j then p i else 0))
    (Live : ∀ j, 0 < ∑ i : I, (if F i = j then P i else 0)) :
    let block := fun (f : I → G) (p : I → ℝ) j => ∑ i,if f i=j then p i else 0
    let a := fun i => block f p (f i)-p i; let A := fun i => block F P (F i)-P i
    (∀ i,0<a i ∧ 0<A i) →
      ((∃ u>0,∀ i,P i*A i=u*(p i*a i)) ∧ (∃ v>0,∀ i,P i*(A i)^2=v*(p i*(a i)^2)) ↔
        p=P ∧ ∀ i,block f p (f i)=block F P (F i)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro block a A nz; constructor
  · rintro ⟨⟨u,pu,l⟩,v,pv,m⟩
    have recover i : P i*v=u^2*p i := by
      apply mul_right_cancel₀ (mul_pos (pos i).1 (sq_pos_of_pos (nz i).1)).ne'
      linear_combination -P i*(m i)+(P i*A i+u*(p i*a i))*(l i)
    have sum := sum_congr (s₁:=univ) rfl fun i _ => recover i
    rw [←sum_mul,←mul_sum,unit.1,unit.2,one_mul,mul_one] at sum
    have pp : P=p := funext fun i => mul_right_cancel₀ pv.ne' (by
      have z := recover i; rw [←sum,mul_comm v] at z; exact z)
    subst P; have scale i : A i=u*a i := by
      apply mul_left_cancel₀ (pos i).1.ne'; linear_combination l i
    have small (b B : I → ℝ) (ps : ∀ i,0<b i) (pg : ∀ i,0<B i) (s : ∀ i,b i<B i)
        (same : (∑ i,p i/b i)=∑ i,p i/B i) : False := by
      have diff := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun i _ =>
        div_lt_div_of_pos_left (pos i).1 (ps i) (s i)); exact diff.ne same.symm
    have count := (groupCount f p live).trans (groupCount F p Live).symm
    have order i : block F p (F i)-block f p (f i)=(u-1)*a i := by
      have eq := scale i; dsimp only [A,a] at eq ⊢; linear_combination eq
    have uu : u=1 := by
      rcases lt_trichotomy u 1 with low|eq|high
      · apply False.elim; apply small _ _ (fun i => Live (F i)) (fun i => live (f i)) _ count.symm
        intro i; have z := mul_neg_of_neg_of_pos (sub_neg.mpr low) (nz i).1
        linarith only [z,order i]
      · exact eq
      · apply False.elim; apply small _ _ (fun i => live (f i)) (fun i => Live (F i)) _ count
        intro i; have z := mul_pos (sub_pos.mpr high) (nz i).1; linarith only [z,order i]
    refine ⟨rfl,fun i => ?_⟩; have h := order i
    rw [uu,sub_self,zero_mul,sub_eq_zero] at h; exact h.symm
  · rintro ⟨rfl,h⟩; have edge i : a i=A i := by dsimp only [A,a]; rw [h i]
    exact ⟨⟨1,zero_lt_one,fun i => by rw [edge i,one_mul]⟩,
      1,zero_lt_one,fun i => by rw [edge i,one_mul]⟩

end MathlibExt.Probability
