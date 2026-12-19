/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# An index-six lattice in the integers of the square root of minus five

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw02a.pdf),
  Fall 2005, problem 2, p. 1.
-/

namespace MetaMathlibExt
open Submodule
open scoped Pointwise
private abbrev R := Zsqrtd (-5)
private abbrev M := span ℤ ({2,⟨1,3⟩} : Set R)
private abbrev B := span ℤ ({2,⟨1,-3⟩} : Set R)
private abbrev O := span ℤ ({1,⟨0,3⟩} : Set R)
private lemma mem_iff (v : R) : v ∈ M ↔ 2 ∣ v.re+v.im ∧ 3 ∣ v.im := by
  constructor
  · intro hv; induction hv using span_induction with
    | mem x h => rcases h with rfl|h; · decide
                 obtain rfl := Set.mem_singleton_iff.mp h; decide
    | zero => decide
    | add x y _ _ hx hy =>
      change 2 ∣ x.re+y.re+(x.im+y.im) ∧ 3 ∣ x.im+y.im; constructor <;> omega
    | smul a x _ hx =>
      simp only [zsmul_eq_mul,Zsqrtd.re_smul,Zsqrtd.im_smul,← mul_add]
      exact ⟨hx.1.mul_left _,hx.2.mul_left _⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have H := M.add_mem (M.smul_mem (a-2*b) (subset_span (by simp) : (2:R) ∈ M))
      (M.smul_mem b (subset_span (by simp) : (⟨1,3⟩:R) ∈ M))
    convert H using 1; ext <;> simp [zsmul_eq_mul,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> omega

private lemma prod_eq : M*B=(2:ℤ) • O := by
  have h (z : R) : z ∈ (2:ℤ) • O ↔ ∃ x y : ℤ, z=⟨2*x,6*y⟩ := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      have hi : 3 ∣ v.im := by
        induction hv using span_induction with
        | mem x hx => rcases hx with rfl|hx; · decide
                      obtain rfl := Set.mem_singleton_iff.mp hx; decide
        | zero => decide
        | add x y _ _ hx hy => exact dvd_add hx hy
        | smul a x _ hx => simpa only [zsmul_eq_mul,Zsqrtd.im_smul] using hx.mul_left a
      obtain ⟨b,hb⟩ := hi; refine ⟨v.re,b,?_⟩
      ext <;> simp [DistribSMul.toLinearMap_apply,zsmul_eq_mul,Zsqrtd.re_mul,Zsqrtd.im_mul]; omega
    · rintro ⟨x,y,rfl⟩
      have H := O.add_mem (O.smul_mem x (subset_span (by simp) : (1:R) ∈ O))
        (O.smul_mem y (subset_span (by simp) : (⟨0,3⟩:R) ∈ O))
      refine ⟨_,H,?_⟩; ext <;>
        simp [DistribSMul.toLinearMap_apply,zsmul_eq_mul,Zsqrtd.re_mul,Zsqrtd.im_mul]; ring
  apply le_antisymm
  · rw [show M*B=span ℤ (({2,⟨1,3⟩} : Set R)*{2,⟨1,-3⟩}) from span_mul_span ..,span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩; rcases hx with e|e <;> rcases hy with f|f <;>
      simp only [Set.mem_singleton_iff] at * <;> subst x <;> subst y <;> apply (h _).mpr
    · exact ⟨2,0,by decide⟩
    · exact ⟨1,-1,by decide⟩
    · exact ⟨1,1,by decide⟩
    · exact ⟨23,0,by decide⟩
  · intro z hz; obtain ⟨x,y,rfl⟩ := (h _).mp hz
    have m4 := Submodule.mul_mem_mul (subset_span (by simp) : (2:R) ∈ M)
      (subset_span (by simp) : (2:R) ∈ B)
    have m46 := Submodule.mul_mem_mul (subset_span (by simp) : (⟨1,3⟩:R) ∈ M)
      (subset_span (by simp) : (⟨1,-3⟩:R) ∈ B)
    have m26 := Submodule.mul_mem_mul (subset_span (by simp) : (⟨1,3⟩:R) ∈ M)
      (subset_span (by simp) : (2:R) ∈ B)
    have m2 : (2:R) ∈ M*B := by
      convert (M*B).sub_mem m46 ((M*B).smul_mem (11:ℤ) m4) using 1; decide +kernel
    have m6 : (⟨0,6⟩:R) ∈ M*B := by convert (M*B).sub_mem m26 m2 using 1; decide +kernel
    convert (M*B).add_mem ((M*B).smul_mem x m2) ((M*B).smul_mem y m6) using 1
    ext <;> simp [zsmul_eq_mul,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

/-- **Six residue classes and the product with the conjugate lattice.**
In $R=\mathbb Z[\sqrt{-5}]$, write $t=\sqrt{-5}$ and let $M$ be the $\mathbb Z$-span of
$2,1+3t$. The six elements $i+jt$, with $0\le i<2$ and $0\le j<3$, give one representative
per additive coset of $M$. The product of $M$ and the conjugate lattice spanned by $2,1-3t$
is twice the $\mathbb Z$-span of $1,3t$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 2 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw02a.pdf),
problem 2, p. 1, gives the six residue representatives and computes this lattice product. -/
public theorem minus_five_index_six_lattice_product :
    let L := span ℤ ({2,⟨1,3⟩} : Set (Zsqrtd (-5)))
    (Function.Bijective (fun v : Fin 2 × Fin 3 ↦ L.mkQ (⟨v.1.val,v.2.val⟩ : Zsqrtd (-5)))) ∧
      Nat.card (Zsqrtd (-5) ⧸ L)=6 ∧ L*span ℤ {2,⟨1,-3⟩}=(2:ℤ) • span ℤ {1,⟨0,3⟩} := by
  let f (v : Fin 2 × Fin 3) := M.mkQ (⟨v.1.val,v.2.val⟩ : R)
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ H; change M.mkQ _=M.mkQ _ at H
      obtain ⟨h₁,h₂⟩ := (mem_iff _).mp (Submodule.Quotient.eq M |>.mp H)
      change 2 ∣ ((i.val:ℤ)-k.val)+((j.val:ℤ)-l.val) at h₁
      change 3 ∣ (j.val:ℤ)-l.val at h₂
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · intro v; obtain ⟨z,rfl⟩ := M.mkQ_surjective v
      let j := z.im%3; let i := (z.re+z.im-j)%2
      have hj : 0 ≤ j ∧ j < 3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
      have hi : 0 ≤ i ∧ i < 2 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
      refine ⟨(⟨i.toNat,by omega⟩,⟨j.toNat,by omega⟩),?_⟩
      apply (Submodule.Quotient.eq M).mpr; apply (mem_iff _).mpr
      change 2 ∣ ((i.toNat:ℤ)-z.re)+((j.toNat:ℤ)-z.im) ∧ 3 ∣ (j.toNat:ℤ)-z.im
      rw [Int.toNat_of_nonneg hi.1,Int.toNat_of_nonneg hj.1]; dsimp [i,j]; omega
  exact ⟨hf,(Nat.card_congr (Equiv.ofBijective f hf)).symm.trans (by simp),prod_eq⟩

end MetaMathlibExt
