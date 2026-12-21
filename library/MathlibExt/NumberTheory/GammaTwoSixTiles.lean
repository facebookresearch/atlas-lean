/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic

/-!
# Six fundamental tiles at principal level two

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, §2 and Example 4.2.
-/

namespace ModularGroup
open Matrix UpperHalfPlane CongruenceSubgroup
open scoped Modular MatrixGroups UpperHalfPlane
private abbrev G := SL(2, ℤ)
private abbrev red : G →* SL(2, ZMod 2) := SpecialLinearGroup.map (Int.castRingHom (ZMod 2))
private def w : Fin 6 → G := ![1,T,S,S*T,T*S,S*T*S]
private def sig : Fin 6 → Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  ![!![1,0;0,1],!![1,1;0,1],!![0,1;1,0],!![0,1;1,1],!![1,1;1,0],!![1,0;1,1]]
private lemma codes (i : Fin 6) : (red (w i)).val = sig i := by
  fin_cases i <;> apply Matrix.ext <;> intro j k <;> fin_cases j <;> fin_cases k <;> decide +kernel
private lemma red_inj : Function.Injective (fun i => red (w i)) := by
  intro i j h; have e := congrArg Subtype.val h; rw [codes,codes] at e
  exact (by decide +kernel : Function.Injective sig) e
private lemma decomp (g : G) : ∃ (i : Fin 6) (h : G), h ∈ Gamma 2 ∧ g=h*w i := by
  let v := red g
  have enum : ∀ a b c d : ZMod 2, a*d-b*c=1 → ∃ i, sig i = !![a,b;c,d] := by decide +kernel
  obtain ⟨i,hi⟩ := enum (v 0 0) (v 0 1) (v 1 0) (v 1 1) ((det_fin_two _).symm.trans v.property)
  have eqn : red (w i) = red g := Subtype.ext <|
    (codes i).trans (hi.trans (Matrix.eta_fin_two v.val).symm)
  refine ⟨i,g*(w i)⁻¹,?_,by group⟩
  change red (g*(w i)⁻¹) = 1; rw [map_mul,map_inv,eqn,mul_inv_cancel]

/-- **Six fundamental tiles for the principal congruence subgroup of level two.**
Let $D$ be the standard open modular fundamental domain in the upper half-plane and
$\bar D$ its closure. Put $r=(I,T,S,ST,TS,STS)$, where $T:z\mapsto z+1$ and $S:z\mapsto-1/z$.
Every point is $\Gamma(2)$-equivalent to a point in some $r_i\bar D$. If two points $r_i x$
and $r_j y$ with $x,y\in D$ are $\Gamma(2)$-equivalent, then $i=j$ and $x=y$.
No uniqueness is asserted on the boundary.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31 (2017), Theorem 2.12(a), p. 32, Proposition 2.16, pp. 34–35, and Example 4.2, p. 48, give the full-group domain, the coset construction, and the index six. The six particular representative words are chosen and verified here. -/
public theorem gamma_two_six_fundamental_tiles :
    let r : Fin 6 → SL(2, ℤ) := ![1,T,S,S*T,T*S,S*T*S]
    (∀ z : ℍ, ∃ (i : Fin 6) (h : SL(2, ℤ)) (x : ℍ), h ∈ Gamma 2 ∧ x ∈ fd ∧
      z = h • (r i • x)) ∧
    ∀ (i j : Fin 6) (x y : ℍ) (h : SL(2, ℤ)), x ∈ fdo → y ∈ fdo → h ∈ Gamma 2 →
      h • (r i • x) = r j • y → i=j ∧ x=y := by
  intro r; constructor
  · intro z; obtain ⟨g,hg⟩ := exists_smul_mem_fd z; obtain ⟨i,h,hh,he⟩ := decomp g⁻¹
    refine ⟨i,h,g • z,hh,hg,?_⟩; change z=h • (w i • (g • z)); rw [←mul_smul,←he,inv_smul_smul]
  · intro i j x y h hx hy hh e
    let g := (r j)⁻¹*h*r i
    have he : g • x = y := by simp only [g,mul_smul,e,inv_smul_smul]
    have hmem : g • x ∈ fdo := he ▸ hy
    have hpm := eq_one_or_neg_one_of_mem_fdo_mem_fdo hx hmem
    have hred : red g = 1 := by
      rcases hpm with H|H <;> rw [H]
      · exact map_one _
      · apply SpecialLinearGroup.ext; intro a b; fin_cases a <;> fin_cases b <;> decide +kernel
    change red h=1 at hh
    change red ((w j)⁻¹*h*w i) = 1 at hred
    rw [map_mul,map_mul,map_inv,hh,mul_one,inv_mul_eq_one] at hred
    exact ⟨red_inj hred.symm, (eq_smul_self_of_mem_fdo_mem_fdo hx hmem).trans he⟩

end ModularGroup
