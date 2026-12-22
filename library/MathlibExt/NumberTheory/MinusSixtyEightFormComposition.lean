/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FormClassGroupCard
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.IsSquare

/-!
# The reduced forms and their composition law at discriminant minus sixty-eight

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/anth05a.pdf),
  Fall 2006, problems 1–2, pp. 1–2.
-/

namespace MetaMathlibExt
open BinaryQuadraticForm BinaryQuadraticForm.FormClass
private abbrev V := ℤ × ℤ × ℤ
private def v : Fin 4 → V := ![(1,0,17),(3,2,6),(2,2,9),(3,-2,6)]
private lemma reduced (a b c : ℤ) : (IsGaussReduced a b c ∧ discrim a b c= -68) ↔
    ∃ i, v i=(a,b,c) := by
  constructor
  · rintro ⟨h,hd⟩; obtain ⟨hb₁,hb₂⟩ := h.loose_bounds
    have ha := h.pos; have hac := h.le; have hb := h.boundary; unfold discrim at hd
    have hs : 3*a^2 ≤ 68 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hac) ha.le,
        mul_nonneg (sub_nonneg.mpr hb₂) (show 0≤a+b by omega)]
    have h4 : a≤4 := by
      by_contra! H; nlinarith [mul_nonneg (by omega : 0≤a-5) (by omega : 0≤a+5)]
    interval_cases a <;> interval_cases b <;> norm_num at * <;> try omega
    all_goals first | exact ⟨0,by simp [v]; omega⟩ | exact ⟨1,by simp [v]; omega⟩ |
      exact ⟨2,by simp [v]; omega⟩ | exact ⟨3,by simp [v]; omega⟩
  · rintro ⟨i,h⟩
    have H : IsGaussReduced (v i).1 (v i).2.1 (v i).2.2 ∧
        discrim (v i).1 (v i).2.1 (v i).2.2= -68 := by
      fin_cases i <;> norm_num [v,IsGaussReduced,discrim]
    rw [h] at H; exact H

local instance : Fact (¬IsSquare (-68:ℤ)) := ⟨by norm_num⟩
local instance : Fact ((-68:ℤ)%4=0 ∨ (-68:ℤ)%4=1) := ⟨by decide⟩
private def C (i : Fin 4) : FormClass (-68) := FormClass.mk (v i).1 (v i).2.1 (v i).2.2
  (by fin_cases i <;> decide) (by fin_cases i <;> decide)
private lemma c0 : C 0=1 := rfl
private lemma c2 : C 1*C 1=C 2 := by
  let a := FormClass.mk (D:= -68) 9 2 2 (by decide) (by decide)
  have h : C 1*C 1=a := mk_mul_mk (j:=2) (by decide) (by decide)
  rw [h]; apply mk_eq_mk_iff.mpr
  exact (properlyEquivalent_swap 9 2 2).trans (properlyEquivalent_translate 2 (-2) 9 1)
private lemma c3 : (C 1)⁻¹=C 3 := rfl
private lemma square_inv : (C 2)⁻¹=C 2 := by
  change FormClass.mk (D:= -68) 2 (-2) 9 (by decide) (by decide) =
    FormClass.mk 2 2 9 (by decide) (by decide)
  apply mk_eq_mk_iff.mpr; exact properlyEquivalent_translate 2 (-2) 9 1

/-- **The four reduced forms of discriminant minus sixty-eight compose cyclically.**
In order, let $F_0,F_1,F_2,F_3$ have coefficient triples $(1,0,17),(3,2,6),(2,2,9),(3,-2,6)$.
These are exactly the Gauss-reduced positive integral binary quadratic forms of discriminant
$-68$. Their distinct proper classes $C_i$ exhaust the positive definite classes, with
$C_0=1$ and $C_i C_j=C_{i+j\bmod4}$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 5 solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/anth05a.pdf),
problems 1–2, pp. 1–2, list the reduced forms and work out their cyclic composition law. -/
public theorem minus_sixty_eight_reduced_form_composition :
    letI : Fact (¬IsSquare (-68:ℤ)) := ⟨by norm_num⟩
    letI : Fact ((-68:ℤ)%4=0 ∨ (-68:ℤ)%4=1) := ⟨by decide⟩
    let f : Fin 4 → ℤ × ℤ × ℤ := ![(1,0,17),(3,2,6),(2,2,9),(3,-2,6)]
    (∀ a b c, (IsGaussReduced a b c ∧ discrim a b c= -68) ↔ ∃ i, f i=(a,b,c)) ∧
      ∃ g : Fin 4 → FormClass (-68),
        (∀ i, ∃ hd hp, g i=FormClass.mk (f i).1 (f i).2.1 (f i).2.2 hd hp) ∧
        Function.Injective g ∧ (∀ x ∈ posDefSubgroup (-68) (by decide), ∃ i, g i=x) ∧
        g 0=1 ∧ (∀ i j, g i*g j=g (i+j)) := by
  refine ⟨reduced,C,fun i ↦ ⟨_,_,rfl⟩,?_,?_,c0,?_⟩
  · intro i j hij
    have red (k : Fin 4) := ((reduced (v k).1 (v k).2.1 (v k).2.2).mpr ⟨k,rfl⟩).1
    have he : v i=v j := GaussClassNumberTotient.eq_of_equiv_of_reduced (red i) (red j)
      (mk_eq_mk_iff.mp hij)
    exact (show ∀ i j : Fin 4, v i=v j → i=j by decide) i j he
  · intro x hx; obtain ⟨r,hr⟩ := (ofReduced_bijective (D:= -68) (by decide)).2 ⟨x,hx⟩
    have hm := Finset.mem_filter.mp r.property
    have H := GaussClassNumberTotient.mem_reducedForms.mp hm.1
    obtain ⟨i,hi⟩ := (reduced r.val.1 r.val.2.1 r.val.2.2).mp H
    refine ⟨i,?_⟩; rw [← show (ofReduced (by decide) r).val=x from congrArg Subtype.val hr]
    change C i = FormClass.mk r.val.1 r.val.2.1 r.val.2.2 H.2 hm.2
    apply mk_eq_mk_iff.mpr; rw [hi]; exact ProperlyEquivalent.refl _
  · let G := C 1
    have h2 : G^2=C 2 := by rw [sq]; exact c2
    have h4 : G^4=1 := by
      rw [show 4=2+2 by decide,pow_add,h2]
      exact (congrArg (· * C 2) square_inv.symm).trans (inv_mul_cancel (C 2))
    have h3 : G^3=C 3 := by
      rw [← c3]; apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact h4
    have powers (i : Fin 4) : C i=G^i.val := by
      fin_cases i <;> first | exact h2.symm | exact h3.symm | simpa using c0 | simp [G]
    intro i j; rw [powers,powers,powers,← pow_add,Fin.val_add]
    have h := Nat.mod_add_div (i.val+j.val) 4
    calc G^(i.val+j.val)=G^((i.val+j.val)%4+4*((i.val+j.val)/4)) := congrArg _ h.symm
         _ = _ := by rw [pow_add,pow_mul,h4]; simp

end MetaMathlibExt
