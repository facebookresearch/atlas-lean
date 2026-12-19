/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Relrank
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# A nonic polynomial from a tower of two cubic extensions

## References

* Keith Conrad, *Applications of Galois theory*, Example 3.6, p. 10.
-/

open Polynomial Module
open scoped IntermediateField
namespace IntermediateField

private noncomputable def P {R : Type*} [CommRing R] : R[X] := X^9-3*X^6-3*X^5+2*X^3+3*X^2-1

private lemma irNine : Irreducible (P : ℚ[X]) := by
  let f : ℤ[X] := P
  let g : (ZMod 2)[X] := X^9+X^6+X^5+X^2+1
  have mon : f.Monic := by dsimp [f,P]; monicity!
  have eq : f.map (Int.castRingHom (ZMod 2))=g := by
    simp only [f,P,g,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
      map_X,Polynomial.map_ofNat,Polynomial.map_one]; reduce_mod_char
  have nd : g.natDegree=9 := by dsimp [g]; compute_degree!
  have ir : Irreducible g := by
    apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (nd.symm ▸ (by decide : 0<9))).mpr
    rw [nd,Nat.card_zmod]; constructor
    · apply AdjoinRoot.mk_eq_zero.mp
      let t := AdjoinRoot.root g
      have rel : t^9+t^6+t^5+t^2+1=0 := by
        have hr := AdjoinRoot.mk_self (f := g)
        change AdjoinRoot.mk g (X^9+X^6+X^5+X^2+1)=0 at hr
        simpa only [map_add,map_pow,map_one,AdjoinRoot.mk_X] using hr
      have two : (2 : AdjoinRoot g)=0 := by
        simpa only [map_ofNat,map_zero] using
          congrArg (AdjoinRoot.of g) (show (2:ZMod 2)=0 by decide)
      have four : (4 : AdjoinRoot g)=0 := by linear_combination 2*two
      have h1 : t^2=t^2 := by rfl
      have h2 : t^4=t^4 := by rfl
      have h3 : t^8=t^8 := by rfl
      have h4 : t^16=1+t+t^2+t^4+t^6+t^8 := by
        rw [show 16=8*2 by decide,pow_mul,h3]
        linear_combination (norm := (ring_nf; simp [two,four])) (1+t+t^3+t^4+t^7)*rel
      have h5 : t^32=1+t+t^2+t^3+t^8 := by
        rw [show 32=16*2 by decide,pow_mul,h4]
        linear_combination (norm := (ring_nf; simp [two,four])) (t+t^4+t^7)*rel
      have h6 : t^64=t+t^8 := by
        rw [show 64=32*2 by decide,pow_mul,h5]
        linear_combination (norm := (ring_nf; simp [two])) (1+t+t^3+t^4+t^7)*rel
      have h7 : t^128=1+t+t^4+t^6+t^8 := by
        rw [show 128=64*2 by decide,pow_mul,h6]
        linear_combination (norm := (ring_nf; simp [two,four])) (1+t+t^3+t^4+t^7)*rel
      have h8 : t^256=1+t+t^2+t^3+t^4+t^8 := by
        rw [show 256=128*2 by decide,pow_mul,h7]
        linear_combination (norm := (ring_nf; simp [two])) (t+t^4+t^7)*rel
      have h9 : t^512=t := by
        rw [show 512=256*2 by decide,pow_mul,h8]
        linear_combination (norm := (ring_nf; simp [two,four])) (1+t+t^3+t^4+t^7)*rel
      simpa [t,AdjoinRoot.mk_X] using sub_eq_zero.mpr h9
    · intro m hm ne; have lt : m≤9 := Nat.le_of_dvd (by decide) hm
      have cases : m=1 ∨ m=3 := by interval_cases m <;> first | decide | contradiction
      rcases cases with rfl|rfl <;> norm_num
      · refine ⟨1,X+X^2+X^3+X^5+X^6+X^7,?_⟩; dsimp [g]; ring_nf; reduce_mod_char
      · refine ⟨1+X+X^2+X^4+X^5,1+X^2+X^5+X^6,?_⟩; dsimp [g]; ring_nf; reduce_mod_char
  simpa [f,P] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map _ f (eq ▸ ir))

private lemma cubicIr : Irreducible (X^3-3*X-1 : ℚ[X]) := by
  let f : ℤ[X] := X^3-3*X-1
  have mon : f.Monic := by dsimp [f]; monicity!
  have nd : (f.map (Int.castRingHom (ZMod 2))).natDegree=3 := by
    rw [mon.natDegree_map]; dsimp [f]; compute_degree!
  have ir : Irreducible (f.map (Int.castRingHom (ZMod 2))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [nd]; decide); intro x h
    exact (by decide : ∀ x : ZMod 2, x^3-3*x-1≠0) x (by simpa [f,IsRoot.def] using h)
  simpa [f] using (mon.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp
    (mon.irreducible_of_irreducible_map _ f ir)

/-- **A conjugate cubic product gives a degree-nine primitive element.**
Let $E$ be a field of characteristic zero and let $g, u \in E$ satisfy $g^3 = 3g + 1$ and
$u^3 = gu + 1$. Put $F = X^9 - 3X^6 - 3X^5 + 2X^3 + 3X^2 - 1 \in \mathbb{Q}[X]$. Then:
* over $E$, $F$ is the product of the three cubics $X^3 - gX - 1$, $X^3 - (2 - g^2)X - 1$ and
  $X^3 - (g^2 - g - 2)X - 1$;
* $F$ is irreducible over $\mathbb{Q}$ and is the minimal polynomial of $u$ over $\mathbb{Q}$;
* $X^3 - gX - 1$ is irreducible over $\mathbb{Q}(g)$;
* $g = (u^3 - 1)/u$;
* $[\mathbb{Q}(g) : \mathbb{Q}] = 3$, $[\mathbb{Q}(u) : \mathbb{Q}] = 9$, and the relative degree
  of $\mathbb{Q}(u)$ over $\mathbb{Q}(g)$ is $3$.

Source: Keith Conrad, [*Applications of Galois theory*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisappn.pdf), Example 3.6, p. 10. The recovery formula for the lower generator is derived here. -/
public theorem nonic_conjugate_cubic_product_tower {E : Type*} [Field E] [CharZero E]
    (g u : E) (hg : g ^ 3 = 3 * g + 1) (hu : u ^ 3 = g * u + 1) :
    let F : ℚ[X] := X^9-3*X^6-3*X^5+2*X^3+3*X^2-1
    let K := ℚ⟮g⟯; let t : K := AdjoinSimple.gen ℚ g
    F.map (algebraMap ℚ E)=(X^3-C g*X-1)*(X^3-C (2-g^2)*X-1)*(X^3-C (g^2-g-2)*X-1) ∧
      minpoly ℚ u=F ∧ Irreducible F ∧ Irreducible (X^3-C t*X-1) ∧
      g=(u^3-1)/u ∧ finrank ℚ K=3 ∧ finrank ℚ ℚ⟮u⟯=9 ∧ relfinrank K ℚ⟮u⟯=3 := by
  classical
  intro F K t; let : Algebra ℚ K := inferInstanceAs (Algebra ℚ ℚ⟮g⟯)
  have ir : Irreducible F := irNine
  have mon : F.Monic := by dsimp [F]; monicity!
  have nd : F.natDegree=9 := by dsimp [F]; compute_degree!
  have pair : g*(2-g^2)+g*(g^2-g-2)+(2-g^2)*(g^2-g-2)= -3 := by linear_combination (1-g)*hg
  have prod : g*(2-g^2)*(g^2-g-2)=1 := by linear_combination (-g^2+g+1)*hg
  have sum : g+(2-g^2)+(g^2-g-2)=0 := by ring
  have factor : F.map (algebraMap ℚ E)=(X^3-C g*X-1)*(X^3-C (2-g^2)*X-1)*(X^3-C (g^2-g-2)*X-1) := by
    let : Infinite E := Infinite.of_injective (algebraMap ℚ E) (algebraMap ℚ E).injective
    apply Polynomial.funext; intro x; simp [F,map_ofNat]
    linear_combination x*(x^3-1)^2*sum-x^2*(x^3-1)*pair+x^3*prod
  have he : aeval u F=0 := by
    rw [←eval_map_algebraMap,factor]; simp [hu]
  have mu := (minpoly.eq_of_irreducible_of_monic ir he mon).symm
  have un : u≠0 := by rintro rfl; simp at hu
  have recov : g=(u^3-1)/u := by rw [hu]; field_simp; ring
  have gu : g ∈ ℚ⟮u⟯ := recov ▸ ℚ⟮u⟯.div_mem
    (ℚ⟮u⟯.sub_mem (ℚ⟮u⟯.toSubalgebra.pow_mem (mem_adjoin_simple_self ℚ u) 3) ℚ⟮u⟯.one_mem)
    (mem_adjoin_simple_self ℚ u)
  have le : K≤ℚ⟮u⟯ := adjoin_simple_le_iff.mpr gu
  have mg : minpoly ℚ g=X^3-3*X-1 :=
    (minpoly.eq_of_irreducible_of_monic cubicIr (by simp [map_ofNat]; linear_combination hg)
      (by monicity!)).symm
  have dg : finrank ℚ K=3 := by
    rw [adjoin.finrank (show IsIntegral ℚ g from
      ⟨X^3-3*X-1,by monicity!,by simp; linear_combination hg⟩),mg]; compute_degree!
  have du : finrank ℚ ℚ⟮u⟯=9 := by rw [adjoin.finrank (show IsIntegral ℚ u from ⟨F,mon,he⟩),mu,nd]
  let S := ℚ⟮u⟯; let T := extendScalars le
  have tower := finrank_mul_finrank ℚ K T
  have dim : finrank ℚ T=9 := du
  rw [dg,dim] at tower; change 3*finrank K (extendScalars le)=9 at tower
  have rt : relfinrank K S=3 := by rw [relfinrank_eq_finrank_of_le le]; omega
  have irC : Irreducible (X^3-C t*X-1) := by
    let c : K[X] := X^3-C t*X-1
    have nc : c.natDegree=3 := by dsimp [c]; compute_degree!
    apply irreducible_of_degree_le_three_of_not_isRoot (p := c) (by rw [nc]; decide)
    intro v hv; have h : v^3-t*v-1=0 := by simpa [c,IsRoot.def] using hv
    have h' := congrArg ((↑) : K → E) h
    change (v:E)^3-g*v-1=0 at h'
    have hv' : aeval (v:E) F=0 := by rw [←eval_map_algebraMap,factor]; simp [h']
    have mp := (minpoly.eq_of_irreducible_of_monic ir hv' mon).symm
    have dv : finrank ℚ ℚ⟮(v:E)⟯=9 := by
      rw [adjoin.finrank (show IsIntegral ℚ (v:E) from ⟨F,mon,hv'⟩),mp,nd]
    let : FiniteDimensional ℚ K := Module.finite_of_finrank_pos (dg.symm ▸ (by decide : 0<3))
    have small := finrank_le_of_le_right (adjoin_simple_le_iff.mpr v.2 : ℚ⟮(v:E)⟯≤K)
    rw [dv,dg] at small; omega
  exact ⟨factor,mu,ir,irC,recov,dg,du,rt⟩

end IntermediateField
