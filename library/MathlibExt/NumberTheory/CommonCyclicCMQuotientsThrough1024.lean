/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GrossCyclicIdeals
open Polynomial
noncomputable section
/-- **Linear coefficients.** The three values $1,0,1$ of $t$ in $X^2-tX+k$. -/
public def t : Fin 3 → ℕ := ![1,0,1]
/-- **Constant coefficients.** The three values $4,5,6$ of $k$ in $X^2-tX+k$. -/
public def k : Fin 3 → ℕ := ![4,5,6]
/-- **The three quadratic polynomials.** `poly j` is $X^2-t_jX+k_j$ over $\mathbb Z$, that is
$X^2-X+4$, $X^2+5$ and $X^2-X+6$. -/
public def poly (j : Fin 3) : ℤ[X] := X^2-C (t j:ℤ)*X+C (k j:ℤ)
/-- **The three orders.** `O j` is $\mathbb Z[X]/(X^2-t_jX+k_j)$. -/
public abbrev O (j : Fin 3) := AdjoinRoot (poly j)
/-- **Roots modulo $n$.** The residues $r<n$ with $r^2+k_j\equiv t_jr\pmod n$. -/
public def solutions (j : Fin 3) (n : ℕ) := (Finset.range n).filter fun r => (r^2+k j)%n=(t j*r)%n
/-- **Ideals with a cyclic quotient of order $n$.** The ideals $I$ of `O j` whose additive
quotient is finite, cyclic and of cardinality $n$. -/
public abbrev Ideals (j : Fin 3) (n : ℕ) := {I:Ideal (O j) //
  Finite (O j ⧸ I) ∧ IsAddCyclic (O j ⧸ I) ∧ Nat.card (O j ⧸ I)=n}
private lemma charCyclic (A : Type*) [Ring A] [IsAddCyclic A] : CharP A (Nat.card A) where
  cast_eq_zero_iff x := by
    rw [←IsAddCyclic.exponent_eq_card (α:=A),AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
    constructor
    · intro e a; rw [nsmul_eq_mul,e,zero_mul]
    · intro h; simpa only [nsmul_eq_mul,mul_one] using h 1
private def model {j : Fin 3} {n : ℕ} (I : Ideals j n) : (O j ⧸ I.val) ≃+* ZMod n := by
  letI cf:=I.property.1; letI cy:=I.property.2.1
  letI : Fintype (O j ⧸ I.val) := Fintype.ofFinite _
  have cc : CharP (O j ⧸ I.val) n := by
    convert charCyclic (O j ⧸ I.val) using 1; exact I.property.2.2.symm
  exact (ZMod.ringEquiv _ ((Nat.card_eq_fintype_card.symm).trans I.property.2.2)).symm
private def qmap {j : Fin 3} {n : ℕ} (I : Ideals j n) : O j →+* ZMod n := (model I).toRingHom.comp
    (Ideal.Quotient.mk I.val)
private def rootOf {j : Fin 3} {n : ℕ} (I : Ideals j n) := qmap I (AdjoinRoot.root (poly j))
private lemma solIff (j : Fin 3) (n : ℕ) [NeZero n] (z : ZMod n) :
    z.val∈solutions j n ↔ (poly j).eval₂ (Int.castRingHom (ZMod n)) z=0 := by
  rw [solutions,Finset.mem_filter]
  simp only [poly,eval₂_add,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_X,map_natCast,eval₂_natCast]
  have e : ((z.val^2+k j)%(n)=(t j*z.val)%n) ↔ (z^2+(k j:ZMod n)=t j*z) := by
    rw [←Nat.ModEq,←ZMod.natCast_eq_natCast_iff]; simp
  constructor
  · rintro ⟨_,h⟩; linear_combination (e.mp h)
  · intro h; exact ⟨Finset.mem_range.mpr (ZMod.val_lt z),e.mpr (by linear_combination h)⟩
private lemma rootOK {j : Fin 3} {n : ℕ} (I : Ideals j n) : (poly j).eval₂ (Int.castRingHom
    (ZMod n)) (rootOf I)=0 := by
  have e:=congrArg (qmap I) (AdjoinRoot.eval₂_root (poly j))
  rw [map_zero,Polynomial.hom_eval₂] at e
  convert e using 1; congr 1; exact Subsingleton.elim _ _
private def fromRoot {j : Fin 3} {n : ℕ} (z : ZMod n) (hz : (poly j).eval₂ (Int.castRingHom
    (ZMod n)) z = 0) :=
  AdjoinRoot.lift (Int.castRingHom (ZMod n)) z hz
private lemma onto {j : Fin 3} {n : ℕ} (z : ZMod n)
    (hz : (poly j).eval₂ (Int.castRingHom (ZMod n)) z = 0) :
    Function.Surjective (fromRoot z hz) := by
  intro v; obtain ⟨a,rfl⟩:=ZMod.intCast_surjective v; exact ⟨(a:O j),map_intCast ..⟩
private def idealOf {j : Fin 3} {n : ℕ} [NeZero n] (z : ZMod n)
    (hz : (poly j).eval₂ (Int.castRingHom
    (ZMod n)) z = 0) : Ideals j n := by
  let f : O j →+* ZMod n := fromRoot z hz; let e:=RingHom.quotientKerEquivOfSurjective (onto z hz)
  have hf : Finite (O j ⧸ RingHom.ker f) := Finite.of_injective e e.injective
  have hc : IsAddCyclic (O j ⧸ RingHom.ker f) := isAddCyclic_of_surjective
    e.symm.toAddEquiv.toAddMonoidHom e.symm.surjective
  exact ⟨RingHom.ker f,hf,hc,(Nat.card_congr e.toEquiv).trans (Nat.card_zmod _)⟩
private lemma kerq {j : Fin 3} {n : ℕ} (I : Ideals j n) (x : O j) : qmap I x=0 ↔ x∈I.val := by
  change model I (Ideal.Quotient.mk _ x)=0 ↔ _
  rw [map_eq_zero_iff _ (model I).injective,Ideal.Quotient.eq_zero_iff_mem]
/-- **Ideals with cyclic quotient correspond to roots.** For $n\ne0$, sending an ideal to the
image of the root of `poly j` in the quotient, read in $\mathbb Z/n$, is a bijection from
`Ideals j n` to `solutions j n`. -/
public def equiv (j : Fin 3) (n : ℕ) [NeZero n] : Ideals j n ≃ ↥(solutions j n) where
  toFun I := ⟨(rootOf I).val,(solIff ..).mpr (rootOK I)⟩
  invFun r := idealOf (j:=j) (n:=n) (r.val:ZMod n) ((solIff ..).mp (by
    have h:=Finset.mem_range.mp (Finset.mem_filter.mp r.2).1
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt h]; exact r.2))
  left_inv I := by
    apply Subtype.ext; ext x
    have eq : ∀ z h,(z:ZMod n)=rootOf I → fromRoot (j:=j) z h=qmap I := by
      rintro z hz rfl; apply AdjoinRoot.ringHom_ext (Subsingleton.elim _ _)
      exact AdjoinRoot.lift_root ..
    change (fromRoot (j:=j) (n:=n) _ _ x=0) ↔ _; rw [eq _ _ (ZMod.natCast_zmod_val ..)]
    exact kerq I x
  right_inv r := by
    apply Subtype.ext
    let z:ZMod n:=r.val; have lt:=Finset.mem_range.mp (Finset.mem_filter.mp r.2).1
    have hz:(poly j).eval₂ (Int.castRingHom (ZMod n)) z=0 := (solIff ..).mp (by
      dsimp [z]; rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]; exact r.2)
    let I:=idealOf z hz; let f : O j →+* ZMod n := fromRoot z hz
    have e : model I=RingHom.quotientKerEquivOfSurjective (onto z hz) := by
      have e := Subsingleton.elim (model I).symm (RingHom.quotientKerEquivOfSurjective
        (onto z hz)).symm
      exact congrArg RingEquiv.symm e
    have ev : qmap I (AdjoinRoot.root _)=z := by
      unfold qmap; rw [e]; exact AdjoinRoot.lift_root (h:=hz)
    change (rootOf I).val=r.val; rw [show rootOf I=z from ev]; dsimp [z]
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
/-- **Levels.** The 1024 levels $N=1,\dots,1024$, indexed from zero. -/
public abbrev Level := Fin 1024
/-- **The level as a number.** `modN a` is $a+1$. -/
public def modN (a : Level) := a.val+1
/-- **Number of ideals at a level.** `cnt j a` is the number of ideals of `O j` with cyclic
quotient of order `modN a`. -/
public def cnt (j : Fin 3) (a : Level) := Nat.card (Ideals j (modN a))
private def count0Part0 : Array ℕ := #[1,2,1,2,1,2,0,2,0,2,0,2,0,0,1,2,2,0,2,2,0,0,2,2,0,0,0,
    0,0,2,2,2]
private def count0Part1 : Array ℕ := #[0,4,0,0,0,4,0,2,0,0,0,0,0,4,2,2,0,0,2,0,2,0,0,0,2,0,0,
    2,2,4,0,2]
private def count0Part2 : Array ℕ := #[0,0,0,4,2,0,0,0,0,0,0,4,0,0,2,2,0,0,2,0,2,0,0,0,0,0,0,
    4,2,4,2,2]
private def count0Part3 : Array ℕ := #[0,0,0,0,0,4,0,0,0,4,2,0,2,0,0,0,2,4,2,0,0,0,0,2,0,4,0,
    4,0,0,0,2]
private def count0Part4 : Array ℕ := #[0,0,0,0,0,0,0,4,2,4,2,0,2,0,0,0,0,0,0,0,0,0,2,4,0,0,2,
    0,0,4,2,2]
private def count0Part5 : Array ℕ := #[0,0,0,0,0,4,2,0,0,4,0,0,2,0,0,0,0,0,0,0,2,0,2,4,0,4,0,
    4,0,4,0,2]
private def count0Part6 : Array ℕ := #[0,0,0,0,2,0,2,0,0,0,0,4,0,0,0,0,0,0,2,4,0,4,0,0,0,4,0,
    0,0,0,0,0]
private def count0Part7 : Array ℕ := #[0,4,2,4,2,4,0,0,2,0,2,0,2,0,0,2,2,0,0,4,0,0,0,4,2,0,0,
    0,0,0,2,2]
private def count0Part8 : Array ℕ := #[2,0,0,0,0,0,2,0,2,0,0,0,0,0,2,4,0,4,0,4,0,4,0,0,0,4,0,
    0,2,0,0,0]
private def count0Part9 : Array ℕ := #[2,0,0,0,2,0,0,0,0,0,0,0,0,4,0,4,2,0,0,0,0,4,0,0,0,0,0,
    4,2,4,0,2]
private def count0Part10 : Array ℕ := #[2,0,4,0,0,0,2,0,0,0,2,4,0,4,0,0,0,0,2,4,0,0,0,0,2,4,2,
    0,2,0,0,0]
private def count0Part11 : Array ℕ := #[2,0,0,0,0,0,0,0,2,4,0,0,0,4,0,4,0,0,0,4,0,0,0,4,0,0,2,
    4,0,0,2,2]
private def count0Part12 : Array ℕ := #[0,0,0,0,0,0,4,0,0,4,2,0,0,4,0,0,0,0,0,0,0,0,0,4,2,0,2,
    0,0,0,2,0]
private def count0Part13 : Array ℕ := #[2,0,0,0,2,4,0,4,0,0,0,4,0,0,0,0,0,0,0,4,4,0,2,0,0,0,2,
    0,0,0,0,0]
private def count0Part14 : Array ℕ := #[0,0,0,4,2,4,0,4,0,4,0,4,0,0,0,0,2,4,2,0,0,4,0,0,0,4,0,
    0,0,0,0,2]
private def count0Part15 : Array ℕ := #[0,4,0,0,0,0,0,4,0,0,0,0,0,0,0,4,0,4,2,0,2,0,2,0,0,0,0,
    0,0,4,0,2]
private def count0Part16 : Array ℕ := #[0,4,0,0,0,0,2,0,0,0,0,0,0,4,4,0,2,4,0,0,0,0,2,0,0,0,0,
    0,2,4,2,4]
private def count0Part17 : Array ℕ := #[2,0,0,4,0,0,0,4,0,0,0,4,2,0,0,0,0,0,2,4,2,0,0,0,0,4,2,
    0,0,0,0,0]
private def count0Part18 : Array ℕ := #[0,4,0,0,0,0,0,0,0,4,2,0,4,0,2,0,2,0,0,0,2,0,0,0,2,0,0,
    4,0,0,0,4]
private def count0Part19 : Array ℕ := #[0,4,0,0,0,0,0,0,2,0,2,4,0,0,0,0,0,0,0,0,0,0,2,4,2,4,0,
    4,0,0,0,2]
private def count0Part20 : Array ℕ := #[0,4,0,0,0,8,2,0,0,0,0,0,2,4,0,0,0,0,0,0,2,4,0,4,0,0,0,
    4,0,0,0,0]
private def count0Part21 : Array ℕ := #[0,0,0,0,2,4,0,4,2,0,2,0,2,0,2,0,0,4,2,4,0,4,2,0,0,4,2,
    0,0,0,0,0]
private def count0Part22 : Array ℕ := #[2,4,0,0,2,0,0,0,4,0,0,0,0,0,0,0,0,4,2,4,0,0,0,0,0,0,0,
    4,0,0,0,4]
private def count0Part23 : Array ℕ := #[0,0,2,0,0,0,2,4,0,0,0,0,0,0,2,4,0,0,2,0,0,4,0,4,0,0,0,
    0,0,4,0,2]
private def count0Part24 : Array ℕ := #[2,0,2,0,2,0,0,0,0,0,0,0,0,8,0,0,0,0,0,4,2,4,0,0,0,0,2,
    4,2,0,4,0]
private def count0Part25 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,2,0,2,0,0,4,0,4,0,0,0,4,0,0,0,0,2,
    0,2,4,0,0]
private def count0Part26 : Array ℕ := #[0,4,2,0,0,0,0,0,0,4,0,4,0,0,0,4,0,0,0,0,0,0,0,4,2,0,2,
    0,0,0,2,0]
private def count0Part27 : Array ℕ := #[2,0,2,0,0,0,0,4,0,8,0,0,0,4,2,0,0,0,0,0,0,4,2,0,0,0,0,
    0,4,0,0,0]
private def count0Part28 : Array ℕ := #[0,0,0,0,4,0,0,4,2,4,0,4,0,0,0,4,0,0,2,4,0,0,2,4,0,0,0,
    0,0,0,0,0]
private def count0Part29 : Array ℕ := #[0,4,0,4,0,4,0,0,0,0,0,4,0,0,0,0,0,0,2,4,0,0,2,0,2,0,0,
    0,0,0,0,2]
private def count0Part30 : Array ℕ := #[2,0,0,4,0,0,0,0,4,0,0,0,0,0,0,4,2,0,0,0,0,0,2,0,2,0,0,
    0,0,0,2,4]
private def count0Part31 : Array ℕ := #[2,0,2,4,0,4,0,0,0,4,0,0,0,4,4,0,2,0,0,0,2,0,0,0,0,0,0,
    4,2,0,0,2]
private def count0 (n : ℕ) : ℕ := ((#[count0Part0,count0Part1,count0Part2,count0Part3,
    count0Part4,count0Part5,count0Part6,
    count0Part7,count0Part8,count0Part9,count0Part10,count0Part11,count0Part12,
    count0Part13,count0Part14,count0Part15,count0Part16,count0Part17,count0Part18,
    count0Part19,count0Part20,count0Part21,count0Part22,count0Part23,count0Part24,
    count0Part25,count0Part26,count0Part27,count0Part28,count0Part29,count0Part30,
    count0Part31] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def count1Part0 : Array ℕ := #[1,1,2,0,1,2,2,0,2,1,0,0,0,2,2,0,0,2,0,0,4,0,2,0,0,0,2,
    0,2,2,0,0]
private def count1Part1 : Array ℕ := #[0,0,2,0,0,0,0,0,2,4,2,0,2,2,2,0,2,0,0,0,0,2,0,0,0,2,0,
    0,2,0,4,0]
private def count1Part2 : Array ℕ := #[0,0,2,0,4,2,0,0,0,0,0,0,0,0,0,0,2,2,2,0,0,2,4,0,2,2,0,
    0,0,2,0,0]
private def count1Part3 : Array ℕ := #[0,2,0,0,2,0,2,0,4,0,2,0,2,0,0,0,0,0,2,0,0,0,0,0,0,2,4,
    0,0,4,2,0]
private def count1Part4 : Array ℕ := #[4,0,0,0,0,2,2,0,0,4,0,0,4,0,0,0,2,0,4,0,2,0,0,0,0,0,0,
    0,0,0,0,0]
private def count1Part5 : Array ℕ := #[4,2,2,0,0,2,2,0,0,0,0,0,0,4,0,0,0,2,0,0,2,0,4,0,0,0,0,
    0,4,0,0,0]
private def count1Part6 : Array ℕ := #[0,0,0,0,0,0,0,0,4,2,4,0,2,2,4,0,0,4,0,0,0,2,2,0,0,2,0,
    0,0,0,2,0]
private def count1Part7 : Array ℕ := #[0,0,2,0,2,2,0,0,0,0,2,0,0,0,0,0,2,0,2,0,2,4,0,0,4,0,0,
    0,0,2,0,0]
private def count1Part8 : Array ℕ := #[0,4,0,0,4,0,2,0,0,0,4,0,2,2,0,0,0,0,0,0,0,0,0,0,2,4,2,
    0,0,0,4,0]
private def count1Part9 : Array ℕ := #[0,2,0,0,0,4,0,0,0,2,0,0,4,0,4,0,2,0,2,0,4,0,0,0,0,0,4,
    0,0,0,0,0]
private def count1Part10 : Array ℕ := #[4,4,0,0,0,2,4,0,4,0,0,0,0,2,2,0,0,0,0,0,0,0,2,0,4,0,2,
    0,2,0,0,0]
private def count1Part11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,2,0,0,0,4,2,0,4,0,0,0,0,0,0,0,0,4,0,
    0,4,0,2,0]
private def count1Part12 : Array ℕ := #[0,0,4,0,2,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,2,4,0,0,2,2,0,
    0,0,4,2,0]
private def count1Part13 : Array ℕ := #[0,0,0,0,2,0,4,0,0,0,4,0,0,2,0,0,0,0,4,0,0,0,0,0,4,0,2,
    0,2,2,4,0]
private def count1Part14 : Array ℕ := #[2,0,0,0,0,2,0,0,0,2,0,0,2,0,2,0,0,0,2,0,4,2,0,0,0,0,0,
    0,0,0,0,0]
private def count1Part15 : Array ℕ := #[0,2,8,0,0,2,2,0,4,2,0,0,0,0,0,0,0,4,0,0,4,0,2,0,2,0,0,
    0,2,0,0,0]
private def count1Part16 : Array ℕ := #[0,0,2,0,0,0,0,0,2,4,2,0,0,2,0,0,2,0,0,0,0,4,2,0,0,2,0,
    0,2,0,4,0]
private def count1Part17 : Array ℕ := #[2,0,2,0,4,0,0,0,0,0,0,0,0,0,0,0,0,2,2,0,0,2,4,0,2,0,0,
    0,0,4,0,0]
private def count1Part18 : Array ℕ := #[0,0,0,0,4,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,4,
    0,0,4,2,0]
private def count1Part19 : Array ℕ := #[8,2,0,0,0,2,4,0,0,4,0,0,4,0,4,0,0,0,0,0,0,4,0,0,0,0,2,
    0,0,0,0,0]
private def count1Part20 : Array ℕ := #[2,4,2,0,4,0,2,0,0,0,0,0,0,4,0,0,0,4,0,0,2,0,0,0,0,0,4,
    0,4,2,0,0]
private def count1Part21 : Array ℕ := #[0,0,0,0,0,0,0,0,4,0,2,0,0,2,4,0,0,4,0,0,0,2,0,0,0,2,0,
    0,2,0,0,0]
private def count1Part22 : Array ℕ := #[4,0,4,0,2,0,0,0,0,0,0,0,0,0,0,0,4,0,4,0,0,0,2,0,2,0,0,
    0,0,2,4,0]
private def count1Part23 : Array ℕ := #[0,4,0,0,0,0,2,0,2,0,4,0,4,0,0,0,0,0,0,0,0,0,0,0,2,4,4,
    0,0,2,0,0]
private def count1Part24 : Array ℕ := #[2,0,0,0,0,4,0,0,0,2,0,0,0,0,4,0,0,0,2,0,4,0,0,0,0,0,0,
    0,0,0,0,0]
private def count1Part25 : Array ℕ := #[4,2,0,0,4,0,4,0,2,2,0,0,0,0,2,0,0,2,0,0,2,0,2,0,0,0,2,
    0,2,2,0,0]
private def count1Part26 : Array ℕ := #[0,0,2,0,0,0,0,0,2,2,4,0,0,4,0,0,4,0,0,0,0,4,0,0,0,0,0,
    0,8,0,2,0]
private def count1Part27 : Array ℕ := #[0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,2,4,2,0,0,2,2,0,4,2,0,
    0,0,4,0,0]
private def count1Part28 : Array ℕ := #[0,2,0,0,0,0,8,0,2,0,2,0,4,0,0,0,0,0,4,0,0,0,0,0,4,2,0,
    0,0,2,4,0]
private def count1Part29 : Array ℕ := #[2,0,0,0,0,2,0,0,0,4,0,0,2,0,4,0,4,0,2,0,0,0,0,0,0,0,0,
    0,0,0,0,0]
private def count1Part30 : Array ℕ := #[0,0,4,0,0,8,2,0,0,0,0,0,0,2,0,0,0,4,0,0,4,0,2,0,0,0,8,
    0,4,0,0,0]
private def count1Part31 : Array ℕ := #[0,0,0,0,0,0,0,0,0,4,0,0,4,2,0,0,2,2,0,0,0,0,4,0,0,2,0,
    0,2,0,0,0]
private def count1 (n : ℕ) : ℕ := ((#[count1Part0,count1Part1,count1Part2,count1Part3,
    count1Part4,count1Part5,count1Part6,
    count1Part7,count1Part8,count1Part9,count1Part10,count1Part11,count1Part12,
    count1Part13,count1Part14,count1Part15,count1Part16,count1Part17,count1Part18,
    count1Part19,count1Part20,count1Part21,count1Part22,count1Part23,count1Part24,
    count1Part25,count1Part26,count1Part27,count1Part28,count1Part29,count1Part30,
    count1Part31] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def count2Part0 : Array ℕ := #[1,2,2,2,0,4,0,2,2,0,0,4,2,0,0,2,0,4,0,0,0,0,1,4,0,4,2,
    0,2,0,2,2]
private def count2Part1 : Array ℕ := #[0,0,0,4,0,0,4,0,2,0,0,0,0,2,2,4,0,0,0,4,0,4,0,0,0,4,2,
    0,0,4,0,2]
private def count2Part2 : Array ℕ := #[0,0,0,0,2,0,2,4,2,0,0,0,0,8,0,0,2,4,0,0,0,0,4,0,0,0,0,
    2,4,4,0,4]
private def count2Part3 : Array ℕ := #[0,0,0,0,2,0,0,4,0,0,0,4,0,0,0,0,0,0,0,4,4,4,0,0,0,0,4,
    4,0,0,2,2]
private def count2Part4 : Array ℕ := #[0,0,2,0,0,0,0,0,0,4,2,0,4,4,0,4,0,4,0,0,0,0,2,0,0,0,0,
    8,0,0,0,0]
private def count2Part5 : Array ℕ := #[0,4,2,4,0,0,2,0,2,0,0,0,2,8,0,0,4,0,2,0,0,0,0,2,0,8,0,
    4,0,0,0,4]
private def count2Part6 : Array ℕ := #[2,0,0,0,2,0,0,0,0,4,0,0,0,0,2,4,0,0,2,0,4,0,0,4,0,0,4,
    0,0,0,2,0]
private def count2Part7 : Array ℕ := #[0,0,0,0,0,0,0,4,2,8,0,4,0,0,2,0,0,0,2,0,0,8,0,4,0,0,0,
    0,0,4,0,2]
private def count2Part8 : Array ℕ := #[2,0,0,0,4,4,0,0,0,0,0,0,2,0,2,0,0,0,0,4,2,4,4,0,0,8,0,
    4,0,0,0,4]
private def count2Part9 : Array ℕ := #[0,0,0,4,0,0,0,0,0,0,2,0,0,4,4,0,0,0,2,0,0,0,2,8,0,0,0,
    0,2,0,0,0]
private def count2Part10 : Array ℕ := #[0,0,0,4,0,4,0,4,0,0,2,0,0,4,0,0,0,4,0,0,0,0,0,0,0,4,2,
    8,2,0,4,0]
private def count2Part11 : Array ℕ := #[2,8,0,0,0,4,0,0,0,0,0,0,0,0,0,2,4,0,0,8,0,0,0,4,4,0,0,
    0,4,0,0,4]
private def count2Part12 : Array ℕ := #[0,4,0,0,0,0,0,0,4,4,0,0,2,0,0,0,0,0,4,4,0,0,0,0,2,0,0,
    0,0,4,0,4]
private def count2Part13 : Array ℕ := #[4,0,0,0,0,4,4,0,0,8,0,0,0,0,0,4,0,0,0,0,0,8,2,0,0,0,2,
    0,0,4,0,0]
private def count2Part14 : Array ℕ := #[2,0,0,0,4,0,0,0,0,0,0,0,2,0,2,4,0,4,0,8,0,0,0,4,0,0,0,
    0,0,4,0,0]
private def count2Part15 : Array ℕ := #[0,0,0,0,0,4,2,0,4,0,2,8,0,0,0,4,0,0,2,0,4,0,0,0,0,0,4,
    4,2,0,0,2]
private def count2Part16 : Array ℕ := #[0,4,0,0,0,0,4,0,0,8,0,4,0,0,0,0,0,0,4,0,4,0,0,0,4,4,0,
    0,2,4,0,0]
private def count2Part17 : Array ℕ := #[0,0,2,0,0,0,0,4,0,4,0,4,0,8,0,0,0,0,0,8,0,0,0,4,0,0,0,
    0,0,0,0,4]
private def count2Part18 : Array ℕ := #[2,0,4,0,0,0,0,4,0,0,2,0,0,0,4,0,2,0,0,0,0,4,2,0,2,0,0,
    4,0,8,2,0]
private def count2Part19 : Array ℕ := #[0,0,4,0,0,4,0,0,0,0,0,0,2,4,0,8,0,0,0,0,0,0,0,0,4,4,0,
    0,0,0,4,0]
private def count2Part20 : Array ℕ := #[0,0,0,0,0,0,2,4,0,0,0,4,2,0,0,4,4,0,0,0,0,4,0,0,0,0,2,
    4,4,0,0,0]
private def count2Part21 : Array ℕ := #[2,0,0,4,0,0,0,0,0,0,2,0,0,0,0,0,0,0,2,4,0,4,0,8,0,4,4,
    0,0,8,0,0]
private def count2Part22 : Array ℕ := #[0,4,0,8,0,0,0,0,2,0,0,4,4,0,2,0,0,0,0,0,0,0,0,0,2,0,0,
    0,0,0,0,2]
private def count2Part23 : Array ℕ := #[0,8,2,0,0,0,0,8,0,0,0,0,0,0,0,4,0,8,0,0,0,0,0,0,2,8,0,
    0,0,0,4,4]
private def count2Part24 : Array ℕ := #[0,0,4,4,0,0,0,0,0,0,0,0,0,0,4,0,0,8,0,4,0,0,0,0,0,4,0,
    0,0,0,0,0]
private def count2Part25 : Array ℕ := #[0,0,0,0,0,8,4,4,2,0,2,0,4,0,0,0,0,4,0,0,2,0,2,0,0,0,0,
    4,2,0,4,4]
private def count2Part26 : Array ℕ := #[0,8,0,0,4,0,0,0,2,0,0,4,0,8,0,0,0,0,0,8,2,0,0,0,2,0,2,
    0,0,0,2,4]
private def count2Part27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,8,2,4,0,0,0,0,2,0,0,4,2,0,0,0,0,
    4,0,0,0,0]
private def count2Part28 : Array ℕ := #[4,4,4,0,0,0,0,0,0,8,0,0,4,0,0,0,0,0,0,0,0,0,0,0,4,4,4,
    0,0,4,0,4]
private def count2Part29 : Array ℕ := #[2,0,0,4,4,0,0,8,0,0,0,0,0,0,2,4,0,0,2,0,4,0,4,0,0,0,0,
    4,0,0,0,0]
private def count2Part30 : Array ℕ := #[2,0,0,0,0,0,2,0,0,0,0,4,0,4,0,0,0,8,0,0,0,4,0,8,0,0,0,
    0,0,0,2,4]
private def count2Part31 : Array ℕ := #[4,0,0,0,2,4,0,0,0,8,0,0,0,0,0,0,0,0,0,0,2,8,0,4,0,4,0,
    0,2,0,0,2]
private def count2 (n : ℕ) : ℕ := ((#[count2Part0,count2Part1,count2Part2,count2Part3,
    count2Part4,count2Part5,count2Part6,
    count2Part7,count2Part8,count2Part9,count2Part10,count2Part11,count2Part12,
    count2Part13,count2Part14,count2Part15,count2Part16,count2Part17,count2Part18,
    count2Part19,count2Part20,count2Part21,count2Part22,count2Part23,count2Part24,
    count2Part25,count2Part26,count2Part27,count2Part28,count2Part29,count2Part30,
    count2Part31] : Array (Array ℕ))[n/32]!).getD (n%32) 0
private def tab (j : Fin 3) (a : Level) := (![count0,count1,count2]: Fin 3 → ℕ → ℕ) j a.val
private def part (j : Fin 3) (n u : ℕ) := ((List.range 32).filter fun i => let r:=32*u+i; decide
    (r<n ∧ (r^2+k j)%n=(t j*r)%n)).length
private def coverN (j : Fin 3) (n : ℕ) := ∑ u:Fin 32,part j n u.val
private lemma c0at0 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (0+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at32 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (32+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at64 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (64+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at96 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (96+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at128 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (128+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at160 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (160+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at192 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (192+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at224 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (224+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at256 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (256+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at288 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (288+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at320 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (320+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at352 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (352+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at384 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (384+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at416 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (416+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at448 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (448+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at480 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (480+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at512 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (512+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at544 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (544+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at576 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (576+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at608 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (608+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at640 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (640+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at672 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (672+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at704 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (704+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at736 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (736+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at768 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (768+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at800 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (800+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at832 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (832+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at864 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (864+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at896 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (896+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at928 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (928+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at960 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (960+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c0at992 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (992+i.val)
    (solutions 0 (modN a)).card=tab 0 a := by decide +kernel
private lemma c1at0 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (0+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at32 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (32+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at64 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (64+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at96 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (96+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at128 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (128+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at160 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (160+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at192 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (192+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at224 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (224+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at256 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (256+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at288 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (288+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at320 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (320+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at352 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (352+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at384 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (384+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at416 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (416+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at448 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (448+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at480 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (480+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at512 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (512+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at544 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (544+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at576 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (576+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at608 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (608+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at640 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (640+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at672 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (672+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at704 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (704+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at736 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (736+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at768 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (768+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at800 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (800+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at832 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (832+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at864 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (864+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at896 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (896+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at928 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (928+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at960 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (960+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c1at992 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (992+i.val)
    (solutions 1 (modN a)).card=tab 1 a := by decide +kernel
private lemma c2at0 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (0+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at32 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (32+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at64 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (64+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at96 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (96+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at128 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (128+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at160 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (160+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at192 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (192+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at224 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (224+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at256 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (256+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at288 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (288+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at320 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (320+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at352 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (352+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at384 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (384+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at416 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (416+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at448 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (448+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at480 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (480+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at512 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (512+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at544 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (544+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at576 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (576+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at608 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (608+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at640 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (640+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at672 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (672+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at704 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (704+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at736 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (736+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at768 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (768+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at800 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (800+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at832 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (832+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at864 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (864+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at896 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (896+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at928 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (928+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at960 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (960+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma c2at992 : ∀ i:Fin 32,let a:=Fin.ofNat 1024 (992+i.val)
    (solutions 2 (modN a)).card=tab 2 a := by decide +kernel
private lemma countEq (j : Fin 3) (a : Level) : cnt j a=tab j a := by
  let _ : NeZero (modN a) := ⟨by unfold modN; omega⟩
  rw [cnt,Nat.card_congr (equiv j (modN a)),Nat.card_eq_fintype_card,Fintype.card_coe]
  fin_cases j
  · by_cases h0:a.val<32
    · let i:Fin 32:=⟨a.val-0,by omega⟩
      have e:a=Fin.ofNat 1024 (0+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at0 i
    by_cases h32:a.val<64
    · let i:Fin 32:=⟨a.val-32,by omega⟩
      have e:a=Fin.ofNat 1024 (32+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at32 i
    by_cases h64:a.val<96
    · let i:Fin 32:=⟨a.val-64,by omega⟩
      have e:a=Fin.ofNat 1024 (64+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at64 i
    by_cases h96:a.val<128
    · let i:Fin 32:=⟨a.val-96,by omega⟩
      have e:a=Fin.ofNat 1024 (96+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at96 i
    by_cases h128:a.val<160
    · let i:Fin 32:=⟨a.val-128,by omega⟩
      have e:a=Fin.ofNat 1024 (128+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at128 i
    by_cases h160:a.val<192
    · let i:Fin 32:=⟨a.val-160,by omega⟩
      have e:a=Fin.ofNat 1024 (160+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at160 i
    by_cases h192:a.val<224
    · let i:Fin 32:=⟨a.val-192,by omega⟩
      have e:a=Fin.ofNat 1024 (192+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at192 i
    by_cases h224:a.val<256
    · let i:Fin 32:=⟨a.val-224,by omega⟩
      have e:a=Fin.ofNat 1024 (224+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at224 i
    by_cases h256:a.val<288
    · let i:Fin 32:=⟨a.val-256,by omega⟩
      have e:a=Fin.ofNat 1024 (256+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at256 i
    by_cases h288:a.val<320
    · let i:Fin 32:=⟨a.val-288,by omega⟩
      have e:a=Fin.ofNat 1024 (288+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at288 i
    by_cases h320:a.val<352
    · let i:Fin 32:=⟨a.val-320,by omega⟩
      have e:a=Fin.ofNat 1024 (320+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at320 i
    by_cases h352:a.val<384
    · let i:Fin 32:=⟨a.val-352,by omega⟩
      have e:a=Fin.ofNat 1024 (352+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at352 i
    by_cases h384:a.val<416
    · let i:Fin 32:=⟨a.val-384,by omega⟩
      have e:a=Fin.ofNat 1024 (384+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at384 i
    by_cases h416:a.val<448
    · let i:Fin 32:=⟨a.val-416,by omega⟩
      have e:a=Fin.ofNat 1024 (416+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at416 i
    by_cases h448:a.val<480
    · let i:Fin 32:=⟨a.val-448,by omega⟩
      have e:a=Fin.ofNat 1024 (448+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at448 i
    by_cases h480:a.val<512
    · let i:Fin 32:=⟨a.val-480,by omega⟩
      have e:a=Fin.ofNat 1024 (480+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at480 i
    by_cases h512:a.val<544
    · let i:Fin 32:=⟨a.val-512,by omega⟩
      have e:a=Fin.ofNat 1024 (512+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at512 i
    by_cases h544:a.val<576
    · let i:Fin 32:=⟨a.val-544,by omega⟩
      have e:a=Fin.ofNat 1024 (544+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at544 i
    by_cases h576:a.val<608
    · let i:Fin 32:=⟨a.val-576,by omega⟩
      have e:a=Fin.ofNat 1024 (576+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at576 i
    by_cases h608:a.val<640
    · let i:Fin 32:=⟨a.val-608,by omega⟩
      have e:a=Fin.ofNat 1024 (608+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at608 i
    by_cases h640:a.val<672
    · let i:Fin 32:=⟨a.val-640,by omega⟩
      have e:a=Fin.ofNat 1024 (640+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at640 i
    by_cases h672:a.val<704
    · let i:Fin 32:=⟨a.val-672,by omega⟩
      have e:a=Fin.ofNat 1024 (672+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at672 i
    by_cases h704:a.val<736
    · let i:Fin 32:=⟨a.val-704,by omega⟩
      have e:a=Fin.ofNat 1024 (704+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at704 i
    by_cases h736:a.val<768
    · let i:Fin 32:=⟨a.val-736,by omega⟩
      have e:a=Fin.ofNat 1024 (736+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at736 i
    by_cases h768:a.val<800
    · let i:Fin 32:=⟨a.val-768,by omega⟩
      have e:a=Fin.ofNat 1024 (768+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at768 i
    by_cases h800:a.val<832
    · let i:Fin 32:=⟨a.val-800,by omega⟩
      have e:a=Fin.ofNat 1024 (800+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at800 i
    by_cases h832:a.val<864
    · let i:Fin 32:=⟨a.val-832,by omega⟩
      have e:a=Fin.ofNat 1024 (832+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at832 i
    by_cases h864:a.val<896
    · let i:Fin 32:=⟨a.val-864,by omega⟩
      have e:a=Fin.ofNat 1024 (864+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at864 i
    by_cases h896:a.val<928
    · let i:Fin 32:=⟨a.val-896,by omega⟩
      have e:a=Fin.ofNat 1024 (896+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at896 i
    by_cases h928:a.val<960
    · let i:Fin 32:=⟨a.val-928,by omega⟩
      have e:a=Fin.ofNat 1024 (928+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at928 i
    by_cases h960:a.val<992
    · let i:Fin 32:=⟨a.val-960,by omega⟩
      have e:a=Fin.ofNat 1024 (960+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c0at960 i
    let i:Fin 32:=⟨a.val-992,by omega⟩
    have e:a=Fin.ofNat 1024 (992+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
    rw [e]; exact c0at992 i
  · by_cases h0:a.val<32
    · let i:Fin 32:=⟨a.val-0,by omega⟩
      have e:a=Fin.ofNat 1024 (0+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at0 i
    by_cases h32:a.val<64
    · let i:Fin 32:=⟨a.val-32,by omega⟩
      have e:a=Fin.ofNat 1024 (32+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at32 i
    by_cases h64:a.val<96
    · let i:Fin 32:=⟨a.val-64,by omega⟩
      have e:a=Fin.ofNat 1024 (64+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at64 i
    by_cases h96:a.val<128
    · let i:Fin 32:=⟨a.val-96,by omega⟩
      have e:a=Fin.ofNat 1024 (96+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at96 i
    by_cases h128:a.val<160
    · let i:Fin 32:=⟨a.val-128,by omega⟩
      have e:a=Fin.ofNat 1024 (128+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at128 i
    by_cases h160:a.val<192
    · let i:Fin 32:=⟨a.val-160,by omega⟩
      have e:a=Fin.ofNat 1024 (160+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at160 i
    by_cases h192:a.val<224
    · let i:Fin 32:=⟨a.val-192,by omega⟩
      have e:a=Fin.ofNat 1024 (192+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at192 i
    by_cases h224:a.val<256
    · let i:Fin 32:=⟨a.val-224,by omega⟩
      have e:a=Fin.ofNat 1024 (224+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at224 i
    by_cases h256:a.val<288
    · let i:Fin 32:=⟨a.val-256,by omega⟩
      have e:a=Fin.ofNat 1024 (256+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at256 i
    by_cases h288:a.val<320
    · let i:Fin 32:=⟨a.val-288,by omega⟩
      have e:a=Fin.ofNat 1024 (288+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at288 i
    by_cases h320:a.val<352
    · let i:Fin 32:=⟨a.val-320,by omega⟩
      have e:a=Fin.ofNat 1024 (320+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at320 i
    by_cases h352:a.val<384
    · let i:Fin 32:=⟨a.val-352,by omega⟩
      have e:a=Fin.ofNat 1024 (352+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at352 i
    by_cases h384:a.val<416
    · let i:Fin 32:=⟨a.val-384,by omega⟩
      have e:a=Fin.ofNat 1024 (384+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at384 i
    by_cases h416:a.val<448
    · let i:Fin 32:=⟨a.val-416,by omega⟩
      have e:a=Fin.ofNat 1024 (416+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at416 i
    by_cases h448:a.val<480
    · let i:Fin 32:=⟨a.val-448,by omega⟩
      have e:a=Fin.ofNat 1024 (448+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at448 i
    by_cases h480:a.val<512
    · let i:Fin 32:=⟨a.val-480,by omega⟩
      have e:a=Fin.ofNat 1024 (480+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at480 i
    by_cases h512:a.val<544
    · let i:Fin 32:=⟨a.val-512,by omega⟩
      have e:a=Fin.ofNat 1024 (512+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at512 i
    by_cases h544:a.val<576
    · let i:Fin 32:=⟨a.val-544,by omega⟩
      have e:a=Fin.ofNat 1024 (544+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at544 i
    by_cases h576:a.val<608
    · let i:Fin 32:=⟨a.val-576,by omega⟩
      have e:a=Fin.ofNat 1024 (576+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at576 i
    by_cases h608:a.val<640
    · let i:Fin 32:=⟨a.val-608,by omega⟩
      have e:a=Fin.ofNat 1024 (608+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at608 i
    by_cases h640:a.val<672
    · let i:Fin 32:=⟨a.val-640,by omega⟩
      have e:a=Fin.ofNat 1024 (640+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at640 i
    by_cases h672:a.val<704
    · let i:Fin 32:=⟨a.val-672,by omega⟩
      have e:a=Fin.ofNat 1024 (672+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at672 i
    by_cases h704:a.val<736
    · let i:Fin 32:=⟨a.val-704,by omega⟩
      have e:a=Fin.ofNat 1024 (704+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at704 i
    by_cases h736:a.val<768
    · let i:Fin 32:=⟨a.val-736,by omega⟩
      have e:a=Fin.ofNat 1024 (736+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at736 i
    by_cases h768:a.val<800
    · let i:Fin 32:=⟨a.val-768,by omega⟩
      have e:a=Fin.ofNat 1024 (768+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at768 i
    by_cases h800:a.val<832
    · let i:Fin 32:=⟨a.val-800,by omega⟩
      have e:a=Fin.ofNat 1024 (800+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at800 i
    by_cases h832:a.val<864
    · let i:Fin 32:=⟨a.val-832,by omega⟩
      have e:a=Fin.ofNat 1024 (832+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at832 i
    by_cases h864:a.val<896
    · let i:Fin 32:=⟨a.val-864,by omega⟩
      have e:a=Fin.ofNat 1024 (864+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at864 i
    by_cases h896:a.val<928
    · let i:Fin 32:=⟨a.val-896,by omega⟩
      have e:a=Fin.ofNat 1024 (896+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at896 i
    by_cases h928:a.val<960
    · let i:Fin 32:=⟨a.val-928,by omega⟩
      have e:a=Fin.ofNat 1024 (928+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at928 i
    by_cases h960:a.val<992
    · let i:Fin 32:=⟨a.val-960,by omega⟩
      have e:a=Fin.ofNat 1024 (960+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c1at960 i
    let i:Fin 32:=⟨a.val-992,by omega⟩
    have e:a=Fin.ofNat 1024 (992+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
    rw [e]; exact c1at992 i
  · by_cases h0:a.val<32
    · let i:Fin 32:=⟨a.val-0,by omega⟩
      have e:a=Fin.ofNat 1024 (0+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at0 i
    by_cases h32:a.val<64
    · let i:Fin 32:=⟨a.val-32,by omega⟩
      have e:a=Fin.ofNat 1024 (32+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at32 i
    by_cases h64:a.val<96
    · let i:Fin 32:=⟨a.val-64,by omega⟩
      have e:a=Fin.ofNat 1024 (64+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at64 i
    by_cases h96:a.val<128
    · let i:Fin 32:=⟨a.val-96,by omega⟩
      have e:a=Fin.ofNat 1024 (96+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at96 i
    by_cases h128:a.val<160
    · let i:Fin 32:=⟨a.val-128,by omega⟩
      have e:a=Fin.ofNat 1024 (128+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at128 i
    by_cases h160:a.val<192
    · let i:Fin 32:=⟨a.val-160,by omega⟩
      have e:a=Fin.ofNat 1024 (160+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at160 i
    by_cases h192:a.val<224
    · let i:Fin 32:=⟨a.val-192,by omega⟩
      have e:a=Fin.ofNat 1024 (192+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at192 i
    by_cases h224:a.val<256
    · let i:Fin 32:=⟨a.val-224,by omega⟩
      have e:a=Fin.ofNat 1024 (224+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at224 i
    by_cases h256:a.val<288
    · let i:Fin 32:=⟨a.val-256,by omega⟩
      have e:a=Fin.ofNat 1024 (256+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at256 i
    by_cases h288:a.val<320
    · let i:Fin 32:=⟨a.val-288,by omega⟩
      have e:a=Fin.ofNat 1024 (288+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at288 i
    by_cases h320:a.val<352
    · let i:Fin 32:=⟨a.val-320,by omega⟩
      have e:a=Fin.ofNat 1024 (320+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at320 i
    by_cases h352:a.val<384
    · let i:Fin 32:=⟨a.val-352,by omega⟩
      have e:a=Fin.ofNat 1024 (352+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at352 i
    by_cases h384:a.val<416
    · let i:Fin 32:=⟨a.val-384,by omega⟩
      have e:a=Fin.ofNat 1024 (384+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at384 i
    by_cases h416:a.val<448
    · let i:Fin 32:=⟨a.val-416,by omega⟩
      have e:a=Fin.ofNat 1024 (416+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at416 i
    by_cases h448:a.val<480
    · let i:Fin 32:=⟨a.val-448,by omega⟩
      have e:a=Fin.ofNat 1024 (448+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at448 i
    by_cases h480:a.val<512
    · let i:Fin 32:=⟨a.val-480,by omega⟩
      have e:a=Fin.ofNat 1024 (480+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at480 i
    by_cases h512:a.val<544
    · let i:Fin 32:=⟨a.val-512,by omega⟩
      have e:a=Fin.ofNat 1024 (512+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at512 i
    by_cases h544:a.val<576
    · let i:Fin 32:=⟨a.val-544,by omega⟩
      have e:a=Fin.ofNat 1024 (544+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at544 i
    by_cases h576:a.val<608
    · let i:Fin 32:=⟨a.val-576,by omega⟩
      have e:a=Fin.ofNat 1024 (576+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at576 i
    by_cases h608:a.val<640
    · let i:Fin 32:=⟨a.val-608,by omega⟩
      have e:a=Fin.ofNat 1024 (608+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at608 i
    by_cases h640:a.val<672
    · let i:Fin 32:=⟨a.val-640,by omega⟩
      have e:a=Fin.ofNat 1024 (640+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at640 i
    by_cases h672:a.val<704
    · let i:Fin 32:=⟨a.val-672,by omega⟩
      have e:a=Fin.ofNat 1024 (672+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at672 i
    by_cases h704:a.val<736
    · let i:Fin 32:=⟨a.val-704,by omega⟩
      have e:a=Fin.ofNat 1024 (704+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at704 i
    by_cases h736:a.val<768
    · let i:Fin 32:=⟨a.val-736,by omega⟩
      have e:a=Fin.ofNat 1024 (736+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at736 i
    by_cases h768:a.val<800
    · let i:Fin 32:=⟨a.val-768,by omega⟩
      have e:a=Fin.ofNat 1024 (768+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at768 i
    by_cases h800:a.val<832
    · let i:Fin 32:=⟨a.val-800,by omega⟩
      have e:a=Fin.ofNat 1024 (800+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at800 i
    by_cases h832:a.val<864
    · let i:Fin 32:=⟨a.val-832,by omega⟩
      have e:a=Fin.ofNat 1024 (832+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at832 i
    by_cases h864:a.val<896
    · let i:Fin 32:=⟨a.val-864,by omega⟩
      have e:a=Fin.ofNat 1024 (864+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at864 i
    by_cases h896:a.val<928
    · let i:Fin 32:=⟨a.val-896,by omega⟩
      have e:a=Fin.ofNat 1024 (896+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at896 i
    by_cases h928:a.val<960
    · let i:Fin 32:=⟨a.val-928,by omega⟩
      have e:a=Fin.ofNat 1024 (928+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at928 i
    by_cases h960:a.val<992
    · let i:Fin 32:=⟨a.val-960,by omega⟩
      have e:a=Fin.ofNat 1024 (960+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
      rw [e]; exact c2at960 i
    let i:Fin 32:=⟨a.val-992,by omega⟩
    have e:a=Fin.ofNat 1024 (992+i.val) := by apply Fin.ext; dsimp [i,Fin.ofNat]; omega
    rw [e]; exact c2at992 i
/-- **Subset profile.** For counts `c`, `profile c a` encodes which of the three orders have a
positive count at level `a`, as the binary number with digits $[c_0>0],[c_1>0],[c_2>0]$. -/
public def profile (c : Fin 3 → Level → ℕ) (a : Level) := (if c 0 a>0 then 4 else 0)+(if c 1 a>0
    then 2 else 0)+(if c 2 a>0 then 1 else 0)
/-- **Triples at a level.** `total c a` is the product of the three counts at level `a`. -/
public def total (c : Fin 3 → Level → ℕ) (a : Level) := c 0 a*c 1 a*c 2 a
/-- **Profile census.** The numbers of levels with profiles $0,\dots,7$:
$349,128,136,71,146,92,68,34$. -/
public def amounts : Fin 8 → ℕ := ![349,128,136,71,146,92,68,34]
end
end GrossCyclicIdeals
open GrossCyclicIdeals

/-- **Common cyclic quotients of three imaginary quadratic orders through 1024.**
For the quadratic integer rings of discriminants $-15,-20,-23$, a cyclic additive
quotient of order $N$ corresponds to a root modulo $N$ of $X^2-X+4$, $X^2+5$ and
$X^2-X+6$, respectively. For $1\le N\le1024$ the counts of levels admitting quotients in
exactly the subsets $\varnothing,\{3\},\{2\},\{2,3\},\{1\},\{1,3\},\{1,2\},\{1,2,3\}$
are $349,128,136,71,146,92,68,34$. The largest common level is 1021. Altogether there
are 765 triples of ideals at a common level; the largest contribution is 128, attained
only at 282 and 1002, with $4,4,8$ ideals respectively.

Source: B. H. Gross, *Heegner points and representation theory*, in *Heegner Points and Rankin
L-Series*, ed. H. Darmon and S.-W. Zhang, MSRI Publications 49, Cambridge University Press,
2004, pp. 37–65, DOI 10.1017/CBO9780511756375.005. In the author's preprint:
[§1, “Heegner points on X₀(N)”, pp. 3–4](https://people.math.harvard.edu/~gross/preprints/heegner.pdf#page=3). -/
public theorem common_cyclic_quotients_of_three_imaginary_quadratic_orders_through_1024 :
    (∀ (j:Fin 3) (n:ℕ) [NeZero n],Nonempty (Ideals j n ≃ ↥(solutions j n))) ∧
    (∀ k:Fin 8,(Finset.univ.filter fun a:Level => profile cnt a=k.val).card=amounts k) ∧
    (∀ a:Level,profile cnt a=7 → modN a≤1021) ∧ profile cnt 1020=7 ∧
    (∑ a:Level,total cnt a)=765 ∧ (∀ a:Level,total cnt a≤128) ∧
    (∀ a:Level,total cnt a=128 ↔ modN a=282 ∨ modN a=1002) ∧
    (∀ a:Level,total cnt a=128 → (cnt 0 a,cnt 1 a,cnt 2 a)=(4,4,8)) := by
  refine ⟨fun j n _ => ⟨equiv j n⟩,?_⟩
  have h:cnt=tab := funext fun j => funext (countEq j)
  rw [h]; decide +kernel
end MetaMathlibExt
