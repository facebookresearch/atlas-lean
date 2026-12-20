/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-! # Frobenius acting on the complex roots of a rational polynomial -/

namespace MetaMathlibExt
open Polynomial NumberField Ideal Module Equiv
open scoped NumberField Pointwise
private lemma fixed {p : ℕ} [Fact p.Prime] {T : Type*} [Field T] (j : ZMod p →+* T) (a : T) :
    a^p=a ↔ a∈j.range := by
  let F : (ZMod p)[X] := X^p-X
  have sp : F.Splits := by simpa [F] using FiniteField.splits_X_pow_card_sub_X (K:=ZMod p) p
  have nz : F≠0 := X_pow_sub_X_ne_zero (Fact.out : Nat.Prime p).one_lt
  constructor
  · intro H; apply sp.mem_range_of_isRoot nz
    simpa [F,Polynomial.IsRoot] using sub_eq_zero.mpr H
  · rintro ⟨b,rfl⟩; rw [← map_pow,ZMod.pow_card]
open Classical in
private lemma frob {F : ℤ[X]} (hm : F.Monic) (p : ℕ) [Fact p.Prime]
    (hsep : (F.map (Int.castRingHom (ZMod p))).Separable)
    (sep : (F.map (Int.castRingHom ℚ)).Separable) :
    let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField
    letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    let h := F.map (Int.castRingHom (ZMod p))
    ∃ (Q : Ideal (𝓞 L)) (g : f.Gal), Q.IsMaximal ∧ Q.LiesOver (span {(p:ℤ)}) ∧ IsArithFrobAt ℤ g Q ∧
      let π := Gal.galActionHom f ℂ g
      Fintype.card (Function.fixedPoints π)=Fintype.card {b : ZMod p // h.IsRoot b} ∧
      (∀ n : ℕ, h ∣ X^(p^n)-X → π^n=1) := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _ : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let _ := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let P := span {(p:ℤ)}; let _ := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q,M,LO⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let _ := M; let _ := LO; let _ := M.isPrime; let _ := Ideal.Quotient.field Q
  let T := 𝓞 L ⧸ Q; let m := Ideal.Quotient.mk Q; have ov := Q.over_def P
  have nz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap ov.le
    intro h; rw [h] at hp; simp [P,Ideal.map_span,NeZero.ne p] at hp
  obtain ⟨g,H⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G Q
  refine ⟨Q,g,M,LO,H,?_⟩
  let j : ZMod p →+* T :=
    (algebraMap (ℤ ⧸ P) T).comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  let _ : Algebra (ZMod p) T := j.toAlgebra
  let h := F.map (Int.castRingHom (ZMod p)); let hO := F.map (algebraMap ℤ (𝓞 L))
  let π := Gal.galActionHom f ℂ g
  let e := Gal.rootsEquivRootsAux f ℂ
  have evalL (z : f.rootSet ℂ) : aeval ((e.symm z).val) F=0 := by
    rw [← aeval_map_algebraMap ℚ]; exact aeval_eq_zero_of_mem_rootSet (e.symm z).property
  let u (z : f.rootSet ℂ) : 𝓞 L := ⟨_,F,hm,evalL z⟩
  have mem (z : f.rootSet ℂ) : u z∈hO.roots := by
    apply (mem_roots (hm.map _).ne_zero).mpr
    apply IsFractionRing.injective (𝓞 L) L; rw [map_zero,eval_map,hom_eval₂]; exact evalL z
  have eq : hO.map m=h.map j := by
    simp only [hO,h,Polynomial.map_map]; congr 1; exact Subsingleton.elim _ _
  have pr : (hO.map m).Separable := eq ▸ hsep.map
  have no := Multiset.nodup_of_le (map_roots_le ((hm.map _).map _).ne_zero) (nodup_roots pr)
  have nod := Multiset.Nodup.of_map _ no
  let red (z : f.rootSet ℂ) := m (u z)
  have inj : Function.Injective red := by
    intro z v B; have b := (Multiset.nodup_map_iff_inj_on nod).mp no _ (mem z) _ (mem v) B
    exact e.symm.injective (Subtype.ext (congrArg (fun a : 𝓞 L ↦ (a:L)) b))
  have rv (z : f.rootSet ℂ) : (h.map j).IsRoot (red z) := by
    rw [← eq]; change (hO.map m).eval (m (u z))=0; rw [eval_map,eval₂_at_apply,
      (mem_roots (hm.map _).ne_zero |>.mp (mem z)),map_zero]
  let red' (z : f.rootSet ℂ) : h.rootSet T := ⟨red z,(mem_rootSet_of_ne (hm.map _).ne_zero).mpr (by
    rw [aeval_def,← eval_map]; exact rv z)⟩
  have cr : Fintype.card (f.rootSet ℂ)=F.natDegree :=
    (card_rootSet_eq_natDegree sep (IsAlgClosed.splits _)).trans (hm.natDegree_map _)
  have up : Fintype.card (h.rootSet T) ≤ F.natDegree := by
    simp only [rootSet_def,Finset.coe_sort_coe,Fintype.card_coe,aroots_def]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans_eq
      (((hm.map _).natDegree_map _).trans (hm.natDegree_map _)))
  have ri : Function.Injective red' := fun _ _ b ↦ inj (Subtype.ext_iff.mp b)
  have onto : Function.Surjective red' := ((Fintype.bijective_iff_injective_and_card red').mpr
    ⟨ri,Nat.le_antisymm (Fintype.card_le_of_injective red' ri) (cr ▸ up)⟩).2
  have card : Nat.card (ℤ ⧸ Q.under ℤ)=p := by
    rw [← ov,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  have key (z : f.rootSet ℂ) : red (π z)=red z^p := by
    have T : u (π z)=g • u z := by
      apply RingOfIntegers.ext; change ((e.symm (e _)).val:L)=_; rw [e.symm_apply_apply]; rfl
    change m (u (π z))=_; rw [T,← map_pow,Ideal.Quotient.eq,← card]; exact H (u z)
  let V := {z : ZMod p // h.IsRoot z}; let U := Function.fixedPoints π
  have lift (b : V) : ∃ z : U, red z.1=j b.1 := by
    have hh : j b.1∈h.rootSet T := (mem_rootSet_of_ne (hm.map _).ne_zero).mpr (by
      rw [aeval_def,← eval_map]; change (h.map j).eval (j b.1)=0
      rw [eval_map,eval₂_at_apply,b.property,map_zero])
    obtain ⟨z,B⟩ := onto ⟨_,hh⟩; have Z : red z=j b.1 := Subtype.ext_iff.mp B
    exact ⟨⟨z,inj ((key z).trans (Z ▸ (fixed j (j b.1)).mpr ⟨_,rfl⟩))⟩,Z⟩
  choose l hl using lift
  have bij : Function.Bijective l := by
    constructor
    · intro b c e; apply Subtype.ext; apply j.injective; rw [← hl,← hl,e]
    · intro z; have W : (red z.1)^p=red z.1 := (key z.1).symm.trans (congrArg red z.property)
      obtain ⟨a,A⟩ := (fixed j _).mp W; have R : h.IsRoot a := by
        apply j.injective; rw [map_zero,← eval₂_at_apply,← eval_map,A]; exact rv z.1
      refine ⟨⟨a,R⟩,Subtype.ext (inj ((hl ⟨a,R⟩).trans A))⟩
  refine ⟨(Fintype.card_congr (Equiv.ofBijective l bij)).symm,?_⟩
  intro n dvd; apply Equiv.ext; intro z; apply inj; change red ((π^n) z)=red z
  have N (n : ℕ) : red ((π^n) z)=red z^(p^n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',Perm.mul_apply,key,ih,← pow_mul,pow_succ]
  have E : ((X^(p^n)-X:(ZMod p)[X]).map j).IsRoot (red z) := (rv z).dvd (map_dvd j dvd)
  rw [N]; simpa [IsRoot,sub_eq_zero] using E

private abbrev sext {R : Type*} [Ring R] (x : R) := x^6+15*x^2+18*x-20
private abbrev quint11 {R : Type*} [Ring R] (x : R) := x^5+10*x^4+x^3+10*x^2+5*x+2
private lemma quintPower : quint11 (X:(ZMod 11)[X]) ∣ X^121-(8 + 9*X + 3*X^2 + X^3 + 4*X^4) := by
  let f := quint11 (X:(ZMod 11)[X]); let z := AdjoinRoot.root f
  have rel : 2 + 5*z + 10*z^2 + z^3 + 10*z^4 + z^5=0 := by
    have H := AdjoinRoot.mk_self (f:=f); simp only [f,quint11,map_pow,map_add,
      map_mul,map_ofNat,AdjoinRoot.mk_X] at H; linear_combination H
  have ch : (11:AdjoinRoot f)=0 := by
    simpa only [Nat.cast_ofNat,map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f)
      (CharP.cast_eq_zero
        ((ZMod 11)[X]) 11)
  have h3 : z^3=z^3 := by
    calc
      _ = (z^1)^2*z := by ring
      _ = _ := by ring
  have h7 : z^7=9*z + 4*z^2 + 7*z^3 := by
    calc
      _ = (z^3)^2*z := by ring
      _ = _ := by
        rw [h3]
        linear_combination (z + z^2)*rel+(- z - z^2 - 2*z^3 - z^4 - z^5 - z^6)*ch
  have h15 : z^15=10*z + 4*z^2 + 7*z^3 + 5*z^4 := by
    calc
      _ = (z^7)^2*z := by ring
      _ = _ := by
        rw [h7]
        linear_combination (6*z + 5*z^2)*rel+(- 2*z - 4*z^2 - z^3 + z^4 + 7*z^5 + 4*z^7)*ch
  have h30 : z^30=5 + 8*z + 9*z^2 + 8*z^3 + 3*z^4 := by
    calc
      _ = (z^15)^2 := by ring
      _ = _ := by
        rw [h15]
        linear_combination (3 + 5*z + 7*z^2 + 3*z^3)*rel+(- 1 - 3*z + 2*z^2 - 2*z^3 + 3*z^4 +
            6*z^5 + z^6 + 3*z^7 + 2*z^8)*ch
  have h60 : z^60=10 + 2*z + 4*z^2 + 8*z^3 + 10*z^4 := by
    calc
      _ = (z^30)^2 := by ring
      _ = _ := by
        rw [h30]
        linear_combination (2 + z + 2*z^2 + 9*z^3)*rel+(1 + 6*z + 11*z^2 + 16*z^3 + 13*z^4 +
            8*z^5 + 8*z^6 - 4*z^7)*ch
  have h121 : z^121=8 + 9*z + 3*z^2 + z^3 + 4*z^4 := by
    calc
      _ = (z^60)^2*z := by ring
      _ = _ := by
        rw [h60]
        linear_combination (7 + 6*z + 7*z^2 + 7*z^3 + z^4)*rel+(- 2 + 4*z - 7*z^2 - 3*z^3 -
            z^4 + 9*z^5 + z^6 + 6*z^7 + 13*z^8 + 9*z^9)*ch
  apply AdjoinRoot.mk_eq_zero.mp; change (AdjoinRoot.mk f) (X^121-(8 + 9*X + 3*X^2 + X^3 + 4*X^4))=0
  simp only [map_sub,map_pow,map_add,map_mul,map_ofNat,AdjoinRoot.mk_X]; exact
      sub_eq_zero.mpr h121
private lemma pow11 : sext (X:(ZMod 11)[X]) ∣ X^161051-(X) := by
  let f := sext (X:(ZMod 11)[X]); let z := AdjoinRoot.root f
  have rel : - 20 + 18*z + 15*z^2 + z^6=0 := by
    have H := AdjoinRoot.mk_self (f:=f); simp only [f,sext,map_pow,map_add,map_sub,
      map_mul,map_ofNat,AdjoinRoot.mk_X] at H; linear_combination H
  have ch : (11:AdjoinRoot f)=0 := by
    simpa only [Nat.cast_ofNat,map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f)
      (CharP.cast_eq_zero
        ((ZMod 11)[X]) 11)
  have h2 : z^2=z^2 := by
    calc
      _ = (z^1)^2 := by ring
      _ = _ := by ring
  have h4 : z^4=z^4 := by
    calc
      _ = (z^2)^2 := by ring
      _ = _ := by
        rw [h2]
        ring
  have h9 : z^9=9*z^3 + 4*z^4 + 7*z^5 := by
    calc
      _ = (z^4)^2*z := by ring
      _ = _ := by
        rw [h4]
        linear_combination (z^3)*rel+(z^3 - 2*z^4 - 2*z^5)*ch
  have h19 : z^19=1 + 8*z + 3*z^2 + 2*z^3 + 3*z^4 + 9*z^5 := by
    calc
      _ = (z^9)^2*z := by ring
      _ = _ := by
        rw [h9]
        linear_combination (5 + 6*z + 6*z^2 + 10*z^3 + z^4 + 5*z^5)*rel+(9 + 2*z - 6*z^2 -
            23*z^4 - 7*z^5 - 10*z^6 + 6*z^8 + 12*z^9 + 5*z^10 + 4*z^11)*ch
  have h39 : z^39=2 + 5*z + 4*z^2 + 7*z^3 + 3*z^4 + 9*z^5 := by
    calc
      _ = (z^19)^2*z := by ring
      _ = _ := by
        rw [h19]
        linear_combination (10 + 7*z + z^3 + 10*z^4 + 4*z^5)*rel+(18 - 4*z - 24*z^2 - 2*z^3 +
            21*z^4 - 7*z^5 - 14*z^6 + 9*z^7 + 6*z^8 + 4*z^9 + 4*z^10 + 7*z^11)*ch
  have h78 : z^78=7 + 6*z + 2*z^2 + 8*z^4 + 10*z^5 := by
    calc
      _ = (z^39)^2 := by ring
      _ = _ := by
        rw [h39]
        linear_combination (4 + 4*z + 3*z^2 + 10*z^3 + 4*z^4)*rel+(7 + 2*z - 3*z^2 + 14*z^3 -
            5*z^4 - 10*z^5 + 9*z^6 + 10*z^7 + 12*z^8 + 4*z^9 + 7*z^10)*ch
  have h157 : z^157=8 + z + 7*z^2 + 10*z^3 + 9*z^4 + 3*z^5 := by
    calc
      _ = (z^78)^2*z := by ring
      _ = _ := by
        rw [h78]
        linear_combination (7 + 5*z + 7*z^2 + 9*z^3 + 6*z^4 + z^5)*rel+(12 + 2*z + 2*z^2 +
            3*z^3 - 12*z^4 - 10*z^5 + 11*z^6 + 12*z^7 + 3*z^8 + 5*z^9 + 14*z^10 + 9*z^11)*ch
  have h314 : z^314=2 + 4*z + z^2 + 6*z^3 + z^4 + 4*z^5 := by
    calc
      _ = (z^157)^2 := by ring
      _ = _ := by
        rw [h157]
        linear_combination (9 + 2*z + 9*z^2 + 10*z^3 + 9*z^4)*rel+(22 - 10*z + 11*z^2 + 16*z^3
            + 7*z^4 - 10*z^5 + 8*z^6 + 20*z^7 + 12*z^8 + 4*z^9)*ch
  have h629 : z^629=7 + 3*z^2 := by
    calc
      _ = (z^314)^2*z := by ring
      _ = _ := by
        rw [h314]
        linear_combination (2 + 6*z + 9*z^2 + 5*z^3 + 8*z^4 + 5*z^5)*rel+(3 + 8*z + 5*z^2 -
            12*z^3 - 3*z^4 - 6*z^5 - 16*z^6 - z^7 + z^8 + 4*z^9 + z^11)*ch
  have h1258 : z^1258=5 + 9*z^2 + 9*z^4 := by
    calc
      _ = (z^629)^2 := by ring
      _ = _ := by
        rw [h629]
        linear_combination (4 + 3*z^2)*ch
  have h2516 : z^2516=9 + 10*z + 6*z^2 + 5*z^3 + z^4 := by
    calc
      _ = (z^1258)^2 := by ring
      _ = _ := by
        rw [h1258]
        linear_combination (8 + 4*z^2)*rel+(16 - 14*z + 4*z^2 - 7*z^3 + 10*z^4 + 14*z^6 + 7*z^8)*ch
  have h5032 : z^5032=7 + 10*z^2 + 9*z^3 + 7*z^4 + 3*z^5 := by
    calc
      _ = (z^2516)^2 := by ring
      _ = _ := by
        rw [h2516]
        linear_combination (4 + 10*z + z^2)*rel+(14 + 28*z - 2*z^2 + 3*z^3 + 12*z^4 + 7*z^5 +
            3*z^6)*ch
  have h10065 : z^10065=7 + 6*z + 8*z^2 + 4*z^3 + 7*z^4 + 2*z^5 := by
    calc
      _ = (z^5032)^2*z := by ring
      _ = _ := by
        rw [h5032]
        linear_combination (2 + 9*z + 10*z^2 + 4*z^3 + 9*z^4 + 9*z^5)*rel+(3 + 17*z - 9*z^3 +
            7*z^4 + 14*z^5 - 7*z^6 + 7*z^7 + 16*z^8 + 9*z^9 + 3*z^10)*ch
  have h20131 : z^20131=5 + 9*z + 2*z^3 + 4*z^4 + 10*z^5 := by
    calc
      _ = (z^10065)^2*z := by ring
      _ = _ := by
        rw [h10065]
        linear_combination (3 + 4*z + 10*z^3 + 6*z^4 + 4*z^5)*rel+(5 + 6*z - 3*z^2 + 26*z^3 +
            8*z^4 + 2*z^5 + z^6 + 8*z^7 + 8*z^8 + 5*z^9 + 2*z^10)*ch
  have h40262 : z^40262=6 + 8*z + 6*z^2 + 9*z^3 + 5*z^4 + 10*z^5 := by
    calc
      _ = (z^20131)^2 := by ring
      _ = _ := by
        rw [h20131]
        linear_combination (4 + 5*z + z^2 + 3*z^3 + z^4)*rel+(9 + 10*z - 5*z^2 - 2*z^3 + 2*z^4
            + 9*z^5 + 15*z^6 + z^7 + 5*z^8 + 7*z^9 + 9*z^10)*ch
  have h80525 : z^80525=3*z + 6*z^2 + 5*z^3 + 6*z^4 + 5*z^5 := by
    calc
      _ = (z^40262)^2*z := by ring
      _ = _ := by
        rw [h40262]
        linear_combination (z^2 + 7*z^3 + z^4 + z^5)*rel+(3*z + 10*z^2 + 23*z^3 + 7*z^4 +
            12*z^5 + 25*z^6 + 26*z^7 + 19*z^8 + 18*z^9 + 9*z^10 + 9*z^11)*ch
  have h161051 : z^161051=z := by
    calc
      _ = (z^80525)^2*z := by ring
      _ = _ := by
        rw [h80525]
        linear_combination (5*z + 10*z^2 + 9*z^3 + 5*z^4 + 3*z^5)*rel+(9*z + 10*z^2 - 6*z^3 -
            16*z^4 - 9*z^5 - 3*z^6 + 7*z^7 + 10*z^8 + 7*z^9 + 5*z^10 + 2*z^11)*ch
  apply AdjoinRoot.mk_eq_zero.mp; change (AdjoinRoot.mk f) (X^161051-(X))=0
  simp only [map_sub,map_pow,AdjoinRoot.mk_X]; exact
      sub_eq_zero.mpr h161051
private lemma pow13 : sext (X:(ZMod 13)[X]) ∣ X^2197-(X) := by
  let f := sext (X:(ZMod 13)[X]); let z := AdjoinRoot.root f
  have rel : - 20 + 18*z + 15*z^2 + z^6=0 := by
    have H := AdjoinRoot.mk_self (f:=f); simp only [f,sext,map_pow,map_add,map_sub,
      map_mul,map_ofNat,AdjoinRoot.mk_X] at H; linear_combination H
  have ch : (13:AdjoinRoot f)=0 := by
    simpa only [Nat.cast_ofNat,map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f)
      (CharP.cast_eq_zero
        ((ZMod 13)[X]) 13)
  have h2 : z^2=z^2 := by
    calc
      _ = (z^1)^2 := by ring
      _ = _ := by ring
  have h4 : z^4=z^4 := by
    calc
      _ = (z^2)^2 := by ring
      _ = _ := by
        rw [h2]
        ring
  have h8 : z^8=7*z^2 + 8*z^3 + 11*z^4 := by
    calc
      _ = (z^4)^2 := by ring
      _ = _ := by
        rw [h4]
        linear_combination (z^2)*rel+(z^2 - 2*z^3 - 2*z^4)*ch
  have h17 : z^17=4 + 4*z + 9*z^2 + 12*z^3 + 5*z^4 + 2*z^5 := by
    calc
      _ = (z^8)^2*z := by ring
      _ = _ := by
        rw [h8]
        linear_combination (8 + 10*z + 7*z^2 + 4*z^3)*rel+(12 + 4*z - 13*z^2 - 16*z^3 - 14*z^4
            - z^5 + 8*z^6 + 16*z^7 + 13*z^8 + 9*z^9)*ch
  have h34 : z^34=7 + 5*z + 11*z^2 + 8*z^3 + 12*z^4 + 4*z^5 := by
    calc
      _ = (z^17)^2 := by ring
      _ = _ := by
        rw [h17]
        linear_combination (8 + 8*z^2 + 7*z^3 + 4*z^4)*rel+(13 - 9*z + 9*z^2 + 12*z^3 + 3*z^4
            + 7*z^5 + 14*z^6 + 12*z^7 + 5*z^8 + z^9)*ch
  have h68 : z^68=9 + 12*z + 5*z^2 + 9*z^3 + z^4 + 2*z^5 := by
    calc
      _ = (z^34)^2 := by ring
      _ = _ := by
        rw [h34]
        linear_combination (11 + 7*z + 5*z^3 + 3*z^4)*rel+(20 - 9*z^2 + 16*z^3 + 26*z^4 +
            17*z^5 + 24*z^6 + 21*z^7 + 16*z^8 + 7*z^9 + z^10)*ch
  have h137 : z^137=9 + 11*z + 12*z^2 + 2*z^3 + 10*z^4 + 11*z^5 := by
    calc
      _ = (z^68)^2*z := by ring
      _ = _ := by
        rw [h68]
        linear_combination (5 + z + 12*z^2 + 11*z^3 + 4*z^4 + 4*z^5)*rel+(7 + 27*z^2 + 17*z^3
            - 2*z^4 + 7*z^5 + z^6 + 6*z^7 + 2*z^8 + 2*z^9)*ch
  have h274 : z^274=8 + z + 5*z^3 + 9*z^4 + 6*z^5 := by
    calc
      _ = (z^137)^2 := by ring
      _ = _ := by
        rw [h137]
        linear_combination (10 + 5*z + z^2 + 12*z^3 + 4*z^4)*rel+(21 + 9*z + 9*z^2 + 34*z^3 +
            16*z^4 + 16*z^5 + 32*z^6 + 23*z^7 + 11*z^8 + 16*z^9 + 9*z^10)*ch
  have h549 : z^549=2 + 7*z + 7*z^2 + 10*z^3 + 3*z^4 := by
    calc
      _ = (z^274)^2*z := by ring
      _ = _ := by
        rw [h274]
        linear_combination (4 + 4*z + 12*z^2 + 11*z^3 + 4*z^4 + 10*z^5)*rel+(6 + 5*z + 9*z^2 -
            5*z^3 - 17*z^4 + 9*z^5 - 10*z^6 - 9*z^7 + 6*z^8 + 10*z^9 + 8*z^10 + 2*z^11)*ch
  have h1098 : z^1098=10 + 11*z + 11*z^2 + 12*z^3 + z^4 := by
    calc
      _ = (z^549)^2 := by ring
      _ = _ := by
        rw [h549]
        linear_combination (12 + 8*z + 9*z^2)*rel+(18 - 3*z - 6*z^2 - 12*z^3 + 5*z^4 + 14*z^5
            + 10*z^6 + 4*z^7)*ch
  have h2197 : z^2197=z := by
    calc
      _ = (z^1098)^2*z := by ring
      _ = _ := by
        rw [h1098]
        linear_combination (10*z + 11*z^2 + z^3)*rel+(23*z + 20*z^2 + z^3 + 23*z^4 + 30*z^5 +
            22*z^6 + 12*z^7 + z^8)*ch
  apply AdjoinRoot.mk_eq_zero.mp; change (AdjoinRoot.mk f) (X^2197-(X))=0
  simp only [map_sub,map_pow,AdjoinRoot.mk_X]; exact
      sub_eq_zero.mpr h2197
private lemma pow17 : sext (X:(ZMod 17)[X]) ∣ X^4913-(X) := by
  let f := sext (X:(ZMod 17)[X]); let z := AdjoinRoot.root f
  have rel : - 20 + 18*z + 15*z^2 + z^6=0 := by
    have H := AdjoinRoot.mk_self (f:=f); simp only [f,sext,map_pow,map_add,map_sub,
      map_mul,map_ofNat,AdjoinRoot.mk_X] at H; linear_combination H
  have ch : (17:AdjoinRoot f)=0 := by
    simpa only [Nat.cast_ofNat,map_ofNat,map_zero] using congrArg (AdjoinRoot.mk f)
      (CharP.cast_eq_zero
        ((ZMod 17)[X]) 17)
  have h2 : z^2=z^2 := by
    calc
      _ = (z^1)^2 := by ring
      _ = _ := by ring
  have h4 : z^4=z^4 := by
    calc
      _ = (z^2)^2 := by ring
      _ = _ := by
        rw [h2]
        ring
  have h9 : z^9=3*z^3 + 16*z^4 + 2*z^5 := by
    calc
      _ = (z^4)^2*z := by ring
      _ = _ := by
        rw [h4]
        linear_combination (z^3)*rel+(z^3 - 2*z^4 - z^5)*ch
  have h19 : z^19=15 + 12*z + 9*z^2 + 11*z^3 + 14*z^4 + 8*z^5 := by
    calc
      _ = (z^9)^2*z := by ring
      _ = _ := by
        rw [h9]
        linear_combination (5 + 11*z^2 + 13*z^3 + 13*z^4 + 4*z^5)*rel+(5 - 6*z + 8*z^2 + 3*z^3
            - 9*z^4 - 21*z^5 - 16*z^6 - 3*z^7 + 5*z^8 + 15*z^9 + 3*z^10)*ch
  have h38 : z^38=9 + 3*z + 16*z^2 + 16*z^3 + 15*z^4 + 2*z^5 := by
    calc
      _ = (z^19)^2 := by ring
      _ = _ := by
        rw [h19]
        linear_combination (13 + 10*z + 15*z^2 + 3*z^3 + 13*z^4)*rel+(28 + 19*z + 19*z^2 +
            10*z^3 + 43*z^4 + 29*z^5 + 21*z^6 + 26*z^7 + 21*z^8 + 13*z^9 + 3*z^10)*ch
  have h76 : z^76=3 + 12*z + 7*z^2 + 3*z^3 + 13*z^4 + 6*z^5 := by
    calc
      _ = (z^38)^2 := by ring
      _ = _ := by
        rw [h38]
        linear_combination (8 + 9*z^3 + 4*z^4)*rel+(14 - 6*z + 10*z^2 + 33*z^3 + 31*z^4 +
            25*z^5 + 40*z^6 + 32*z^7 + 17*z^8 + 3*z^9)*ch
  have h153 : z^153=9 + 3*z + 4*z^2 + 8*z^3 + 8*z^4 := by
    calc
      _ = (z^76)^2*z := by ring
      _ = _ := by
        rw [h76]
        linear_combination (3 + 16*z + 9*z^2 + z^3 + 3*z^4 + 2*z^5)*rel+(3 + 16*z - 5*z^2 -
            12*z^3 + 5*z^4 + 10*z^5 + 18*z^6 + 17*z^7 + 9*z^8 + 12*z^9 + 9*z^10 + 2*z^11)*ch
  have h307 : z^307=13 + 13*z + 7*z^2 + 10*z^3 + 3*z^4 + 13*z^5 := by
    calc
      _ = (z^153)^2*z := by ring
      _ = _ := by
        rw [h153]
        linear_combination (10 + 9*z + 9*z^2 + 13*z^3)*rel+(11 + 4*z - 5*z^2 + 2*z^3 - 12*z^4
            + 6*z^6 + 7*z^7 + 7*z^8 + 3*z^9)*ch
  have h614 : z^614=5 + 8*z + 2*z^2 + 7*z^3 + 11*z^4 + 16*z^5 := by
    calc
      _ = (z^307)^2 := by ring
      _ = _ := by
        rw [h307]
        linear_combination (2 + 4*z + 14*z^2 + 10*z^3 + 16*z^4)*rel+(12 + 22*z + 31*z^2 +
            19*z^3 + 18*z^4 + 6*z^5 + 14*z^6 + 14*z^7 + 15*z^8 + 4*z^9 + 9*z^10)*ch
  have h1228 : z^1228=7 + 9*z + 5*z^2 + 8*z^3 + 6*z^4 + 13*z^5 := by
    calc
      _ = (z^614)^2 := by ring
      _ = _ := by
        rw [h614]
        linear_combination (11 + 14*z + 5*z^2 + 12*z^3 + z^4)*rel+(14 + 9*z - 14*z^2 + 2*z^3 -
            3*z^4 + 9*z^5 + 19*z^6 + 12*z^7 + 20*z^8 + 20*z^9 + 15*z^10)*ch
  have h2456 : z^2456=12 + 6*z + 9*z^2 + 11*z^3 + 4*z^4 + 3*z^5 := by
    calc
      _ = (z^1228)^2 := by ring
      _ = _ := by
        rw [h1228]
        linear_combination (16 + 5*z + 6*z^2 + 3*z^3 + 16*z^4)*rel+(21 - 4*z - 4*z^2 + 4*z^3 +
            25*z^4 + 2*z^5 + 6*z^6 + 13*z^7 + 14*z^8 + 9*z^9 + 9*z^10)*ch
  have h4913 : z^4913=z := by
    calc
      _ = (z^2456)^2*z := by ring
      _ = _ := by
        rw [h2456]
        linear_combination (9*z + 6*z^2 + 14*z^3 + 7*z^4 + 9*z^5)*rel+(19*z + 6*z^2 + 17*z^3 +
            10*z^4 + 9*z^5 + 3*z^6 + 5*z^7 + 8*z^8 + 4*z^9 + z^10)*ch
  apply AdjoinRoot.mk_eq_zero.mp; change (AdjoinRoot.mk f) (X^4913-(X))=0
  simp only [map_sub,map_pow,AdjoinRoot.mk_X]; exact
      sub_eq_zero.mpr h4913
private lemma qirr : Irreducible (quint11 (X:(ZMod 11)[X])) := by
  let g := quint11 (X:(ZMod 11)[X]); let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have deg : g.natDegree=5 := by dsimp [g,quint11]; compute_degree!
  have nz : g≠0 := by intro Z; rw [Z,natDegree_zero] at deg; contradiction
  have cop : IsCoprime g (X^121-X) := by
    let t : (ZMod 11)[X] := 8 + 9*X + 3*X^2 + X^3 + 4*X^4
    obtain ⟨k,K⟩ := quintPower; change X^121-t=g*k at K
    have H : IsCoprime g (t-X) := by
      dsimp [g,t,quint11]; have ch : (11:(ZMod 11)[X])=0 := CharP.cast_eq_zero _ 11
      use 9 + 3*X + 6*X^2 + 4*X^3,2 + 4*X + 4*X^2 + 8*X^3 + 10*X^4
      linear_combination (3 + 9*X + 17*X^2 + 17*X^3 + 31*X^4 + 19*X^5 + 11*X^6 + 8*X^7 + 4*X^8)*ch
    obtain ⟨a,b,H⟩ := H; use a-b*k,b; linear_combination H+b*K
  apply (irreducible_iff_lt_natDegree_lt nz (g.not_isUnit_of_natDegree_pos (by omega))).mpr
  intro b mon hd D; rw [Finset.mem_Ioc,deg] at hd
  obtain ⟨a,I,dv⟩ := WfDvdMonoid.exists_irreducible_factor (b.not_isUnit_of_natDegree_pos
      hd.1) mon.ne_zero
  have L := natDegree_le_of_dvd dv mon.ne_zero; have P := I.natDegree_pos
  have bound : a.natDegree≤2 := by omega
  have Z : a.natDegree∣2 := by interval_cases v : a.natDegree <;> decide
  have dd := (I.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n:=2)).mp Z
  exact I.not_isUnit (cop.isUnit_of_dvd' (dv.trans D) (by simpa [Nat.card_eq_fintype_card]
      using dd))
private lemma sixIrr : Irreducible (sext (X:ℚ[X])) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let F := sext (X:ℤ[X]); have M : F.Monic := by dsimp [F,sext]; monicity!
  have deg : F.natDegree=6 := by dsimp [F,sext]; compute_degree!
  have N : F≠1 := by intro Z; rw [Z,natDegree_one] at deg; contradiction
  have irr : Irreducible F := by
    apply (M.irreducible_iff_lt_natDegree_lt N).mpr; intro b mon hd ⟨c,C⟩
    have cn : c≠0 := by intro H; rw [H,mul_zero] at C; exact M.ne_zero C
    have d := natDegree_mul mon.ne_zero cn; rw [← C,deg] at d
    rw [Finset.mem_Ioc,deg] at hd; let j := Int.castRingHom (ZMod 11)
    have F11 : F.map j=(X+1)*quint11 X := by
      simp only [F,sext,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_mul,
        Polynomial.map_ofNat,Polynomial.map_X,quint11]; have ch : (11:(ZMod 11)[X])=0 :=
            CharP.cast_eq_zero _ 11
      linear_combination (- 2 + X - X^3 - X^4 - X^5)*ch
    have dv := dvd_mul_left (quint11 (X:(ZMod 11)[X])) (X+1)
    rw [← F11,C,Polynomial.map_mul] at dv
    have cm : c.Monic := by
      have t := M.leadingCoeff; rw [C,leadingCoeff_mul,mon.leadingCoeff,one_mul] at t; exact t
    have dg : (quint11 (X:(ZMod 11)[X])).natDegree=5 := by dsimp [quint11]; compute_degree!
    have db : b.natDegree=1 := by
      rcases qirr.prime.dvd_mul.mp dv with h|h
      · have H := natDegree_le_of_dvd h (mon.map j).ne_zero; rw [mon.natDegree_map,dg] at H; omega
      · have H := natDegree_le_of_dvd h (cm.map j).ne_zero; rw [cm.natDegree_map,dg] at H; omega
    let k := Int.castRingHom (ZMod 13); obtain ⟨z,Z⟩ := exists_root_of_natDegree_eq_one
        ((mon.natDegree_map k).trans db)
    have U : (F.map k).IsRoot z := Z.dvd (map_dvd k (show b∣F from ⟨c,C⟩))
    have obs : ∀ t : ZMod 13, sext t≠0 := by decide
    exact obs z (by simpa [F,sext,IsRoot] using U)
  simpa [F,sext] using (M.irreducible_iff_irreducible_map_fraction_map (K:=ℚ)).mp irr
private lemma sep11 : (sext (X:(ZMod 11)[X])).Separable := by
  have ch : (11:(ZMod 11)[X])=0 := CharP.cast_eq_zero _ 11
  change IsCoprime _ _; rw [show derivative (sext (X:(ZMod 11)[X]))=6*X^5+30*X+18 by
    simp only [sext,derivative_sub,derivative_add,derivative_X_pow,derivative_mul,derivative_X,
      derivative_ofNat,zero_mul,mul_one,zero_add,sub_zero]; norm_num [map_ofNat]; ring]
  dsimp [sext]; use 10 + 2*X + 7*X^2 + 9*X^3 + 2*X^4,2 + 6*X + 7*X^2 + 8*X^3 + 4*X^4 + 7*X^5
  linear_combination (- 15 + 28*X + 32*X^2 + 30*X^3 + 49*X^4 + 39*X^5 + 26*X^6 + 4*X^7 + 5*X^8
      + 3*X^9 + 4*X^10)*ch
private lemma count11 : Nat.card {b : ZMod 11 // sext b=0}=1 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
private lemma sep13 : (sext (X:(ZMod 13)[X])).Separable := by
  have ch : (13:(ZMod 13)[X])=0 := CharP.cast_eq_zero _ 13
  change IsCoprime _ _; rw [show derivative (sext (X:(ZMod 13)[X]))=6*X^5+30*X+18 by
    simp only [sext,derivative_sub,derivative_add,derivative_X_pow,derivative_mul,derivative_X,
      derivative_ofNat,zero_mul,mul_one,zero_add,sub_zero]; norm_num [map_ofNat]; ring]
  dsimp [sext]; use 4 + 2*X + 9*X^2 + 11*X^3 + 3*X^4,11 + 3*X + 4*X^2 + 5*X^3 + 9*X^4 + 6*X^5
  linear_combination (9 + 32*X + 6*X^2 + 14*X^3 + 45*X^4 + 51*X^5 + 19*X^6 + 2*X^7 + 3*X^8 +
      5*X^9 + 3*X^10)*ch
private lemma count13 : Nat.card {b : ZMod 13 // sext b=0}=0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel
private lemma sep17 : (sext (X:(ZMod 17)[X])).Separable := by
  have ch : (17:(ZMod 17)[X])=0 := CharP.cast_eq_zero _ 17
  change IsCoprime _ _; rw [show derivative (sext (X:(ZMod 17)[X]))=6*X^5+30*X+18 by
    simp only [sext,derivative_sub,derivative_add,derivative_X_pow,derivative_mul,derivative_X,
      derivative_ofNat,zero_mul,mul_one,zero_add,sub_zero]; norm_num [map_ofNat]; ring]
  dsimp [sext]; use 1 + 5*X + 7*X^2 + 12*X^3 + 4*X^4,4 + 13*X + 2*X^2 + 13*X^3 + 15*X^4 + 5*X^5
  linear_combination (3 + 16*X + 23*X^2 + 15*X^3 + 53*X^4 + 48*X^5 + 17*X^6 + X^7 + 5*X^8 +
      6*X^9 + 2*X^10)*ch
private lemma count17 : Nat.card {b : ZMod 17 // sext b=0}=3 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]; decide +kernel


open Matrix
private abbrev companion : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0,0,0,0,0,20;1,0,0,0,0,-18;0,1,0,0,0,-15;0,0,1,0,0,0;0,0,0,1,0,0;0,0,0,0,1,0]
private lemma vandSquare {K : Type*} [Field K] [CharZero K] (u : Fin 6 → K)
    (I : Function.Injective u) (F : ∀ i, sext (u i) = 0) :
    (vandermonde u).det^2=(1701000:K)^2 := by
  classical
  let V := vandermonde u; let σ := Int.castRingHom K
  have D : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr I)
  have prod : SemiconjBy V (companion.map σ) (diagonal u) := by
    ext i j; rw [Matrix.mul_apply,Matrix.diagonal_mul]; change ∑ k, u i^k.val*σ (companion k j)=_
    simp only [V,vandermonde_apply,Fin.sum_univ_succ]; fin_cases j <;> norm_num [companion,σ] <;>
      first | linear_combination -(F i) | ring
  have tr (n : ℕ) : ∑ k, u k^n=σ ((companion^n).trace) := by
    have T := prod.pow_right n; change V*(_ ^ n)=_ ^ n*V at T
    have U := congrArg (fun m : Matrix (Fin 6) (Fin 6) K ↦ (m*V⁻¹).trace) T
    rw [Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det V).mpr D),mul_assoc,
      Matrix.mul_nonsing_inv V D,
      mul_one,Matrix.diagonal_pow,Matrix.trace_diagonal] at U
    rw [AddMonoidHom.map_trace,Matrix.map_pow]; exact U.symm
  let G : Matrix (Fin 6) (Fin 6) ℤ := !![6,0,0,0,-60,-90;
    0,0,0,-60,-90,120;
    0,0,-60,-90,120,0;
    0,-60,-90,120,0,900;
    -60,-90,120,0,900,2430;
    -90,120,0,900,2430,-1380]
  have gram : Vᵀ*V=G.map σ := by
    ext i j; rw [vandermonde_transpose_mul_vandermonde,tr]; change σ _=σ _; congr 1
    fin_cases i <;> fin_cases j <;> decide +kernel
  have detG : G.det=1701000^2 := by decide +kernel
  have X := congrArg Matrix.det gram; rw [det_mul,det_transpose,← pow_two] at X
  change V.det^2=(σ.mapMatrix G).det at X; rw [← σ.map_det,detG,map_pow,map_ofNat] at X
  exact X
open Classical in
private lemma evenImage {f : ℚ[X]} (hF : f = sext X) (c : Fintype.card (f.rootSet ℂ) = 6)
    [Fact ((f.map (algebraMap ℚ ℂ)).Splits)] :
    (Gal.galActionHom f ℂ).range≤alternatingGroup (f.rootSet ℂ) := by
  rintro π ⟨τ,rfl⟩; let L := f.SplittingField; let b := Gal.rootsEquivRootsAux f ℂ
  let π := Gal.galActionHom f ℂ τ; let e := Fintype.equivFinOfCardEq c
  let u (i : Fin 6) : L := (b.symm (e.symm i)).val; let ρ := e.permCongr π; let V := vandermonde u
  have F (i : Fin 6) : sext (u i)=0 := by
    have H := aeval_eq_zero_of_mem_rootSet (b.symm (e.symm i)).property
    simpa [sext,map_ofNat] using (congrArg (aeval (u i)) hF).symm.trans H
  have D := vandSquare u (fun i j h ↦ e.symm.injective (b.symm.injective (Subtype.ext h))) F
  have fixed : τ V.det=V.det := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp D with h|h <;> change V.det=_ at h <;> rw [h] <;>
      simp [map_ofNat]
  have m : V.map τ=V.submatrix ρ id := by
    ext i j; change τ (u i^j.val)=u (ρ i)^j.val; rw [map_pow]; congr 1
    change τ (b.symm (e.symm i)).val=(b.symm (e.symm (e (π (e.symm i))))).val
    rw [e.symm_apply_apply]; change _=(b.symm (b _)).val; rw [b.symm_apply_apply]; rfl
  have H := congrArg Matrix.det m
  rw [Matrix.det_permute] at H
  change (τ.toRingHom.mapMatrix V).det=_ at H; rw [← τ.toRingHom.map_det] at H
  change τ V.det=_ at H; rw [fixed] at H
  have nz : V.det≠0 :=
    det_vandermonde_ne_zero_iff.mpr
      (fun i j h ↦ e.symm.injective (b.symm.injective (Subtype.ext h)))
  have unit : Perm.sign ρ=1 := by
    rcases Int.units_eq_one_or (Perm.sign ρ) with h|h
    · exact h
    · rw [h] at H; norm_num at H; exact (nz (by linear_combination H/2)).elim
  apply Perm.mem_alternatingGroup.mpr; simpa only [ρ,Equiv.Perm.sign_permCongr] using unit


private lemma lengths {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (p : ℕ) (P : p.Prime)
    (m : ℕ) (n : Fintype.card α = 6) (F : Fintype.card (Function.fixedPoints σ) = 6 - m * p)
    (size : m * p ≤ 6) (power : σ ^ p = 1) : σ.cycleType=Multiset.replicate m p := by
  have ord := orderOf_dvd_iff_pow_eq_one.mpr power
  have rep : σ.cycleType=Multiset.replicate σ.cycleType.card p := by
    apply Multiset.eq_replicate_card.mpr; intro a A
    have D := Multiset.dvd_lcm A; rw [σ.lcm_cycleType] at D
    exact ((Nat.dvd_prime P).mp (D.trans ord)).resolve_left
      (by have H := σ.one_lt_of_mem_cycleType A; omega)
  have sum := σ.sum_cycleType_le; rw [n] at sum
  rw [σ.card_fixedPoints,n] at F
  have eq : σ.cycleType.sum=m*p := by omega
  have a := congrArg Multiset.sum rep; simp only [Multiset.sum_replicate,nsmul_eq_mul] at a
  have c : σ.cycleType.card=m := Nat.eq_of_mul_eq_mul_right P.pos (a.symm.trans eq)
  simpa only [c] using rep
open MulAction in
private lemma primitive {α : Type*} [Fintype α] [DecidableEq α] (G : Subgroup (Perm α))
    [IsPretransitive G α] (n : Fintype.card α = 6) (g : G) (c : g.val.cycleType = {5}) :
    IsPreprimitive G α := by
  classical
  have cy : g.val.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [c]; rfl)
  have N : g.val.supportᶜ.card=1 := by rw [Finset.card_compl,n,← g.val.sum_cycleType,c]; decide
  obtain ⟨a,A⟩ := Finset.card_eq_one.mp N
  have iff' (z : α) : g.val z=z ↔ z=a := by
    have Q : z∈g.val.supportᶜ ↔ z=a := by rw [A]; exact Finset.mem_singleton
    simpa only [Finset.mem_compl,Perm.mem_support,not_not] using Q
  apply IsPreprimitive.of_isTrivialBlock_base a; intro B mem h
  by_cases sub : B.Subsingleton
  · exact Or.inl sub
  · right; obtain ⟨u,U,ua⟩ : ∃ u∈B, u≠a := by
      by_contra! H; exact sub (fun x hx y hy ↦ (H _ hx).trans (H _ hy).symm)
    apply Set.eq_univ_of_forall; intro z; by_cases Z : z=a
    · exact Z ▸ mem
    · obtain ⟨k,K⟩ := cy.sameCycle (mt (iff' u).mp ua) (mt (iff' z).mp Z)
      have fix : g∈stabilizer G a := (iff' a).mpr rfl
      have fix' : g^k∈stabilizer G a := (stabilizer G a).zpow_mem fix k
      have same := h.smul_eq_of_mem (g:=g^k) mem ((mem_stabilizer_iff.mp fix').symm ▸ mem)
      have In := Set.smul_mem_smul_set (a:=g^k) U; rw [same] at In
      change ((g^k:G):Perm α) u∈B at In; rw [Subgroup.coe_zpow,K] at In; exact In

open Classical in
/-- **Frobenius at three primes recognizes the alternating group on six roots.**
Let $f=X⁶+15X²+18X-20$ over $ℚ$, acting on its six complex roots. The primes 11, 13 and 17 have
Frobenius elements with cycle types $(5,1)$, $(3,3)$ and $(3,1,1,1)$, with 1, 0 and 3 fixed
roots. The polynomial is irreducible, and irreducibility together with this cycle data gives
that the Galois group contains the alternating group. The square of the Vandermonde
determinant of the roots, in any order, is $1701000^2$; this square discriminant gives the
reverse containment. So the Galois group is the alternating group, and the splitting field
has degree 360 over $ℚ$. The middle element has order three but is not a three-cycle.

Source: K. Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf),
Examples 1.2 and 2.6, pp. 2, 4. The irreducibility deduction is posed as an exercise in
Example 1.2. The degree and the fixed-point certificates are derived here. -/
public theorem three_frobenius_profiles_recognize_the_alternating_sextic_group :
    let f := (X^6+15*X^2+18*X-20:ℤ[X]).map (Int.castRingHom ℚ); let L := f.SplittingField
    letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    letI : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
    let h := Gal.galActionHom f ℂ
    let row (p : ℕ) (s : Multiset ℕ) (n : ℕ) := ∃ (Q : Ideal (𝓞 L)) (g : f.Gal),
      Q.IsMaximal ∧ Q.LiesOver (span {(p:ℤ)}) ∧ IsArithFrobAt ℤ g Q ∧ (h g).cycleType=s ∧
        Fintype.card (Function.fixedPoints (h g))=n
    Irreducible f ∧ h.range=alternatingGroup (f.rootSet ℂ) ∧ finrank ℚ L=360 ∧
      (∀ e : Fin 6 ≃ f.rootSet ℂ, (vandermonde (fun i ↦ (e i).val)).det^2=1701000^2) ∧
      row 11 {5} 1 ∧ row 13 {3,3} 0 ∧ row 17 {3} 3 := by
  classical
  let F := sext (X:ℤ[X]); let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField
  let _ : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let _ : Fact ((f.map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have eq : f=sext X := by simp [F,f,sext]
  have I : Irreducible f := eq ▸ sixIrr
  let _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field I.separable
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  let h := Gal.galActionHom f ℂ
  have n : Fintype.card (f.rootSet ℂ)=6 := by
    rw [card_rootSet_eq_natDegree I.separable (IsAlgClosed.splits _),eq]
    dsimp [sext]; compute_degree!
  have M : F.Monic := by dsimp [F,sext]; monicity!
  obtain ⟨Q11,g11,m11,l11,b11,c11,pd11⟩ := frob (F:=F) M 11
    (by simpa [F,sext] using sep11) I.separable
  have card11 : Fintype.card (Function.fixedPoints (h g11))=1 := by
    rw [c11,← Nat.card_eq_fintype_card]; simpa [F,sext,IsRoot] using count11
  have pow11' := pd11 5 (by
    rw [show 11^5=161051 by decide]
    simpa only [F,sext,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_ofNat,Polynomial.map_pow,Polynomial.map_X] using pow11)
  have t11 : (h g11).cycleType={5} := lengths _ 5 (by decide) 1 n card11 (by decide) pow11'
  obtain ⟨Q13,g13,m13,l13,b13,c13,pd13⟩ := frob (F:=F) M 13
    (by simpa [F,sext] using sep13) I.separable
  have card13 : Fintype.card (Function.fixedPoints (h g13))=0 := by
    rw [c13,← Nat.card_eq_fintype_card]; simpa [F,sext,IsRoot] using count13
  have pow13' := pd13 3 (by
    rw [show 13^3=2197 by decide]
    simpa only [F,sext,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_ofNat,Polynomial.map_pow,Polynomial.map_X] using pow13)
  have t13 : (h g13).cycleType={3,3} := lengths _ 3 (by decide) 2 n card13 (by decide) pow13'
  obtain ⟨Q17,g17,m17,l17,b17,c17,pd17⟩ := frob (F:=F) M 17
    (by simpa [F,sext] using sep17) I.separable
  have card17 : Fintype.card (Function.fixedPoints (h g17))=3 := by
    rw [c17,← Nat.card_eq_fintype_card]; simpa [F,sext,IsRoot] using count17
  have pow17' := pd17 3 (by
    rw [show 17^3=4913 by decide]
    simpa only [F,sext,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_ofNat,Polynomial.map_pow,Polynomial.map_X] using pow17)
  have t17 : (h g17).cycleType={3} := lengths _ 3 (by decide) 1 n card17 (by decide) pow17'
  let G := h.range
  have Gsub : G≤alternatingGroup (f.rootSet ℂ) := evenImage eq n
  let _ : MulAction.IsPretransitive G (f.rootSet ℂ) := by
    have _ := Gal.galAction_isPretransitive f ℂ I
    constructor; intro x y; obtain ⟨g,H⟩ := MulAction.exists_smul_eq f.Gal x y
    exact ⟨⟨h g,⟨g,rfl⟩⟩,H⟩
  have pre := primitive G n ⟨h g11,⟨g11,rfl⟩⟩ t11
  have both : G=alternatingGroup (f.rootSet ℂ) := le_antisymm Gsub
    (Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem pre t17 ⟨g17,rfl⟩)
  have NT : Nontrivial (f.rootSet ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have deg : finrank ℚ L=360 := by
    rw [← IsGalois.card_aut_eq_finrank]
    change Nat.card f.Gal=360
    rw [Nat.card_congr (MonoidHom.ofInjective (Gal.galActionHom_injective f ℂ)).toEquiv]
    change Nat.card G=360; rw [both,Nat.card_eq_fintype_card,card_alternatingGroup,n]; decide
  refine ⟨I,both,deg,?_,⟨Q11,g11,m11,l11,b11,t11,card11⟩,⟨Q13,g13,m13,l13,b13,t13,card13⟩,
    ⟨Q17,g17,m17,l17,b17,t17,card17⟩⟩
  intro e; apply vandSquare _ (fun i j v ↦ e.injective (Subtype.ext v))
  intro j; have Z := aeval_eq_zero_of_mem_rootSet (e j).property
  simpa [sext,map_ofNat] using (congrArg (aeval (e j).val) eq).symm.trans Z

/-- **The factorizations of $X^6+15X^2+18X-20$ modulo 11, 13 and 17.**
Modulo $11$ it is $(X+1)(X^5+10X^4+X^3+10X^2+5X+2)$; modulo $13$ it is
$(X^3+2X^2+4X+10)(X^3+11X^2+11)$; modulo $17$ it is $(X+2)(X+9)(X+10)(X^3+13X^2+7X+15)$, with every
nonlinear factor irreducible.

Source: K. Conrad, [*Recognizing Galois groups Sₙ and Aₙ*](https://kconrad.math.uconn.edu/blurbs/galoistheory/galoisSnAn.pdf),
Examples 1.2 and 2.6, pp. 2, 4. -/
public theorem
  the_marked_reductions_modulo_eleven_thirteen_and_seventeen_of_the_alternating_sextic :
    let q : (ZMod 11)[X] := X^5+10*X^4+X^3+10*X^2+5*X+2
    let a : (ZMod 13)[X] := X^3+2*X^2+4*X+10; let b : (ZMod 13)[X] := X^3+11*X^2+11
    let c : (ZMod 17)[X] := X^3+13*X^2+7*X+15
    (X^6+15*X^2+18*X-20:(ZMod 11)[X])=(X+1)*q ∧
      (X^6+15*X^2+18*X-20:(ZMod 13)[X])=a*b ∧
      (X^6+15*X^2+18*X-20:(ZMod 17)[X])=(X+2)*(X+9)*(X+10)*c ∧
      Irreducible q ∧ Irreducible a ∧ Irreducible b ∧ Irreducible c := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  dsimp only; refine ⟨?_,?_,?_,qirr,?_,?_,?_⟩
  · have ch : (11:(ZMod 11)[X])=0 := CharP.cast_eq_zero _ 11
    linear_combination (- 2 + X - X^3 - X^4 - X^5)*ch
  · have ch : (13:(ZMod 13)[X])=0 := CharP.cast_eq_zero _ 13
    linear_combination (- 10 - 2*X - 9*X^2 - 5*X^3 - 2*X^4 - X^5)*ch
  · have ch : (17:(ZMod 17)[X])=0 := CharP.cast_eq_zero _ 17
    linear_combination (- 160 - 186*X - 208*X^2 - 118*X^3 - 24*X^4 - 2*X^5)*ch
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X^3+2*X^2+4*X+10:(ZMod 13)[X]).natDegree=3 by compute_degree!]; decide
    · intro z; simpa [IsRoot] using (show ∀ x : ZMod 13, x^3+2*x^2+4*x+10≠0 by decide) z
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X^3+11*X^2+11:(ZMod 13)[X]).natDegree=3 by compute_degree!]; decide
    · intro z; simpa [IsRoot] using (show ∀ x : ZMod 13, x^3+11*x^2+11≠0 by decide) z
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [show (X^3+13*X^2+7*X+15:(ZMod 17)[X]).natDegree=3 by compute_degree!]; decide
    · intro z; simpa [IsRoot] using (show ∀ x : ZMod 17, x^3+13*x^2+7*x+15≠0 by decide) z

end MetaMathlibExt
