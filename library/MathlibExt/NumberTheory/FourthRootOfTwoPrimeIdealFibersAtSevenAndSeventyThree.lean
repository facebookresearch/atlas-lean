/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Splitting of seven and seventy-three in the quartic order of radicand two -/

namespace MetaMathlibExt
open Polynomial Ideal Finset
private abbrev red (p : ℕ) := Int.castRingHom (ZMod p)
private lemma mapmk {p : ℕ} (f g : ℤ[X]) (q : (ZMod p)[X]) (h : q ∣ f.map (red p)) :
    AdjoinRoot.map (red p) f q h (AdjoinRoot.mk f g)=AdjoinRoot.mk q (g.map (red p)) := by
  rw [AdjoinRoot.map,AdjoinRoot.lift_mk,← Polynomial.eval₂_map,← AdjoinRoot.aeval_eq]
  rfl
private lemma residual {p : ℕ} {h : ℤ[X]} (eq : h.map (red p) = 0) : C (p:ℤ) ∣ h := by
  rw [C_dvd_iff_dvd_coeff]; intro i; apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [coeff_map,coeff_zero,red,Int.coe_castRingHom] using
    congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) eq
private lemma row {p : ℕ} [Fact p.Prime] (f h : ℤ[X]) (q : (ZMod p)[X]) (lift : h.map (red p) = q)
    (dvd : q ∣ f.map (red p)) (irr : Irreducible q) :
    let R := AdjoinRoot f; let I := span {(p:R),AdjoinRoot.mk f h}
    I.IsMaximal ∧ Nat.card (R ⧸ I)=p^q.natDegree ∧
      ∀ g : ℤ[X], AdjoinRoot.mk f g ∈ I ↔ q ∣ g.map (red p) := by
  classical
  let _ : Fact (Irreducible q) := ⟨irr⟩
  let _ : Module.Finite (ZMod p) (AdjoinRoot q) :=
    (AdjoinRoot.powerBasis irr.ne_zero).finite
  let e := AdjoinRoot.map (red p) f q dvd
  have sur : Function.Surjective e := by
    intro z; obtain ⟨v,rfl⟩ := AdjoinRoot.mk_surjective z
    obtain ⟨g,rfl⟩ := Polynomial.map_surjective (red p) (ZMod.intCast_surjective (n:=p)) v
    exact ⟨_,mapmk ..⟩
  let I := span {(p:AdjoinRoot f),AdjoinRoot.mk f h}
  have ker : I=RingHom.ker e := by
    refine le_antisymm (span_le.mpr ?_) ?_
    · rintro _ (rfl|H)
      · change e p=0; rw [map_natCast,← map_natCast (AdjoinRoot.of q) p,ZMod.natCast_self,map_zero]
      · obtain rfl := Set.mem_singleton_iff.mp H
        change AdjoinRoot.map _ _ _ _ _=0; rw [mapmk,lift,AdjoinRoot.mk_self]
    · intro z K; obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
      change AdjoinRoot.map _ _ _ _ _=0 at K; rw [mapmk,AdjoinRoot.mk_eq_zero] at K
      obtain ⟨b,B⟩ := K; obtain ⟨c,rfl⟩ := Polynomial.map_surjective (red p)
        (ZMod.intCast_surjective (n:=p)) b
      have H : (g-h*c).map (red p)=0 := by
        rw [Polynomial.map_sub,Polynomial.map_mul,lift,B,sub_self]
      obtain ⟨v,V⟩ := residual H
      have E := congrArg (AdjoinRoot.mk f) V
      rw [map_sub,map_mul,map_mul,AdjoinRoot.mk_C,map_natCast] at E
      have A : (p:AdjoinRoot f)∈I := subset_span (by simp)
      have L : AdjoinRoot.mk f h∈I := subset_span (by simp)
      rw [sub_eq_iff_eq_add.mp E]; exact I.add_mem (I.mul_mem_right _ A) (I.mul_mem_right _ L)
  change I.IsMaximal ∧ Nat.card (AdjoinRoot f ⧸ I)=_ ∧ ∀ g, AdjoinRoot.mk f g∈I ↔ _
  rw [ker]; refine ⟨RingHom.ker_isMaximal_of_surjective e sur,?_,?_⟩
  · rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective sur).toEquiv,
      Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_zmod,
      (AdjoinRoot.powerBasis irr.ne_zero).finrank]
    rfl
  · intro g; rw [RingHom.mem_ker]; change AdjoinRoot.map _ _ _ _ _=0 ↔ _
    rw [mapmk,AdjoinRoot.mk_eq_zero]
private lemma profile {p n : ℕ} [Fact p.Prime] (f : ℤ[X]) (h : Fin n → ℤ[X])
    (q : Fin n → (ZMod p)[X]) (H : ∀ i, (h i).map (red p) = q i)
    (F : f.map (red p) = ∏ i, q i) (Irr : ∀ i, Irreducible (q i))
    (C : ∀ i j, i ≠ j → ¬ q i ∣ q j) :
    let R := AdjoinRoot f; let P (i : Fin n) := span {(p:R),AdjoinRoot.mk f (h i)}
    (∀ i, (P i).IsMaximal ∧ Nat.card (R ⧸ P i)=p^(q i).natDegree) ∧ Function.Injective P ∧
      (∏ i, P i)=span {(p:R)} := by
  classical
  let P (i : Fin n) := span {(p:AdjoinRoot f),AdjoinRoot.mk f (h i)}
  have data (i : Fin n) := row f (h i) (q i) (H i) (F ▸ Finset.dvd_prod_of_mem _ (mem_univ i))
    (Irr i)
  have inj : Function.Injective P := by
    intro i j E; by_contra ne; apply C i j ne; rw [← H j,← (data i).2.2]
    change _∈P i; rw [E]; exact subset_span (by simp)
  refine ⟨fun i ↦ ⟨(data i).1,(data i).2.1⟩,inj,?_⟩
  change (∏ i, P i)=_; rw [prod_eq_iInf_of_pairwise_isCoprime (by
    intro i _ j _ ne
    exact isCoprime_iff_sup_eq.mpr ((data i).1.coprime_of_ne (data j).1 (inj.ne ne)))]
  simp only [mem_univ,ciInf_pos]; apply le_antisymm _ (le_iInf fun i ↦
    (span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
  intro z mem; obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective z
  have D : f.map (red p) ∣ g.map (red p) := by
    rw [F]
    apply Fintype.prod_dvd_of_coprime (fun i j ne ↦ (Irr i).coprime_iff_not_dvd.mpr (C i j ne))
    exact fun i ↦ ((data i).2.2 _).mp ((Ideal.mem_iInf.mp mem) i)
  obtain ⟨b,B⟩ := D; obtain ⟨c,rfl⟩ := Polynomial.map_surjective (red p)
    (ZMod.intCast_surjective (n:=p)) b
  have V : (g-f*c).map (red p)=0 := by rw [Polynomial.map_sub,Polynomial.map_mul,B,sub_self]
  obtain ⟨v,A⟩ := residual V; have E := congrArg (AdjoinRoot.mk f) A
  rw [map_sub,map_mul,map_mul,AdjoinRoot.mk_self,zero_mul,sub_zero,AdjoinRoot.mk_C,map_natCast] at E
  exact mem_span_singleton.mpr ⟨_,E⟩

set_option maxHeartbeats 800000 in
-- Compute the two linear and the quadratic residue profile in the same presentation.
private lemma atSeven :
    let f : ℤ[X] := X^4-2; let R := AdjoinRoot f; let x := AdjoinRoot.root f
    let P (i : Fin 3) := span {(7:R),(![x-2,x-5,x^2+4] : Fin 3 → R) i}
    (∀ i, (P i).IsMaximal ∧ Nat.card (R ⧸ P i)=(![7,7,49] : Fin 3 → ℕ) i) ∧
      Function.Injective P ∧ (∏ i, P i)=span {(7:R)} := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f : ℤ[X] := X^4-2; let h : Fin 3 → ℤ[X] := ![X-2,X-5,X^2+4]
  let q : Fin 3 → (ZMod 7)[X] := ![X-2,X-5,X^2+4]
  have lift (i : Fin 3) : (h i).map (red 7)=q i := by fin_cases i <;> simp [q,h]
  have F : f.map (red 7)=∏ i, q i := by
    have E : (∏ i, h i)=f+(7:ℤ[X])*((6)*X^0 + (-4)*X^1 + (2)*X^2 + (-1)*X^3) := by
      dsimp [h,f]; rw [Fin.prod_univ_three]; dsimp; ring
    have V := congrArg (Polynomial.map (red 7)) E
    simp only [Polynomial.map_prod,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat] at V
    rw [show (7:(ZMod 7)[X])=0 by
      simpa only [map_ofNat,map_zero] using
        congrArg (C : ZMod 7 →+* _) (show (7:ZMod 7)=0 by decide),zero_mul,add_zero] at V
    simpa only [lift] using V.symm
  have ir (i : Fin 3) : Irreducible (q i) := by
    fin_cases i
    · exact irreducible_X_sub_C (2:ZMod 7)
    · exact irreducible_X_sub_C (5:ZMod 7)
    · apply irreducible_of_degree_le_three_of_not_isRoot
      · have E : (X^2+4 : (ZMod 7)[X]).natDegree=2 := by compute_degree!
        change (X^2+4 : (ZMod 7)[X]).natDegree∈Icc 1 3; rw [E]; decide
      · intro x; change ¬(X^2+4 : (ZMod 7)[X]).IsRoot x; simp only [IsRoot,eval_add,eval_pow,
          eval_X,eval_ofNat]; exact (by decide +kernel : ∀ x : ZMod 7, x^2+4≠0) x
  have mon (i : Fin 3) : (q i).Monic := by
    fin_cases i <;> first | exact monic_X_sub_C _ | dsimp [q]; monicity!
  have sep : Function.Injective (fun i ↦ (q i).eval 0) := by
    let v : Fin 3 → ZMod 7 := ![-2,-5,4]
    have E (i : Fin 3) : (q i).eval 0=v i := by fin_cases i <;> simp [q,v]
    intro i j H; change (q i).eval 0=(q j).eval 0 at H; rw [E,E] at H
    exact (show Function.Injective v by decide +kernel) H
  have C (i j : Fin 3) (ne : i≠j) (D : q i∣q j) : False :=
    ne (sep (congrArg (fun v ↦ Polynomial.eval 0 v)
      (eq_of_monic_of_associated (mon i) (mon j) ((ir i).associated_of_dvd (ir j) D))))
  have H := profile f h q lift F ir C
  let v : Fin 3 → AdjoinRoot f :=
    ![(AdjoinRoot.root f)-2,(AdjoinRoot.root f)-5,(AdjoinRoot.root f)^2+4]
  have E (i : Fin 3) : AdjoinRoot.mk f (h i)=v i := by fin_cases i <;> simp [v,h,map_ofNat]
  have deg (i : Fin 3) : (q i).natDegree=(![1,1,2] : Fin 3 → ℕ) i := by
    fin_cases i
    · exact natDegree_X_sub_C (2:ZMod 7)
    · exact natDegree_X_sub_C (5:ZMod 7)
    · change (X^2+4 : (ZMod 7)[X]).natDegree=2; compute_degree!
  change (∀ i, _ ∧ _) ∧ _ ∧ _ at H
  simp_rw [E,deg] at H; refine ⟨?_,H.2⟩; intro i; refine ⟨(H.1 i).1,((H.1 i).2).trans ?_⟩
  revert i; decide +kernel

private lemma atSeventyThree :
    let f : ℤ[X] := X^4-2; let R := AdjoinRoot f; let x := AdjoinRoot.root f
    let P (i : Fin 4) := span {(73:R),(![x-18,x-25,x-48,x-55] : Fin 4 → R) i}
    (∀ i, (P i).IsMaximal ∧ Nat.card (R ⧸ P i)=(![73,73,73,73] : Fin 4 → ℕ) i) ∧
      Function.Injective P ∧ (∏ i, P i)=span {(73:R)} := by
  let _ : Fact (Nat.Prime 73) := ⟨by decide⟩
  let f : ℤ[X] := X^4-2; let h : Fin 4 → ℤ[X] := ![X-18,X-25,X-48,X-55]
  let q : Fin 4 → (ZMod 73)[X] := ![X-18,X-25,X-48,X-55]
  have lift (i : Fin 4) : (h i).map (red 73)=q i := by fin_cases i <;> simp [q,h]
  have F : f.map (red 73)=∏ i, q i := by
    have E : (∏ i, h i)=f+(73:ℤ[X])*((16274)*X^0 + (-2190)*X^1 + (103)*X^2 + (-2)*X^3) := by
      dsimp [h,f]; rw [Fin.prod_univ_four]; dsimp; ring
    have V := congrArg (Polynomial.map (red 73)) E
    simp only [Polynomial.map_prod,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat] at V
    rw [show (73:(ZMod 73)[X])=0 by
      simpa only [map_ofNat,map_zero] using
        congrArg (C : ZMod 73 →+* _) (show (73:ZMod 73)=0 by decide),zero_mul,add_zero] at V
    simpa only [lift] using V.symm
  have ir (i : Fin 4) : Irreducible (q i) := by
    fin_cases i <;> exact irreducible_X_sub_C _
  have mon (i : Fin 4) : (q i).Monic := by
    fin_cases i <;> exact monic_X_sub_C _
  have sep : Function.Injective (fun i ↦ (q i).eval 0) := by
    let v : Fin 4 → ZMod 73 := ![-18,-25,-48,-55]
    have E (i : Fin 4) : (q i).eval 0=v i := by fin_cases i <;> simp [q,v]
    intro i j H; change (q i).eval 0=(q j).eval 0 at H; rw [E,E] at H
    exact (show Function.Injective v by decide +kernel) H
  have C (i j : Fin 4) (ne : i≠j) (D : q i∣q j) : False :=
    ne (sep (congrArg (fun v ↦ Polynomial.eval 0 v)
      (eq_of_monic_of_associated (mon i) (mon j) ((ir i).associated_of_dvd (ir j) D))))
  have H := profile f h q lift F ir C
  let v : Fin 4 → AdjoinRoot f :=
    ![(AdjoinRoot.root f)-18,(AdjoinRoot.root f)-25,(AdjoinRoot.root f)-48,(AdjoinRoot.root f)-55]
  have E (i : Fin 4) : AdjoinRoot.mk f (h i)=v i := by fin_cases i <;> simp [v,h,map_ofNat]
  have deg (i : Fin 4) : (q i).natDegree=(![1,1,1,1] : Fin 4 → ℕ) i := by
    fin_cases i <;> exact natDegree_X_sub_C _
  change (∀ i, _ ∧ _) ∧ _ ∧ _ at H
  simp_rw [E,deg] at H; refine ⟨?_,H.2⟩; intro i; refine ⟨(H.1 i).1,((H.1 i).2).trans ?_⟩
  revert i; decide +kernel

/-- **Seven and seventy-three have different prime fibers in the quartic order of radicand two.**
At seven the factors have residue sizes $7,7,49$; at seventy-three the four residue
fields all have size $73$. Each list consists of distinct prime ideals with product $(p)$.

Source: K. Conrad, [*Factoring after Dedekind*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekindf.pdf),
Example 3 and Table 4, pp. 2–3; Theorem 8, p. 6. The explicit ideal and residue certificates
are derived here in the stated integral presentation. -/
public theorem fourth_root_of_two_prime_ideal_fibers_at_seven_and_seventy_three :
    let f : ℤ[X] := X^4-2; let R := AdjoinRoot f; let x := AdjoinRoot.root f
    let P (i : Fin 3) := span {(7:R),(![x-2,x-5,x^2+4] : Fin 3 → R) i}
    let Q (i : Fin 4) := span {(73:R),(![x-18,x-25,x-48,x-55] : Fin 4 → R) i}
    ((∀ i, (P i).IsMaximal ∧ Nat.card (R ⧸ P i)=(![7,7,49] : Fin 3 → ℕ) i) ∧
      Function.Injective P ∧ (∏ i, P i)=span {(7:R)}) ∧
    (∀ i, (Q i).IsMaximal ∧ Nat.card (R ⧸ Q i)=73) ∧
      Function.Injective Q ∧ (∏ i, Q i)=span {(73:R)} := by
  refine ⟨atSeven,?_,atSeventyThree.2⟩; intro i; have H := atSeventyThree.1 i
  fin_cases i <;> exact H

end MetaMathlibExt
