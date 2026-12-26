/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Frobenius
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
namespace MetaMathlibExt
open NumberField Ideal IntermediateField IsGalois Module Polynomial
open scoped IntermediateField Pointwise
noncomputable section
private instance goldenBadFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
local notation "𝔊" => Gal(K/ℚ)
omit [NumberField K] [IsGalois ℚ K] in
private lemma maximal_at {p : ℕ} [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(p:ℤ)})] : P.IsMaximal :=
  Ideal.IsMaximal.of_liesOver_isMaximal P (span {(p:ℤ)})
omit [IsGalois ℚ K] in
private lemma ram_two_le (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(p:ℤ)})] (h : (p : 𝓞 K) ∈ P ^ 2) : 2 ≤ P.ramificationIdx ℤ := by
  let I : Ideal ℤ := span {(p:ℤ)}
  have mapI : I.map (algebraMap ℤ (𝓞 K))=span {(p:𝓞 K)} := by
    simp [I,Ideal.map_span,Set.image_singleton]
  have h0 : I.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [mapI]; simp [(Fact.out : p.Prime).ne_zero]
  have pm : (p:𝓞 K)∈P := by simpa using (P.mem_of_liesOver I (p:ℤ)).mp (mem_span_singleton_self _)
  have pn : P≠⊥ := by
    intro e; rw [e, Ideal.mem_bot] at pm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) pm
  have prime := Ideal.prime_of_isPrime pn ‹P.IsPrime›
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity I P h0]
  apply (prime.finiteMultiplicity_iff_ne_zero.mpr h0).le_multiplicity_of_pow_dvd
  rwa [Ideal.dvd_iff_le,mapI,span_singleton_le_iff_mem]
private lemma fix_root (a : 𝓞 K) (σ : 𝔊) :
    σ ∈ (ℚ⟮(a:K)⟯).fixingSubgroup ↔ σ • a = a := by
  constructor
  · intro h; exact RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).mp h a
      (IntermediateField.mem_adjoin_simple_self ℚ (a:K)))
  · intro h; rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
    have eq : σ (a:K) = a := congrArg Subtype.val h
    have hA : x ∈ (ℚ⟮(a:K)⟯).toSubalgebra := hx
    rw [IntermediateField.adjoin_toSubalgebra] at hA
    exact AlgHom.adjoin_le_equalizer σ.toAlgHom (AlgHom.id ℚ K)
      (Set.eqOn_singleton.mpr eq) hA
private lemma fix_card (a : 𝓞 K) (d : finrank ℚ ℚ⟮(a : K)⟯ = 2) (deg : finrank ℚ K = 4) :
    Nat.card (ℚ⟮(a:K)⟯).fixingSubgroup=2 := by
  rw [card_fixingSubgroup_eq_finrank]; have t := finrank_mul_finrank ℚ ℚ⟮(a:K)⟯ K
  rw [d,deg] at t; omega
omit [IsGalois ℚ K] in
private lemma deg_i (i : 𝓞 K) (hi : i ^ 2 = -1) : finrank ℚ ℚ⟮(i:K)⟯=2 := by
  have irr : Irreducible (X^2-C (-1:ℚ)) := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun r eq ↦ by nlinarith [sq_nonneg r])
  have hq : (i:K)^2= -1 := by
    simpa only [map_pow,map_neg,map_one] using congrArg (algebraMap (𝓞 K) K) hi
  have eq := minpoly.eq_of_irreducible_of_monic irr (show aeval (i:K) (X^2-C (-1:ℚ))=0 by simp [hq])
    (monic_X_pow_sub_C _ (by decide : 2≠0))
  rw [IntermediateField.adjoin.finrank (.of_finite ..),←eq]; compute_degree!
omit [IsGalois ℚ K] in
private lemma deg_w (w : 𝓞 K) (hw : w ^ 2 = w + 1) : finrank ℚ ℚ⟮(w:K)⟯=2 := by
  let f (R : Type) [CommRing R] : R[X] := X^2-X-1
  have mon : (f ℤ).Monic := by unfold f; monicity!
  have red : Irreducible (f (ZMod 2)) := irreducible_of_degree_le_three_of_not_isRoot
    (by have d : (f (ZMod 2)).natDegree=2 := by dsimp [f]; compute_degree!
        simp [d]) (by intro x; simp [f,IsRoot])
  have z := mon.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (by simpa [f] using red)
  have irr : Irreducible (f ℚ) := by
    simpa [f] using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      mon.isPrimitive).mp z
  have hq : (w:K)^2=(w:K)+1 := by
    simpa only [map_pow,map_add,map_one] using congrArg (algebraMap (𝓞 K) K) hw
  have eq := minpoly.eq_of_irreducible_of_monic irr (show aeval (w:K) (f ℚ)=0 by simp [f,hq])
    (show (f ℚ).Monic by dsimp [f]; monicity!)
  rw [IntermediateField.adjoin.finrank (.of_finite ..),←eq]; dsimp [f]; compute_degree!
omit [IsGalois ℚ K] in
private lemma w_image (w : 𝓞 K) (hw : w ^ 2 = w + 1) (σ : 𝔊) : σ • w = w ∨ σ • w=1-w := by
  let f := MulSemiringAction.toRingHom 𝔊 (𝓞 K) σ
  have eq := congrArg f hw; rw [map_pow,map_add,map_one] at eq
  change (σ • w)^2=σ • w+1 at eq
  have z : (σ • w-w)*(σ • w-(1-w))=0 := by linear_combination eq-hw
  simpa only [mul_eq_zero,sub_eq_zero] using z
omit [IsGalois ℚ K] in
private lemma i_image (i : 𝓞 K) (hi : i ^ 2 = -1) (σ : 𝔊) : σ • i=i ∨ σ • i= -i := by
  have h := congrArg (MulSemiringAction.toRingHom 𝔊 (𝓞 K) σ) hi; rw [map_pow,map_neg,map_one] at h
  change (σ • i)^2= -1 at h
  have z : (σ • i-i)*(σ • i- -i)=0 := by linear_combination h-hi
  simpa only [mul_eq_zero,sub_eq_zero] using z
private lemma frob_aux (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsPrime]
    [P.LiesOver (span {(p:ℤ)})] : (∃ σ : 𝔊, IsArithFrobAt ℤ σ P) ∧
    ∀ σ : 𝔊, IsArithFrobAt ℤ σ P → ∀ x : 𝓞 K,
      Ideal.Quotient.mk P (σ • x)=(Ideal.Quotient.mk P x)^p := by
  let I : Ideal ℤ := span {(p:ℤ)}
  have pm : (p:𝓞 K)∈P := by simpa using (P.mem_of_liesOver I (p:ℤ)).mp (mem_span_singleton_self _)
  have pn : P≠⊥ := by
    intro h; rw [h, Ideal.mem_bot] at pm
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) pm
  have fin := Ideal.finiteQuotientOfFreeOfNeBot P pn
  refine ⟨IsArithFrobAt.exists_of_isInvariant .., ?_⟩
  intro σ h x; have H := h.mk_apply x
  have card : Nat.card (ℤ ⧸ P.under ℤ)=p := by
    rw [←P.over_def I,Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv,Nat.card_zmod]
  rw [card] at H; exact H
private lemma dyadic (i w : 𝓞 K) (hi : i ^ 2 = -1) (hw : w ^ 2 = w + 1) (deg : finrank ℚ K = 4)
    (V : (span {(2:ℤ)}).primesOver (𝓞 K)) :
    let P := V.val
    ((span {(2:ℤ)}).primesOver (𝓞 K)).ncard=1 ∧ P=span {1+i} ∧
    P.ramificationIdx ℤ=2 ∧ P.inertiaDeg ℤ=2 ∧ MulAction.stabilizer 𝔊 P=⊤ ∧
    P.inertia 𝔊=(ℚ⟮(w:K)⟯).fixingSubgroup ∧ (∃ σ : 𝔊, IsArithFrobAt ℤ σ P) ∧
    ∀ σ : 𝔊, IsArithFrobAt ℤ σ P → σ • w=1-w := by
  classical
  intro P; let p : Ideal ℤ := span {(2:ℤ)}
  have pmx : p.IsMaximal := Int.ideal_span_isMaximal_of_prime _
  have hp : P.IsPrime := V.2.1; have lie : P.LiesOver p := V.2.2
  have mx : P.IsMaximal := maximal_at (p:=2) P; let F := (𝓞 K) ⧸ P; let r := Ideal.Quotient.mk P
  have pm : (2:𝓞 K)∈P := by simpa using (P.mem_of_liesOver p (2:ℤ)).mp (mem_span_singleton_self _)
  have z : (2:F)=0 := by rw [←map_ofNat r 2]; exact Ideal.Quotient.eq_zero_iff_mem.mpr pm
  have sq : (1+i)^2=2*i := by linear_combination hi
  have mem : 1+i∈P := hp.mem_of_pow_mem 2 (sq ▸ P.mul_mem_right i pm)
  have lo : 2 ≤ P.ramificationIdx ℤ := ram_two_le 2 P (by
    have h := (P^2).mul_mem_right (-i) (Ideal.pow_mem_pow mem 2)
    rwa [sq, show 2*i* -i=2 by linear_combination -2*hi] at h)
  let I := P.inertia 𝔊; let D := MulAction.stabilizer 𝔊 P; let H := ℚ⟮(w:K)⟯.fixingSubgroup
  have sep : r (1-w) ≠ r w := by
    rw [map_sub,map_one]; intro h
    have t : 1=(2:F)*r w := by linear_combination h
    rw [z,zero_mul] at t; exact one_ne_zero t
  have IW : I ≤ H := by
    intro σ hσ; apply (fix_root _ _).2
    refine (w_image w hw σ).resolve_right ?_; intro eq
    apply sep; rw [←eq, Ideal.Quotient.eq]; exact hσ w
  have ic := Ideal.card_inertia_eq_ramificationIdxIn (G:=𝔊) p P
  rw [ramificationIdxIn_eq_ramificationIdx p P 𝔊] at ic; change Nat.card I=_ at ic
  have hc := fix_card w (deg_w w hw) deg
  have IH := Subgroup.eq_of_le_of_card_ge IW (hc ▸ lo.trans_eq ic.symm)
  have ci : Nat.card I=2 := IH ▸ hc
  obtain ⟨⟨σ,frob⟩,images⟩ := frob_aux 2 P
  have moves (τ : 𝔊) (hτ : IsArithFrobAt ℤ τ P) : τ • w=1-w := by
    refine (w_image w hw τ).resolve_left ?_; intro same
    have e := images τ hτ w; rw [same,←map_pow,hw,map_add,map_one] at e
    exact one_ne_zero (by linear_combination -e)
  have ilt : I < D := lt_of_le_of_ne (Ideal.inertia_le_stabilizer P) (by
    intro eq
    have st : σ ∈ I := eq ▸ frob.mem_stabilizer
    have fix := (fix_root w σ).mp (IW st); rw [moves σ frob] at fix; exact sep (congrArg r fix))
  have bound := Subgroup.card_lt_of_lt ilt
  have cf := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G:=𝔊) p P
  change Nat.card D=Nat.card I*_ at cf; rw [ci] at cf
  have count := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G:=𝔊) p P
  change _*Nat.card I*_=_ at count; rw [ci,IsGalois.card_aut_eq_finrank,deg] at count
  have pos : 0<(p.primesOver (𝓞 K)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨V.val,V.2⟩
  have ge : 2≤P.inertiaDeg ℤ := by rw [ci,cf] at bound; omega
  have f2 : P.inertiaDeg ℤ=2 := by
    have lb : 2 ≤ (p.primesOver (𝓞 K)).ncard*2 := by omega
    nlinarith [Nat.mul_le_mul_right (P.inertiaDeg ℤ) lb]
  rw [f2] at count cf
  have one : (p.primesOver (𝓞 K)).ncard=1 := by omega
  have primeEq : span {1+i}=P := by
    have A : (span {1+i} : Ideal (𝓞 K)).absNorm^2 = 16 := by
      rw [←map_pow,Ideal.span_singleton_pow,sq,←Ideal.span_singleton_mul_span_singleton]
      have unit : IsUnit i := isUnit_iff_exists_inv.mpr ⟨-i,by linear_combination -hi⟩
      rw [Ideal.span_singleton_eq_top.mpr unit,Ideal.mul_top]
      have h := Ideal.absNorm_span_natCast (S:=𝓞 K) 2
      rw [RingOfIntegers.rank,deg] at h; exact h
    have b := Ideal.pow_inertiaDeg 2 P; rw [f2] at b
    have le : span {1+i} ≤ P := (span_singleton_le_iff_mem _).mpr mem
    have eqn : (span {1+i} : Ideal (𝓞 K)).absNorm = P.absNorm := by nlinarith [b,A]
    have rI := AddSubgroup.relIndex_mul_index (H:=(span {1+i} : Ideal (𝓞 K)).toAddSubgroup)
      (K:=P.toAddSubgroup) le
    simp only [Ideal.absNorm_apply] at eqn
    change _ * P.toAddSubgroup.index = (span {1+i} : Ideal (𝓞 K)).toAddSubgroup.index at rI
    change (span {1+i} : Ideal (𝓞 K)).toAddSubgroup.index=P.toAddSubgroup.index at eqn
    rw [eqn] at rI
    apply le_antisymm le
    change P.toAddSubgroup ≤ (span {1+i} : Ideal (𝓞 K)).toAddSubgroup
    apply AddSubgroup.relIndex_eq_one.mp
    have nz : 0<P.toAddSubgroup.index := by
      have t : 0<P.absNorm := by rw [←b]; decide
      rwa [Ideal.absNorm_apply] at t
    apply Nat.eq_of_mul_eq_mul_right nz
    simpa using rI
  refine ⟨one,primeEq.symm,ic.symm.trans ci,f2,?_,IH,⟨σ,frob⟩,moves⟩
  apply Subgroup.eq_top_of_card_eq
  rw [cf, IsGalois.card_aut_eq_finrank, deg]
private lemma fives (i w : 𝓞 K) (hi : i ^ 2 = -1) (hw : w ^ 2 = w + 1) (deg : finrank ℚ K = 4)
    (V : (span {(5:ℤ)}).primesOver (𝓞 K)) :
    let P := V.val
    ((span {(5:ℤ)}).primesOver (𝓞 K)).ncard=2 ∧ 2*w-1∈P ∧
    (i-2∈P ∨ i+2∈P) ∧ P.ramificationIdx ℤ=2 ∧ P.inertiaDeg ℤ=1 ∧
    MulAction.stabilizer 𝔊 P=ℚ⟮(i:K)⟯.fixingSubgroup ∧ P.inertia 𝔊=ℚ⟮(i:K)⟯.fixingSubgroup ∧
    (∃ σ : 𝔊, IsArithFrobAt ℤ σ P) ∧ ∀ σ : 𝔊, IsArithFrobAt ℤ σ P → σ ∈ P.inertia 𝔊 := by
  classical
  intro P; let p : Ideal ℤ := span {(5:ℤ)}
  have pmx : p.IsMaximal := Int.ideal_span_isMaximal_of_prime _
  have hp : P.IsPrime := V.2.1; have lie : P.LiesOver p := V.2.2
  have mx : P.IsMaximal := maximal_at (p:=5) P; let F := (𝓞 K) ⧸ P; let r := Ideal.Quotient.mk P
  have pm : (5:𝓞 K)∈P := by simpa using (P.mem_of_liesOver p (5:ℤ)).mp (mem_span_singleton_self _)
  have z : (5:F)=0 := by rw [←map_ofNat r 5]; exact Ideal.Quotient.eq_zero_iff_mem.mpr pm
  have sq : (2*w-1)^2=5 := by linear_combination 4*hw
  have mem : 2*w-1∈P := hp.mem_of_pow_mem 2 (sq ▸ pm)
  have lo := ram_two_le 5 P (show (5:𝓞 K) ∈ P^2 by rw [←sq]; exact Ideal.pow_mem_pow mem 2)
  have branches : i-2∈P ∨ i+2∈P := hp.mem_or_mem (show (i-2)*(i+2)∈P by
    rw [show (i-2)*(i+2) = -5 by linear_combination hi]; exact P.neg_mem pm)
  have four : (4:F)≠0 := by intro eq; exact one_ne_zero (by linear_combination z-eq)
  have cast2 (σ : 𝔊) : σ • (2:𝓞 K)=2 := map_ofNat (MulSemiringAction.toRingHom 𝔊 (𝓞 K) σ) 2
  let I := P.inertia 𝔊; let D := MulAction.stabilizer 𝔊 P; let H := ℚ⟮(i:K)⟯.fixingSubgroup
  have dh : D ≤ H := by
    intro σ hσ; apply (fix_root _ _).2
    refine (i_image i hi σ).resolve_right ?_; intro neg
    rcases branches with a|a
    · have b := P.smul_mem_pointwise_smul σ _ a
      rw [show σ • P=P from hσ,smul_sub,neg,cast2] at b
      have e := Ideal.Quotient.eq_zero_iff_mem.mpr a; have f := Ideal.Quotient.eq_zero_iff_mem.mpr b
      simp only [map_sub,map_neg,map_ofNat] at e f; exact four (by linear_combination -e-f)
    · have b := P.smul_mem_pointwise_smul σ _ a
      rw [show σ • P=P from hσ,smul_add,neg,cast2] at b
      have e := Ideal.Quotient.eq_zero_iff_mem.mpr a; have f := Ideal.Quotient.eq_zero_iff_mem.mpr b
      simp only [map_add,map_neg,map_ofNat] at e f; exact four (by linear_combination e+f)
  have idd : I≤D := Ideal.inertia_le_stabilizer P
  have ic := Ideal.card_inertia_eq_ramificationIdxIn (G:=𝔊) p P
  rw [ramificationIdxIn_eq_ramificationIdx p P 𝔊] at ic; change Nat.card I=_ at ic
  have hc := fix_card i (deg_i i hi) deg
  have IH := Subgroup.eq_of_le_of_card_ge (idd.trans dh) (hc ▸ lo.trans_eq ic.symm)
  have DH := le_antisymm dh (IH ▸ idd)
  have ci : Nat.card I=2 := IH ▸ hc
  have cf := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G:=𝔊) p P
  change Nat.card D=Nat.card I*_ at cf; rw [ci,DH,hc] at cf
  have f : P.inertiaDeg ℤ=1 := by omega
  have count := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G:=𝔊) p P
  change _*Nat.card I*_=_ at count; rw [ci,IsGalois.card_aut_eq_finrank,deg,f] at count
  have count2 : (p.primesOver (𝓞 K)).ncard=2 := by omega
  exact ⟨count2,mem,branches,ic.symm.trans ci,f,DH,IH,(frob_aux 5 P).1,fun σ frob ↦
    by change σ ∈ I; rw [IH,←DH]; exact frob.mem_stabilizer⟩
private lemma signs (i w : 𝓞 K) (hi : i ^ 2 = -1) (hw : w ^ 2 = w + 1) (deg : finrank ℚ K = 4) :
    let T := (span {(5:ℤ)}).primesOver (𝓞 K)
    ∃ A B : T, A≠B ∧ i-2∈A.val ∧ i+2∈B.val ∧ ∀ P : T, P=A ∨ P=B := by
  classical
  intro T
  have pmx : (span {(5:ℤ)} : Ideal ℤ).IsMaximal := Int.ideal_span_isMaximal_of_prime 5
  let V : T := Classical.choice (inferInstance : Nonempty ((span {(5:ℤ)}).primesOver (𝓞 K)))
  let H := ℚ⟮(i:K)⟯.fixingSubgroup
  have small := fix_card i (deg_i i hi) deg
  have proper : H≠⊤ := by
    intro eq; change Nat.card H=2 at small
    rw [eq,Nat.card_congr Subgroup.topEquiv.toEquiv,IsGalois.card_aut_eq_finrank,deg] at small
    omega
  obtain ⟨σ,hσ⟩ := SetLike.exists_notMem_of_ne_top H proper
  have flip := (i_image i hi σ).resolve_left (fun e ↦ hσ ((fix_root i σ).2 e))
  let W : T := ⟨σ • V.val,inferInstance,inferInstance⟩
  have cast2 : σ • (2:𝓞 K)=2 := map_ofNat (MulSemiringAction.toRingHom 𝔊 (𝓞 K) σ) 2
  have e : ∃ A B : T, i-2∈A.val ∧ i+2∈B.val := by
    rcases (fives i w hi hw deg V).2.2.1 with h|h
    · refine ⟨V,W,h,?_⟩; have h' := V.val.smul_mem_pointwise_smul σ _ h
      rw [smul_sub,flip,cast2,show -i-2= -(i+2) by ring] at h'; exact W.val.neg_mem_iff.mp h'
    · refine ⟨W,V,?_,h⟩; have h' := V.val.smul_mem_pointwise_smul σ _ h
      rw [smul_add,flip,cast2,show -i+2= -(i-2) by ring] at h'; exact W.val.neg_mem_iff.mp h'
  obtain ⟨A,B,ha,hb⟩ := e
  have ne : A≠B := by
    rintro rfl
    have five : (5:𝓞 K)∈A.val := by simpa using
      (A.val.mem_of_liesOver (span {(5:ℤ)}) (5:ℤ)).mp (mem_span_singleton_self _)
    have one := A.val.sub_mem five (A.val.sub_mem hb ha)
    rw [show (5:𝓞 K)-(i+2-(i-2))=1 by ring] at one
    exact A.2.1.ne_top ((Ideal.eq_top_iff_one _).mpr one)
  have card : Fintype.card T=2 := (Nat.card_eq_fintype_card).symm.trans (fives i w hi hw deg A).1
  have ins : ({A,B}:Finset T)=Finset.univ := Finset.eq_univ_of_card _ (by simp [ne,card])
  exact ⟨A,B,ne,ha,hb,fun P ↦ by simpa using (show P∈({A,B}:Finset T) by rw [ins]; simp)⟩
/-- **Decomposition, inertia and residue Frobenius at two and five in the Gaussian golden field.**
Here $i^2=-1$ and $w=(1+\sqrt5)/2$. At two, the whole group stabilizes the unique prime and
inertia fixes the golden subfield. At either prime over five, inertia and decomposition both
fix the Gaussian subfield. The two primes over five are distinguished by the residue of $i$.
Source: posed as an exercise in Brian Conrad, Stanford Math 248A, Homework 6, Exercise 4(iv),
p. 2, <https://math.stanford.edu/~conrad/248APage/homework/hmwk6.pdf#page=2>. Only the two ramified primes are treated here. -/
public theorem biquadratic_bad_prime_inertia (i w : 𝓞 K) (hi : i ^ 2 = -1) (hw : w ^ 2 = w + 1)
    (deg : finrank ℚ K = 4) :
    (∀ V : (span {(2:ℤ)}).primesOver (𝓞 K), let P := V.val
      ((span {(2:ℤ)}).primesOver (𝓞 K)).ncard=1 ∧ P=span {1+i} ∧ P.ramificationIdx ℤ=2 ∧
      P.inertiaDeg ℤ=2 ∧ MulAction.stabilizer 𝔊 P=⊤ ∧ P.inertia 𝔊=ℚ⟮(w:K)⟯.fixingSubgroup ∧
      fixedField (MulAction.stabilizer 𝔊 P)=⊥ ∧ fixedField (P.inertia 𝔊)=ℚ⟮(w:K)⟯ ∧
      (∃ σ : 𝔊, IsArithFrobAt ℤ σ P) ∧ ∀ σ : 𝔊, IsArithFrobAt ℤ σ P → σ • w=1-w) ∧
    (∀ V : (span {(5:ℤ)}).primesOver (𝓞 K), let P := V.val
      ((span {(5:ℤ)}).primesOver (𝓞 K)).ncard=2 ∧ 2*w-1∈P ∧ P.ramificationIdx ℤ=2 ∧
      P.inertiaDeg ℤ=1 ∧ MulAction.stabilizer 𝔊 P=ℚ⟮(i:K)⟯.fixingSubgroup ∧
      P.inertia 𝔊=ℚ⟮(i:K)⟯.fixingSubgroup ∧ fixedField (MulAction.stabilizer 𝔊 P)=ℚ⟮(i:K)⟯ ∧
      fixedField (P.inertia 𝔊)=ℚ⟮(i:K)⟯ ∧ (∃ σ : 𝔊, IsArithFrobAt ℤ σ P) ∧
      ∀ σ : 𝔊, IsArithFrobAt ℤ σ P → σ ∈ P.inertia 𝔊) ∧
    ∃ A B : (span {(5:ℤ)}).primesOver (𝓞 K), A≠B ∧ i-2∈A.val ∧ i+2∈B.val ∧ ∀ P, P=A ∨ P=B := by
  refine ⟨?_,?_,signs i w hi hw deg⟩
  · intro V; obtain ⟨c,pr,e,f,d,h,a,b⟩ := dyadic i w hi hw deg V
    exact ⟨c,pr,e,f,d,h,by rw [d,fixedField_top],by rw [h,fixedField_fixingSubgroup],a,b⟩
  · intro V; obtain ⟨c,m,-,e,f,d,h,a,b⟩ := fives i w hi hw deg V
    exact ⟨c,m,e,f,d,h,by rw [d,fixedField_fixingSubgroup],by rw [h,fixedField_fixingSubgroup],a,b⟩
end
end MetaMathlibExt
