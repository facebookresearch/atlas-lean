/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SubspaceCount
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinConductor
open Polynomial Matrix Function Submodule
public abbrev k := ZMod 3
public noncomputable def poly (S : Type*) [CommRing S] : S[X] := X^4+X^3+X^2+X+1
private lemma mon (S : Type*) [CommRing S] : (poly S).Monic := by unfold poly; monicity <;> norm_num
private lemma degree (S : Type*) [CommRing S] [Nontrivial S] : (poly S).natDegree=4 := by
  unfold poly; compute_degree <;> norm_num
public abbrev O := AdjoinRoot (poly ℤ)
public abbrev E := AdjoinRoot (poly k)
public instance fieldFact : Fact (Irreducible (poly k)) := by
  constructor; have same : cyclotomic 5 k=poly k := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [cyclotomic_prime k 5]; simp [Finset.sum_range_succ,poly]; ring
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (n := 5) (by decide : ¬3 ∣ 5)
  · rw [same]
  · rw [degree]; symm; apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    intro p hp d; have le := Nat.le_of_dvd (by decide : 0<4) d
    interval_cases p <;> first | decide | norm_num at hp

public noncomputable def ζ (S : Type*) [CommRing S] := AdjoinRoot.root (poly S)
private abbrev J := Fin 4
private noncomputable def ev (S : Type*) [CommRing S] [Nontrivial S] :
    (J → S) ≃ₗ[S] AdjoinRoot (poly S) :=
  ((AdjoinRoot.powerBasis' (mon S)).basis.reindex (finCongr (degree S))).equivFun.symm
private lemma expr {S : Type*} [CommRing S] [Nontrivial S] (v : J → S) :
    ev S v=∑ i : J, algebraMap S _ (v i)*ζ S^i.val := by
  unfold ev; rw [Module.Basis.equivFun_symm_apply]; congr 1; ext i
  rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow,Algebra.smul_def]; rfl
private lemma rootRel (S : Type*) [CommRing S] : ζ S^4+ζ S^3+ζ S^2+ζ S+1=0 := by
  have e := AdjoinRoot.mk_self (f := poly S)
  change AdjoinRoot.mk (poly S) (X^4+X^3+X^2+X+1)=0 at e
  simpa only [map_add,map_pow,map_one,AdjoinRoot.mk_X,ζ] using e
public noncomputable def π : O →+* E := AdjoinRoot.lift (f := poly ℤ) (Int.castRingHom E) (ζ k)
  (by change (X^4+X^3+X^2+X+1 : ℤ[X]).eval₂ _ _ = 0; simpa using rootRel k)
private lemma πev (v : J → ℤ) : π (ev ℤ v)=ev k (fun i => (v i : k)) := by
  rw [expr,expr,map_sum]; apply Finset.sum_congr rfl; intro i _
  simp [π,ζ,AdjoinRoot.lift_root]
private lemma πsur : Surjective π := by
  intro z; obtain ⟨v,rfl⟩ := (ev k).surjective z
  exact ⟨ev ℤ (fun i => (v i).val),by simp [πev]⟩
private lemma πzero (z : O) : π z=0 ↔ ∃ v : O, z=3*v := by
  obtain ⟨a,rfl⟩ := (ev ℤ).surjective z; rw [πev]
  constructor
  · intro h; have e := (ev k).injective (h.trans (map_zero (ev k)).symm)
    have dv (i : J) : (3:ℤ) ∣ a i := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun e i)
    refine ⟨ev ℤ (fun i => a i/3),?_⟩
    rw [show (3:O)*ev ℤ (fun i => a i/3)=(3:ℤ) • ev ℤ (fun i => a i/3) by simp [zsmul_eq_mul],
      ←map_smul]; congr 1
    ext i; exact (Int.mul_ediv_cancel' (dv i)).symm
  · rintro ⟨v,h⟩; rw [←πev,h,map_mul,map_ofNat]; have eq : (3:E)=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (algebraMap k E) (by decide : (3:k)=0)
    rw [eq,zero_mul]
public noncomputable def A : Subring O where
  carrier := {z | ∃ (a : ℤ) (u : O), z=a+3*u}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := by rintro _ _ ⟨a,u,rfl⟩ ⟨b,v,rfl⟩; exact ⟨a+b,u+v,by push_cast; ring⟩
  neg_mem' := by rintro _ ⟨a,u,rfl⟩; exact ⟨-a,-u,by push_cast; ring⟩
  mul_mem' := by rintro _ _ ⟨a,u,rfl⟩ ⟨b,v,rfl⟩; exact ⟨a*b,a*v+b*u+3*u*v,by push_cast; ring⟩
public noncomputable def multiples (n : ℤ) : Ideal A where
  carrier := {z | ∃ x : O, (z:O)=n*x}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨a+b,by simpa [mul_add] using congrArg₂ (·+·) ha hb⟩
  smul_mem' := by rintro a _ ⟨z,h⟩; exact ⟨(a:O)*z,by change (a:O)*_= _; rw [h]; ring⟩
public abbrev R := A ⧸ multiples 9
private noncomputable abbrev mk := Ideal.Quotient.mk (multiples 9)
private noncomputable def tr (z : O) : A := ⟨3*z,0,z,by simp⟩
private noncomputable def H (x : E) : R := mk (tr (πsur x).choose)
private lemma tripleEq (z : O) : mk (tr z)=H (π z) := by
  rw [H,Ideal.Quotient.eq]; change ∃ v : O, 3*z-3*(πsur (π z)).choose=9*v
  obtain ⟨v,h⟩ := (πzero (z-(πsur (π z)).choose)).mp (by rw [map_sub,(πsur _).choose_spec,sub_self])
  exact ⟨v,by linear_combination 3*h⟩
private lemma threeCancel {x y : O} (h : 3 * x = 3 * y) : x = y := by
  obtain ⟨a,rfl⟩ := (ev ℤ).surjective x; obtain ⟨b,rfl⟩ := (ev ℤ).surjective y
  have eq : (3:ℤ) • ev ℤ a=(3:ℤ) • ev ℤ b := by simpa [zsmul_eq_mul] using h
  rw [←map_smul,←map_smul] at eq
  have e := (ev ℤ).injective eq; congr 1; ext i; have := congrFun e i
  change 3*a i=3*b i at this; omega
private lemma h_inj : Injective H := by
  intro x y h; obtain ⟨a,rfl⟩ := πsur x; obtain ⟨b,rfl⟩ := πsur y
  rw [←tripleEq,←tripleEq,Ideal.Quotient.eq] at h
  obtain ⟨v,hv⟩ := h; change 3*a-3*b=9*v at hv
  have h1 : π (a-b)=0 := (πzero _).mpr ⟨v,threeCancel (by linear_combination hv)⟩
  rw [map_sub,sub_eq_zero] at h1; exact h1
private noncomputable def emb : E →+ R where
  toFun := H
  map_zero' := by
    rw [←map_zero π,←tripleEq]; change mk _=mk 0; congr 1; apply Subtype.ext; simp [tr]
  map_add' := by
    rintro x y; obtain ⟨a,rfl⟩ := πsur x; obtain ⟨b,rfl⟩ := πsur y
    rw [←map_add,←tripleEq,←tripleEq,←tripleEq,←map_add]; congr 1; apply Subtype.ext
    simp [tr,mul_add]
private lemma nil (x y : E) : emb x * emb y=0 := by
  obtain ⟨a,rfl⟩ := πsur x; obtain ⟨b,rfl⟩ := πsur y
  change H _*H _=0; rw [←tripleEq,←tripleEq,←map_mul,Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨a*b,by change 3*a*(3*b)=(9:ℤ)*(a*b); push_cast; ring⟩
private lemma decompose (x : R) : ∃ (a : Fin 3) (v : E), x=(a.val : R)+emb v := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨i,a,eq⟩ := z.property
  let j := i%3; have j0 : 0≤j := Int.emod_nonneg _ (by decide); have j3 : j<3 :=
    Int.emod_lt_of_pos _ (by decide)
  refine ⟨⟨j.toNat,by omega⟩,π (a+(i/3:ℤ)),?_⟩; change mk z=(_ : R)+H _
  rw [←tripleEq,←map_natCast mk,←map_add]; congr 1; apply Subtype.ext
  change (z:O)=((j.toNat:ℕ):O)+3*(a+(i/3:ℤ)); rw [eq]
  have hi : i=(j.toNat:ℤ)+3*(i/3) := by dsimp [j]; omega
  have hh := congrArg (fun i : ℤ => (i:O)) hi
  push_cast at hh; linear_combination hh
private lemma scalar (a : k) (v : E) : emb (a • v) = (a.val : R)*emb v := by
  have eq : a • v=a.val • v := by rw [← Nat.cast_smul_eq_nsmul k, ZMod.natCast_zmod_val]
  rw [eq,map_nsmul,nsmul_eq_mul]
private lemma nine : (9:R)=0 := by
  change mk ((9:ℕ):A)=0; rw [Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨1,by change (9:O)=(9:ℤ)*(1:O); norm_num⟩
private lemma offUnit (i : Fin 3) (x : E) (h : i ≠ 0) : IsUnit ((i.val:R) + emb x) := by
  have sq := nil x x; fin_cases i
  · contradiction
  · apply isUnit_iff_exists.mpr; refine ⟨1-emb x,?_,?_⟩ <;> dsimp <;> linear_combination -sq
  · apply isUnit_iff_exists.mpr; refine ⟨5-25*emb x,?_,?_⟩ <;> dsimp <;>
      linear_combination (norm := ring) nine - 25*sq - 5*(emb x)*nine
public noncomputable def image (W : Submodule k E) : Ideal R where
  carrier := emb '' (W : Set E)
  zero_mem' := ⟨0,W.zero_mem,map_zero emb⟩
  add_mem' := by rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩; exact ⟨a+b,W.add_mem ha hb,map_add emb ..⟩
  smul_mem' := by
    rintro a _ ⟨b,hb,rfl⟩; obtain ⟨i,c,rfl⟩ := decompose a
    exact ⟨(i.val:k) • b,W.smul_mem _ hb,by simp [scalar,add_mul,nil,ZMod.val_natCast_of_lt i.isLt]⟩
public noncomputable def pre (I : Ideal R) : Submodule k E where
  carrier := {x | emb x ∈ I}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change emb (x+y)∈I; rw [map_add]; exact I.add_mem hx hy
  smul_mem' := by intro a x h; change emb (a • x)∈I; rw [scalar]; exact Ideal.mul_mem_left I _ h
private lemma back (W : Submodule k E) : pre (image W)=W := by
  ext x; change (∃ a∈W, emb a=emb x) ↔ x∈W
  constructor
  · rintro ⟨a,h,e⟩; exact h_inj e ▸ h
  · intro h; exact ⟨x,h,rfl⟩
private lemma forth (I : Ideal R) (h : I ≠ ⊤) : image (pre I) = I := by
  ext x; constructor
  · rintro ⟨a,ha,rfl⟩; exact ha
  · intro hx; obtain ⟨i,a,rfl⟩ := decompose x; by_cases e : i=0
    · subst i; simpa using (show emb a∈image (pre I) from ⟨a,by change emb a∈I; simpa using hx,rfl⟩)
    · exact (h (Ideal.eq_top_of_isUnit_mem _ hx (offUnit _ _ e))).elim
private lemma proper (W : Submodule k E) : image W ≠ ⊤ := by
  intro eq; have mem : (1:R)∈image W := eq ▸ Submodule.mem_top
  obtain ⟨z,_,hz⟩ := mem; have no := nil z z; rw [hz,one_mul] at no
  have collapse : emb (1:E)=emb 0 := by rw [map_zero]; calc
    _ = 1*emb 1 := (one_mul _).symm
    _ = 0 := by rw [no,zero_mul]
  exact one_ne_zero (h_inj collapse)
public noncomputable def ideals : Submodule k E ≃ {I : Ideal R // I≠⊤} where
  toFun W := ⟨image W,proper W⟩
  invFun I := pre I.val
  left_inv := back
  right_inv I := Subtype.ext (forth I.val I.property)
private lemma rankE : Module.finrank k E=4 := by
  rw [← (ev k).finrank_eq]; simp
private instance finE : Finite E := Finite.of_equiv (J → k) (ev k).toEquiv
private lemma tally (i : Fin 5) : Nat.card {I : {I : Ideal R // I≠⊤} // Module.finrank k
    (pre I.val)=i.val}=
    ![1,40,130,40,1] i := by
  let q : {I : {I : Ideal R // I≠⊤} // Module.finrank k (pre I.val)=i.val} ≃
      {W : Submodule k E // Module.finrank k W=i.val} := ideals.symm.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr q,Submodule.card_submodule_finrank_eq_gaussBinom,rankE]
  simp only [Nat.card_zmod]
  fin_cases i <;> decide +kernel
public def generated {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) :=
  ∃ v : Fin n → S, Ideal.span (Set.range v)=I
public def least {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) :=
  generated I n ∧ ∀ m, generated I m → n≤m
private lemma spanH {n : ℕ} (v : Fin n → E) :
    Ideal.span (Set.range (emb ∘ v))=image (Submodule.span k (Set.range v)) := by
  let L := Ideal.span (Set.range (emb ∘ v))
  have sub : Submodule.span k (Set.range v) ≤ pre L := by
    apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span (Set.mem_range_self i : emb (v i) ∈ Set.range (emb ∘ v))
  apply le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨i,rfl⟩; exact ⟨v i,Submodule.subset_span (Set.mem_range_self i),rfl⟩
  · rintro _ ⟨a,ha,rfl⟩; exact sub ha
private lemma genRank (W : Submodule k E) : least (image W) (Module.finrank k W) := by
  classical
  constructor
  · let b := Module.finBasis k W
    refine ⟨emb ∘ (W.subtype ∘ b),?_⟩; rw [spanH]; congr 1
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
  · rintro n ⟨v,hv⟩
    have mem (i : Fin n) : ∃ a ∈ W, emb a=v i := by
      change v i ∈ image W; rw [←hv]; exact Ideal.subset_span (Set.mem_range_self i)
    choose a ha he using mem
    have eq : emb ∘ a=v := funext he
    rw [← eq,spanH] at hv; have same := congrArg pre hv; simp only [back] at same
    rw [←same]; exact (finrank_range_le_card a).trans_eq (Fintype.card_fin _)
private noncomputable def trip : O →+ A where
  toFun := tr
  map_zero' := Subtype.ext (by simp [tr])
  map_add' x y := Subtype.ext (by simp [tr,mul_add])
private lemma factorMap : Ideal.map mk (multiples 3)=image ⊤ := by
  ext x; rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]; constructor
  · rintro ⟨z,⟨b,h⟩,rfl⟩
    exact ⟨π b,Submodule.mem_top,(tripleEq b).symm.trans (congrArg mk (Subtype.ext
      (by simpa [tr] using h.symm)))⟩
  · rintro ⟨v,_,rfl⟩; obtain ⟨z,rfl⟩ := πsur v
    exact ⟨tr z,⟨z,by simp [tr]⟩,tripleEq z⟩
private lemma conductorLeast : least (multiples 3) 4 := by
  constructor
  · let v (i : Fin 4) := tr (ζ ℤ^i.val)
    refine ⟨v,le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩; exact ⟨ζ ℤ^i.val,by simp [v,tr]⟩
    · rintro z ⟨x,h⟩; obtain ⟨a,rfl⟩ := (ev ℤ).surjective x
      have eq : z=trip (ev ℤ a) := Subtype.ext (by simpa [trip,tr] using h)
      rw [eq,expr,map_sum]; apply Submodule.sum_mem; intro i _
      have sc : trip (algebraMap ℤ O (a i)*ζ ℤ^i.val)=(a i) • v i := by
        change trip _=(a i) • trip (ζ ℤ^i.val); rw [←map_zsmul]; congr 1; simp [zsmul_eq_mul]
      rw [sc]; exact (Ideal.span (Set.range v)).toAddSubgroup.zsmul_mem (Ideal.subset_span
        (Set.mem_range_self i)) _
  · rintro n ⟨v,hv⟩; have m := (genRank (⊤ : Submodule k E)).2 n
    simp only [finrank_top,rankE] at m
    apply m; refine ⟨mk ∘ v,?_⟩; rw [←factorMap,←hv,Ideal.map_span,Set.range_comp]
public noncomputable def γ : E := 2+ζ k
public def period : Fin 4 → ℕ := ![40,40,40,10]
private abbrev V := J → k
private def shift (v : V) : V := ![-v 3,v 0-v 3,v 1-v 3,v 2-v 3]
private def step (v : V) : V := v+v+shift v
private def delta (j : Fin 4) (v : V) : V :=
  ![shift v,shift (shift v),shift (shift v)+shift v+shift v,shift (shift v)+shift (shift
    (shift v))] j
private def oneV : V := ![1,0,0,0]
private lemma ev1 : ev k oneV=1 := by rw [expr]; simp [oneV,Fin.sum_univ_succ]
private lemma move (v : V) : ev k (shift v)=ev k v*ζ k := by
  rw [expr,expr]; simp [shift,Fin.sum_univ_succ]
  linear_combination -(AdjoinRoot.of (poly k) (v 3))*rootRel k
private lemma stepEq (v : V) : ev k (step v)=γ*ev k v := by
  rw [step,map_add,map_add,move]; unfold γ; ring
public noncomputable def δ (j : Fin 4) := ev k (delta j oneV)
private lemma deltaEq (j : Fin 4) (v : V) : ev k (delta j v)=ev k v * δ j := by
  fin_cases j <;> simp [δ,delta,move,ev1] <;> ring
private def decode (n : ℕ) : V := ![((n%3 : ℕ):k),(((n/3)%3 : ℕ):k),(((n/9)%3 : ℕ):k),
    (((n/27)%3 : ℕ):k)]
private def tab (i : Fin 80) := decode (#[1,5,13,29,48,14,31,34,40,79,36,71,23,76,30,32,27,53,
    24,57,73,51,20,70,18,63,4,11,52,
    22,74,47,3,15,39,77,35,42,56,65,2,7,26,55,69,25,62,59,80,41,72,49,16,44,60,61,54,67,
    12,33,38,66,10,50,9,45,8,19,68,17,37,64,6,21,78,43,58,75,28,46].getD i.val 0)
private lemma cycle (i : Fin 80) : step (tab i)=tab (i+1) :=
  (by decide +kernel : ∀ i : Fin 80, step (tab i)=tab (i+1)) i
private lemma powers (n : ℕ) : ev k (tab (Fin.ofNat 80 n))=γ^n := by
  induction n with
  | zero => rw [show tab (Fin.ofNat 80 0)=oneV by decide +kernel,ev1,pow_zero]
  | succ n ih => rw [show Fin.ofNat 80 (n+1)=Fin.ofNat 80 n+1 by exact (Fin.ofNat_add n
      (1 : Fin 80)).symm,←cycle,stepEq,ih,pow_succ']
private lemma pow80 : γ^80=1 := by
  rw [←powers,show tab (Fin.ofNat 80 80)=oneV by decide +kernel,ev1]
private lemma gn : γ≠0 := by intro h; have eq := pow80; rw [h] at eq; norm_num at eq
private def linearV (j : Fin 4) (a b : k) := a • oneV+b • delta j oneV
private lemma evLinear (j : Fin 4) (a b : k) : ev k (linearV j a b) =
    algebraMap k E a+algebraMap k E b*δ j := by
      rw [linearV,map_add,map_smul,map_smul,ev1]; simp [δ,Algebra.smul_def]
private noncomputable def lineMap (z : E) (j : Fin 4) : (k × k) →ₗ[k] E where
  toFun q := z*(algebraMap k E q.1+algebraMap k E q.2*δ j)
  map_add' a b := by simp; ring
  map_smul' c a := by simp [Algebra.smul_def]; ring
public noncomputable def plane (z : E) (j : Fin 4) := (lineMap z j).range
private lemma inPlane (y z : E) (j : Fin 4) : y ∈ plane z j ↔
    ∃ a b : k, z*(algebraMap k E a+algebraMap k E b*δ j)=y := by
  constructor
  · rintro ⟨⟨a,b⟩,h⟩; exact ⟨a,b,h⟩
  · rintro ⟨a,b,h⟩; exact ⟨(a,b),h⟩
private lemma rankPlane (z : E) (hz : z ≠ 0) (j : Fin 4) : Module.finrank k (plane z j) = 2 := by
  have checked : ∀ (j : Fin 4) (a b c d : k), linearV j a b=linearV j c d → a=c ∧ b=d := by
    decide +kernel
  have inj : Injective (lineMap z j) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h; change z*_=z*_ at h; apply Prod.ext
    all_goals have eq := mul_left_cancel₀ hz h; rw [←evLinear,←evLinear] at eq
    · exact (checked j a b c d ((ev k).injective eq)).1
    · exact (checked j a b c d ((ev k).injective eq)).2
  rw [plane,LinearMap.finrank_range_of_inj inj]; simp
private def member (j : Fin 4) (v : V) : Bool := decide (∃ a b : k, linearV j a b=v)
private lemma memTest (j : Fin 4) (v : V) : member j v=true ↔ ev k v∈plane 1 j := by
  rw [member,decide_eq_true_eq,inPlane]; simp only [one_mul,←evLinear,(ev k).injective.eq_iff]
private def tests (i j : Fin 4) (s : Fin 80) :=
  (member j (tab s) && member j (delta i (tab s)))=true ↔ i=j ∧ s.val%period i=0
private instance testDec (i j : Fin 4) (s : Fin 80) : Decidable (tests i j s) := by
  unfold tests; infer_instance
private lemma verified : ∀ (i j : Fin 4) (s : Fin 80), tests i j s := by decide +kernel
private lemma positions (i j : Fin 4) (n : ℕ) :
    γ^n ∈ plane 1 j ∧ γ^n*δ i ∈ plane 1 j ↔ i=j ∧ (n%80)%period i=0 := by
  have e := verified i j (Fin.ofNat 80 n); unfold tests at e
  rw [Bool.and_eq_true,memTest,memTest,deltaEq,powers] at e; exact e
private lemma oneIn (j : Fin 4) (z : E) : z∈plane z j := (inPlane ..).mpr ⟨1,0,by simp⟩
private lemma nextIn (j : Fin 4) (z : E) : z*δ j∈plane z j := (inPlane ..).mpr ⟨0,1,by simp⟩
private lemma remove (z r : E) (j : Fin 4) (y : E) (h : r * z = 1) (mem : y ∈ plane z j) :
    r*y ∈ plane 1 j := by
  obtain ⟨a,b,eq⟩ := (inPlane ..).mp mem
  exact (inPlane ..).mpr ⟨a,b,by rw [←eq,←mul_assoc,h]⟩
public abbrev Pos := (j : Fin 4) × Fin (period j)
public abbrev Planes := {W : Submodule k E // Module.finrank k W=2}
public noncomputable def named (i : Pos) : Planes := ⟨plane (γ^i.2.val) i.1, rankPlane _
    (pow_ne_zero _ gn) _⟩
public lemma periodData : ∀ i : Fin 4, period i ∣ 80 ∧ 0<period i ∧ period i ≤ 80 := by decide
private lemma classify : Bijective named := by
  classical
  have inj : Injective named := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq; have e := congrArg Subtype.val eq
    change plane (γ^a.val) i=plane (γ^b.val) j at e
    have le := (periodData j).2.2; have hb := b.isLt
    have rr : γ^(80-b.val)*γ^b.val=1 := by rw [←pow_add, Nat.sub_add_cancel (by omega),pow80]
    have h1 := remove _ _ _ _ rr (e ▸ oneIn i (γ^a.val))
    have h2 := remove _ _ _ _ rr (e ▸ nextIn i (γ^a.val))
    rw [←pow_add] at h1; rw [←mul_assoc,←pow_add] at h2
    obtain ⟨id,center⟩ := (positions i j _).mp ⟨h1,h2⟩; subst j
    have dv := (periodData i).1
    rw [Nat.mod_mod_of_dvd _ dv] at center
    have ha := a.isLt; have eq' : a.val=b.val := by
      fin_cases i <;> norm_num [period] at ha hb center ⊢ <;> omega
    obtain rfl := Fin.ext eq'; rfl
  let : Fintype Planes := Fintype.ofFinite _
  apply (Fintype.bijective_iff_injective_and_card named).mpr; refine ⟨inj,?_⟩
  have c : Fintype.card Pos=130 := by decide +kernel
  rw [c,Fintype.card_eq_nat_card,Submodule.card_submodule_finrank_eq_gaussBinom,rankE,
    Nat.card_zmod]; decide +kernel
private lemma translate (z w : E) (j : Fin 4) :
    (fun y => z*y) '' (plane w j : Set E) = (plane (z*w) j : Set E) := by
  ext y; constructor
  · rintro ⟨u,hu,rfl⟩; obtain ⟨a,b,rfl⟩ := (inPlane ..).mp hu
    exact (inPlane ..).mpr ⟨a,b,mul_assoc ..⟩
  · intro hy; obtain ⟨a,b,rfl⟩ := (inPlane ..).mp hy
    exact ⟨_,(inPlane ..).mpr ⟨a,b,rfl⟩,(mul_assoc ..).symm⟩
private lemma wrapPlane (j : Fin 4) : plane (γ^period j) j=plane 1 j := by
  have member' := (positions j j (period j)).mpr ⟨rfl,by fin_cases j <;> decide⟩
  apply Submodule.eq_of_le_of_finrank_eq _ ((rankPlane _ (pow_ne_zero _ gn) _).trans
    (rankPlane _ one_ne_zero _).symm)
  intro y hy; obtain ⟨a,b,rfl⟩ := (inPlane ..).mp hy
  have h := (plane 1 j).add_mem ((plane 1 j).smul_mem a member'.1) ((plane 1 j).smul_mem b
    member'.2)
  convert h using 1; simp [Algebra.smul_def]; ring
private lemma turn (j : Fin 4) (e : Fin (period j)) :
    (fun y => γ*y) '' (plane (γ^e.val) j : Set E) = (plane (γ^((e.val+1)%period j)) j : Set E) := by
  rw [translate,←pow_succ']; by_cases h : e.val+1<period j
  · rw [Nat.mod_eq_of_lt h]
  · have eq : e.val+1=period j := by have := e.isLt; omega
    rw [eq,Nat.mod_self,pow_zero,wrapPlane]
private lemma relation : δ 3^2 + δ 3-1=0 := by
  have eq : δ 3=ζ k^2+ζ k^3 := by simp [δ,delta,move,ev1]; ring
  rw [eq]; linear_combination (ζ k^2+ζ k-1)*rootRel k
private lemma fieldSize : Nat.card E=81 := by
  rw [←Nat.card_congr (ev k).toEquiv,Nat.card_eq_fintype_card]; decide +kernel
public noncomputable def nineField : Subfield E := by
  let W := plane 1 3
  have one : (1:E)∈W := oneIn ..
  have mul {x y : E} (hx : x∈W) (hy : y∈W) : x*y∈W := by
    obtain ⟨a,b,rfl⟩ := (inPlane ..).mp hx; obtain ⟨c,d,rfl⟩ := (inPlane ..).mp hy
    refine (inPlane ..).mpr ⟨a*c+b*d,a*d+b*c-b*d,?_⟩; simp only [one_mul,map_mul,map_add,map_sub]
    linear_combination -(algebraMap k E b)*(algebraMap k E d)*relation
  have powers {x : E} (h : x∈W) (n : ℕ) : x^n∈W := by
    induction n with
    | zero => simpa using one
    | succ n ih => simpa [pow_succ] using mul ih h
  exact { carrier := W, zero_mem' := W.zero_mem, one_mem' := one, add_mem' := W.add_mem,
          neg_mem' := W.neg_mem, mul_mem' := mul, inv_mem' := by
            intro x hx; by_cases h : x=0
            · subst x; simp
            · let _ := Fintype.ofFinite E
              have eq := FiniteField.pow_card_sub_one_eq_one x h
              rw [Fintype.card_eq_nat_card,fieldSize] at eq
              have pow : x^79=x⁻¹ := eq_inv_of_mul_eq_one_left (by simpa only [←pow_succ] using eq)
              rw [←pow]; exact powers hx 79 }
private lemma cardNine : Nat.card nineField=9 := by
  change Nat.card (plane 1 3)=9
  rw [Module.natCard_eq_pow_finrank (K := k),rankPlane _ one_ne_zero,Nat.card_zmod]; decide
private lemma allScalars (x : E) (hx : x ≠ 0) : ∃ n : Fin 80, x = γ ^ n.val := by
  obtain ⟨v,rfl⟩ := (ev k).surjective x
  have h : v≠0 := by intro h; rw [h,map_zero] at hx; contradiction
  obtain ⟨n,hn⟩ := (by decide +kernel : ∀ v : V, v≠0 → ∃ n : Fin 80, tab n=v) v h
  exact ⟨n,by rw [←powers,←hn]; simp⟩
private lemma modPlane (j : Fin 4) (n : ℕ) : plane (γ^n) j=plane (γ^(n%period j)) j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq := congrArg (fun W : Submodule k E => (fun y => γ*y) '' (W : Set E)) ih
    rw [translate, ←pow_succ'] at eq
    have e : n%period j<period j := Nat.mod_lt _ (periodData j).2.1
    have t := turn j ⟨_,e⟩
    have mod : (n%period j+1)%period j=(n+1)%period j := by rw [Nat.mod_add_mod]
    rw [mod] at t; exact SetLike.coe_injective (eq.trans t)
public abbrev PU := {I : {I : Ideal R // I≠⊤} // Module.finrank k (pre I.val)=2}
public noncomputable def atPos (p : Pos) : PU :=
  ⟨ideals (named p).val,by change Module.finrank k (pre (image _))=2; rw [back]; exact
    (named p).property⟩
private lemma atAll : Bijective atPos := by
  let e : Planes ≃ PU := ideals.subtypeEquiv (by
    intro W
    change _ ↔ Module.finrank k (pre (image W))=2
    rw [back])
  exact e.bijective.comp classify
public def scalarImage (I : Ideal R) : Set R := {y | ∃ z : O, mk (tr z)∈I ∧ mk (tr ((2+ζ ℤ)*z))=y}
private lemma nextScalar (p : Pos) : scalarImage (atPos p).val.val =
    ((atPos ⟨p.1,⟨(p.2.val+1)%period p.1,Nat.mod_lt _ (periodData p.1).2.1⟩⟩).val.val : Set R) := by
  obtain ⟨j,i⟩ := p
  have proj : π (2+ζ ℤ)=γ := by
    rw [map_add,map_ofNat]; congr 1; exact AdjoinRoot.lift_root ..
  have im (W : Submodule k E) : scalarImage (image W)=emb '' ((fun y => γ*y) '' (W : Set E)) := by
    ext y; constructor
    · rintro ⟨z,h,rfl⟩; rw [tripleEq] at h; obtain ⟨v,hv,eq⟩ := h
      change emb v=emb (π z) at eq; obtain e := h_inj eq
      refine ⟨γ*(π z),⟨π z,e ▸ hv,rfl⟩,?_⟩
      rw [tripleEq,map_mul π,proj]; rfl
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩; obtain ⟨z,rfl⟩ := πsur v
      exact ⟨z,⟨_,hv,(tripleEq _).symm⟩,by rw [tripleEq,map_mul π,proj]; rfl⟩
  change scalarImage (image (plane (γ^i.val) j))=_; rw [im,turn]; rfl
private lemma short (W : Planes) : (∃ e : Fin 10, W.val=plane (γ^e.val) 3) ↔
    ∃ a : E, a≠0 ∧ (W.val : Set E)=(fun x => a*x) '' (nineField : Set E) := by
  constructor
  · rintro ⟨e,h⟩; refine ⟨γ^e.val,pow_ne_zero _ gn,?_⟩
    change _=(fun x => γ^e.val*x) '' (plane 1 3 : Set E); rw [h,translate,mul_one]
  · rintro ⟨a,h,eq⟩; obtain ⟨n,rfl⟩ := allScalars a h
    change (W.val : Set E)=(fun x => γ^n.val*x) '' (plane 1 3 : Set E) at eq
    rw [translate,mul_one] at eq
    exact ⟨⟨n.val%10,Nat.mod_lt _ (by decide)⟩,(SetLike.coe_injective eq).trans (modPlane 3 n.val)⟩
private lemma conductor (z : O) : (∀ y : O, z*y ∈ A) ↔ ∃ w : O, z=3*w := by
  have three : (3:E)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap k E) (by decide : (3:k)=0)
  have scalarA {u : O} (hu : u∈A) : ∃ a : k, π u=algebraMap k E a := by
    obtain ⟨a,v,rfl⟩ := hu
    exact ⟨(a:k),by rw [map_add,map_mul,map_ofNat,three,zero_mul,add_zero]; simp⟩
  constructor
  · intro h
    obtain ⟨a,ha⟩ := scalarA (show z∈A by simpa using h 1)
    obtain ⟨b,hb⟩ := scalarA (h (ζ ℤ))
    rw [map_mul,ha,show π (ζ ℤ)=ζ k by exact AdjoinRoot.lift_root ..] at hb
    have eq : ev k ![0,a,0,0]=ev k ![b,0,0,0] := by
      simpa [expr,Fin.sum_univ_succ] using hb
    have h0 : a=0 := congrFun ((ev k).injective eq) 1
    apply (πzero z).mp; rw [ha,h0,map_zero]
  · rintro ⟨w,rfl⟩ y; exact ⟨0,w*y,by simp [mul_assoc]⟩
private lemma cyclo : poly ℤ=cyclotomic 5 ℤ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [cyclotomic_prime ℤ 5]; simp [poly,Finset.sum_range_succ]; ring
end SteinConductor
open SteinConductor

/-- **The four scalar orbits of conductor-three ideal planes.**
For $O=\mathbb Z[\zeta_5]$ and $A=\mathbb Z+3O$, the proper ideals in $A/9O$ have
least generator numbers $0,1,2,3,4$ with counts $1,40,130,40,1$. The conductor $3O$
needs four generators already over $A$. On the 130 ideal planes of $3O/9O$, the
scalar $2+\zeta_5$ has four orbits of lengths $40,40,40,10$. The ten planes in the
short orbit are exactly the lines over the nine-element subfield of $O/3O$.

Source: posed as an exercise in William Stein, *Algebraic Number Theory, a Computational Approach*,
[Ch. 20, Exercise 29, p. 205](https://wstein.org/books/ant/ant.pdf#page=205).
The exercise asks for an ideal needing more than two generators. The example, the
generator counts and the scalar orbits are derived here. -/
public theorem the_four_scalar_orbits_of_conductor_three_ideal_planes :
    (∀ i : Fin 5, Nat.card {I : {I : Ideal R // I≠⊤} // Module.finrank k (pre I.val)=i.val}=
      ![1,40,130,40,1] i) ∧ (∀ I : {I : Ideal R // I≠⊤}, least I.val (Module.finrank k
        (pre I.val))) ∧
    least (multiples 3) 4 ∧ Function.Bijective atPos ∧
    (∀ p : Pos, scalarImage (atPos p).val.val=
      ((atPos ⟨p.1,⟨(p.2.val+1)%period p.1,Nat.mod_lt _ (periodData p.1).2.1⟩⟩).val.val : Set R)) ∧
    poly ℤ=Polynomial.cyclotomic 5 ℤ ∧ Function.Surjective π ∧ Nat.card E=81 ∧
    (∀ z : O, π z=0 ↔ ∃ w : O, z=3*w) ∧ (∀ z : O, (∀ y : O, z*y ∈ A) ↔ ∃ w : O, z=3*w) ∧
    Nat.card nineField=9 ∧ (∀ W : Planes, (∃ e : Fin 10, W.val=plane (γ^e.val) 3) ↔
      ∃ a : E, a≠0 ∧ (W.val : Set E)=(fun x => a*x) '' (nineField : Set E)) := by
  exact ⟨tally,fun I => by
      simpa only [forth I.val I.property] using genRank (pre I.val),conductorLeast,atAll,
    nextScalar,cyclo,πsur,fieldSize,πzero,conductor,cardNine,short⟩
end MetaMathlibExt
