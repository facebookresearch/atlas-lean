/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import MathlibExt.NumberTheory.QuadraticForms.AlignedForms
public import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MinusFiftyEight

open NumberField
open scoped nonZeroDivisors
private abbrev K := QuadraticAlgebra ℚ (-58) 0
@[expose] public local instance noRoot : Fact (∀ x : ℚ,x^2≠ -58+0*x) :=
  ⟨fun x h => by nlinarith [sq_nonneg x]⟩
@[expose] public local instance nf : NumberField (QuadraticAlgebra ℚ (-58) 0) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance
private abbrev O := 𝓞 K
private def w : K := ⟨0,1⟩
private lemma sqW : w^2=((-58:ℤ):K) := by decide +kernel
private lemma sf : Squarefree (-58:ℤ) := by rw [←Int.squarefree_natAbs]; decide +kernel
private lemma disc : discr K= -232 := by
  exact (discr_eq_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sqW sf (by decide)).trans
    (by decide)
private lemma ints (z : K) : z ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,z=⟨a,b⟩ := by
  rw [mem_integralClosure_iff_of_sq_eq (QuadraticAlgebra.finrank_eq_two ..) sqW sf (by decide)]
  simp only [show (-58:ℤ)%4≠1 by decide,ite_false]
  apply exists_congr; intro a; apply exists_congr; intro b
  have e : (a:K)+b*w=(⟨a,b⟩:K) := by ext <;> simp [w]
  rw [e]
private lemma card : Nat.card (ClassGroup O)=2 := by
  obtain ⟨δ,h⟩ := exists_sq_eq_discr (K:=K) (QuadraticAlgebra.finrank_eq_two ..)
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let t : ℂ := Complex.I*(Real.sqrt 232:ℝ)
  have e : (σ δ)^2=t^2 := by rw [←map_pow,h,map_intCast,disc]; simp [t,mul_pow,←Complex.ofReal_pow]
  have ex : ∃ z : K,z^2=(discr K:ℤ) ∧ σ z=t := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with a|a
    · exact ⟨δ,h,a⟩
    · exact ⟨-δ,by simpa using h,by simp [a]⟩
  obtain ⟨z,hz,hσ⟩ := ex
  exact (natCard_classGroup_integralClosure_eq_gaussClassNumber (K:=K) (D:=discr K)
    (by rw [disc]; decide) σ hz (by simpa [t,disc] using hσ)
    (mem_integralClosure_iff_of_sq_eq_discr (QuadraticAlgebra.finrank_eq_two ..) hz)).trans
      (by rw [disc]; decide +kernel)
private def root : O := ⟨w,(ints w).mpr ⟨0,1,rfl⟩⟩
private lemma rootSq : root^2= -58 := by apply Subtype.ext; exact sqW
private def I : Ideal O := Ideal.span {2,root}
private lemma squareIdeal : I^2=Ideal.span {(2:O)} := by
  let L := I*I
  have a : (2:O) ∈ I := Ideal.subset_span (Set.mem_insert ..)
  have b : root ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have rr : root*root= -58 := by simpa [sq] using rootSq
  rw [sq]; apply le_antisymm
  · rw [I,Ideal.span_pair_mul_span_pair]; apply Ideal.span_le.mpr; intro v hv
    change v ∈ ({2*2,2*root,root*2,root*root}:Set O) at hv
    change v ∈ (Ideal.span {(2:O)}:Ideal O); rw [Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl|rfl
    exacts [dvd_mul_right ..,dvd_mul_right ..,dvd_mul_left ..,⟨-29,by rw [rr]; norm_num⟩]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h := L.add_mem (L.mul_mem_left 15 (show (2:O)*2 ∈ L from Ideal.mul_mem_mul a a))
      (Ideal.mul_mem_mul b b)
    rwa [rr,show (15:O)*(2*2)+ -58=2 by norm_num] at h
private def val (a b : ℤ) : ℤ := a^2+58*b^2
private lemma N (a b : ℤ) : QuadraticAlgebra.norm (⟨a,b⟩:K)=(val a b:ℤ) := by
  simp [QuadraticAlgebra.norm_def,val]; ring
private lemma vpos (a b : ℤ) : 0≤val a b := by unfold val; positivity
private lemma units (u : Oˣ) : u=1 ∨ u= -1 := by
  obtain ⟨a,b,ab⟩ := (ints (u.val.val:K)).mp u.val.property
  obtain ⟨c,d,cd⟩ := (ints (u.inv.val:K)).mp u.inv.property
  have vv := congrArg (fun y : O => QuadraticAlgebra.norm y.val) u.val_inv
  change QuadraticAlgebra.norm (u.val.val*u.inv.val)=QuadraticAlgebra.norm (1:K) at vv
  rw [map_one] at vv
  rw [map_mul,ab,cd,N,N] at vv
  have eq : val a b*val c d=1 := by exact_mod_cast vv
  have v : val a b=1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp eq with H|H
    · exact H.1
    · linarith [vpos a b,H.1]
  change a^2+58*b^2=1 at v
  have B : b=0 := by
    by_contra h; have := (show 1≤b^2 from (sq_pos_of_ne_zero h)); nlinarith [sq_nonneg a]
  subst b; simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at v
  rcases sq_eq_one_iff.mp v with rfl|en
  · exact Or.inl (Units.ext (Subtype.ext ab))
  · subst a; exact Or.inr (Units.ext (Subtype.ext ab))
private lemma nonprincipal : ¬I.IsPrincipal := by
  rintro ⟨z,eq⟩
  have eq' : I=Ideal.span {z} := eq
  have E := squareIdeal
  rw [eq',Ideal.span_singleton_pow,Ideal.span_singleton_eq_span_singleton] at E
  obtain ⟨u,hu⟩ := E
  obtain ⟨a,b,ab⟩ := (ints (z.val:K)).mp z.property
  have zsq : z^2=2 ∨ z^2= -2 := by
    rcases units u with h|h <;> rw [h] at hu
    · exact Or.inl (by simpa using hu)
    · exact Or.inr (by simpa using congrArg Neg.neg hu)
  have hn : (val a b)^2=4 := by
    rcases zsq with h|h
    all_goals
      have e := congrArg (fun y : O => QuadraticAlgebra.norm y.val) h
      change QuadraticAlgebra.norm (z.val^2)=_ at e
      rw [map_pow,ab,N] at e
      exact_mod_cast e.trans (by decide +kernel : _=(4:ℚ))
  have H : val a b=2 := by nlinarith [vpos a b]
  change a^2+58*b^2=2 at H
  by_cases B : b=0
  · subst b; have h := congrArg (Int.castRingHom (ZMod 4)) H
    norm_num [map_ofNat] at h
    exact (by decide +kernel : ∀ x : ZMod 4,x^2≠2) _ h
  · have := (show 1≤b^2 from (sq_pos_of_ne_zero B)); nlinarith [sq_nonneg a]
private lemma nz : I≠0 :=
  fun e => nonprincipal (e ▸ (show (⊥:Ideal O).IsPrincipal from ⟨0,by simp⟩))
private def idealN : (Ideal O)⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero nz⟩
private lemma generator : orderOf (ClassGroup.mk0 idealN)=2 := by
  apply orderOf_eq_prime
  · rw [←map_pow,ClassGroup.mk0_eq_one_iff]; change (I^2).IsPrincipal
    rw [squareIdeal]; infer_instance
  · exact fun h => nonprincipal ((ClassGroup.mk0_eq_one_iff _).mp h)

private lemma primeIdeal : I.IsPrime := by
  obtain ⟨P,hP,hS,_⟩ := (primeDecomposition_kroneckerSym_discr (K:=K)
    (QuadraticAlgebra.finrank_eq_two ..) Nat.prime_two).1 (by rw [disc]; decide +kernel)
  have hS' : Ideal.span {(2:O)}=P^2 := hS
  have i : I≤P := by
    intro t ht; have h : t*t ∈ I^2 := by rw [sq]; exact Ideal.mul_mem_mul ht ht
    rw [squareIdeal,hS',sq] at h
    exact (hP.mem_or_mem ((Ideal.mul_le_left: P*P≤P) h)).elim id id
  have q : P≤I := by
    have h : I*I=P*P := by rw [←sq,←sq,squareIdeal]; exact hS
    exact (Ideal.dvd_iff_le.mp (by
      obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr i
      have eq : (P*P)*(L*L)=P*P := by simpa [hL,mul_comm,mul_left_comm,mul_assoc] using h
      have nzP : P≠0 := fun e => nz (le_antisymm (e ▸ i) bot_le)
      have e := mul_left_cancel₀ (mul_ne_zero nzP nzP) (eq.trans (mul_one _).symm)
      have U : IsUnit L := (isUnit_mul_self_iff.mp (e ▸ isUnit_one))
      have t : L=1 := (Ideal.isUnit_iff.mp U).trans Ideal.one_eq_top.symm
      rw [hL,t,mul_one]))
  exact (le_antisymm i q) ▸ hP
private abbrev form₁ (p : ℕ) := ∃ x y : ℤ,(p:ℤ)=x^2+58*y^2
private abbrev form₂ (p : ℕ) := ∃ x y : ℤ,(p:ℤ)=2*x^2+29*y^2
private lemma choiceForm (p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2)
    (s : quadraticSplittingSign K p = 1) : form₁ p ∨ form₂ p := by
  let factP : Fact p.Prime := ⟨hp⟩
  rw [quadraticSplittingSign_eq_kroneckerSym_discr (QuadraticAlgebra.finrank_eq_two ..) hp,disc,
    kroneckerSym_prime _ p hp] at s
  simp only [kroneckerAtPrime,ite_eq_right h₂,dite_eq_left hp] at s
  have neg : ((-232:ℤ):ZMod p)≠0 := fun z => by
    rw [(legendreSym.eq_zero_iff p _).mpr z] at s; contradiction
  obtain ⟨r,hr⟩ := (legendreSym.eq_one_iff p neg).mp s
  have two : (2:ZMod p)≠0 := by
    have t := ZMod.prime_ne_zero p 2 h₂; simpa using t
  let y := r/2
  have mod : y^2+58=0 := by dsimp [y]; push_cast at hr; field_simp; linear_combination -hr
  obtain ⟨t,ht⟩ := ZMod.intCast_surjective y
  have div : (p:ℤ) ∣ t^2+58 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; rwa [ht])
  obtain ⟨c,hc⟩ := div
  let f : ℤ × ℤ × ℤ := (p,2*t,c)
  have d : discrim f.1 f.2.1 f.2.2= -232 := by dsimp [f,discrim]; linear_combination 4*hc
  obtain ⟨g,he,red⟩ := GaussClassNumberTotient.exists_reduced f
    (show 0<(p:ℤ) by exact_mod_cast hp.pos) (by rw [d]; decide)
  have mem := GaussClassNumberTotient.mem_reducedForms.mpr ⟨red,he.discrim_eq.trans d⟩
  rw [show reducedFormsOfDiscriminant (-232)={(1,0,58),(2,0,29)} by decide +kernel] at mem
  obtain ⟨j,k,l,m,_,e⟩ := BinaryQuadraticForm.properlyEquivalent_iff_exists.mp he.symm
  have a := congrArg Prod.fst e
  rcases Finset.mem_insert.mp mem with eq|eq
  · exact Or.inl ⟨j,l,by simpa [f,eq] using a⟩
  · obtain rfl : g=(2,0,29) := Finset.mem_singleton.mp eq
    exact Or.inr ⟨j,l,by simpa [f] using a⟩
@[expose] public local instance p29 : Fact (Nat.Prime 29) := ⟨by decide⟩
private lemma symbols (p : ℕ) (hp : p.Prime) (h : p ≠ 29) :
    (form₁ p → legendreSym 29 p=1) ∧ (form₂ p → legendreSym 29 p= -1) := by
  have pn : (p:ZMod 29)≠0 := fun z =>
    h (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 29) hp).mp
    ((ZMod.natCast_eq_zero_iff ..).mp z)).symm)
  constructor
  · rintro ⟨x,y,eq⟩; apply (legendreSym.eq_one_iff' 29 pn).mpr
    refine ⟨x,?_⟩; have cast := congrArg (Int.castRingHom (ZMod 29)) eq
    simpa [map_ofNat,show (58:ZMod 29)=0 by decide,sq] using cast
  · rintro ⟨x,y,eq⟩; have cast := congrArg (Int.castRingHom (ZMod 29)) eq
    have E : (p:ZMod 29)=2*(x:ZMod 29)^2 := by
      simpa [map_ofNat,show (29:ZMod 29)=0 by decide] using cast
    apply (legendreSym.eq_neg_one_iff' 29).mpr; rintro ⟨y,hy⟩
    exact (by decide +kernel : ∀ x y : ZMod 29,2*x^2≠0 → 2*x^2≠y*y) _ _ (E ▸ pn) (E.symm.trans hy)

/-- **The two ideal classes and split prime forms of discriminant minus 232.**
The full integer ring of the field generated by √−58 consists of a+b√−58 with a,b integers.
Its units are ±1, and its ideal class group has order two. The ideal generated by 2 and √−58
is prime, has square (2), and generates the nontrivial class. For every odd split prime p other
than 29, exactly one of x²+58y² and 2x²+29y² represents p over the integers. The first does
so precisely when p is a square modulo 29 and the second when it is a nonsquare. These are the
two reduced forms of discriminant −232.

Source: Noam Elkies, *Computational Techniques in Number Theory and Algebraic Geometry*, [October 3, 2012 notes, October 10 addition](https://people.math.harvard.edu/~elkies/M263.12/index.html#oct03).
The class number is given there; the ideal generator, units and prime criterion are deduced here. -/
public theorem
    _root_.MetaMathlibExt.the_two_ideal_classes_and_split_prime_forms_of_discriminant_minus_232 :
    let K := QuadraticAlgebra ℚ (-58) 0
    let O := 𝓞 K
    let θ : K := ⟨0,1⟩
    discr K= -232 ∧ (∀ x : K,x ∈ integralClosure ℤ K ↔ ∃ a b : ℤ,x=⟨a,b⟩) ∧
    (∀ u : Oˣ,u=1 ∨ u= -1) ∧ Nat.card (ClassGroup O)=2 ∧
    (∃ ω : O,ω.val=θ ∧ ∃ J : (Ideal O)⁰,J.val=Ideal.span {2,ω} ∧ J.val.IsPrime ∧
      J.val^2=Ideal.span {(2:O)} ∧ ¬J.val.IsPrincipal ∧ orderOf (ClassGroup.mk0 J)=2) ∧
    reducedFormsOfDiscriminant (-232)={(1,0,58),(2,0,29)} ∧
    ∀ p : ℕ,p.Prime → p≠2 → p≠29 → quadraticSplittingSign K p=1 →
      ((∃ x y : ℤ,(p:ℤ)=x^2+58*y^2) ↔ legendreSym 29 p=1) ∧
      ((∃ x y : ℤ,(p:ℤ)=2*x^2+29*y^2) ↔ legendreSym 29 p= -1) := by
  refine ⟨disc,ints,units,card,⟨root,rfl,idealN,rfl,primeIdeal,squareIdeal,nonprincipal,generator⟩,
    by decide +kernel,?_⟩
  intro p hp two diff s; obtain ⟨a,b⟩ := symbols p hp diff
  rcases choiceForm p hp two s with h|h
  · exact ⟨⟨a,fun _ => h⟩,⟨b,fun w => by have := a h; omega⟩⟩
  · exact ⟨⟨a,fun w => by have := b h; omega⟩,⟨b,fun _ => h⟩⟩

end MinusFiftyEight
end MetaMathlibExt
