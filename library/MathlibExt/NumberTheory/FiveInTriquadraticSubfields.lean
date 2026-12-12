/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticFieldPrimeDecomposition
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic

open Ideal IntermediateField Polynomial NumberField Module
open scoped NumberField IntermediateField

namespace MetaMathlibExt
namespace FiveTriquadratic

private abbrev p : Ideal ℤ := Ideal.span {5}
private instance fiveMax : p.IsMaximal :=
  ((Ideal.span_singleton_prime (by decide : (5:ℤ)≠0)).mpr (by norm_num : Prime (5:ℤ))).isMaximal
    (by simp)
private instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K : Type*} [Field K] [NumberField K]
private abbrev Pr (K : Type*) [Field K] [NumberField K] := p.primesOver (𝓞 K)

/-- Count of primes above five, and the ramification index and residue degree at each prime. -/
public def Profile (K : Type*) [Field K] [NumberField K] (g e f : ℕ) : Prop :=
  let V := (Ideal.span {(5:ℤ)}).primesOver (𝓞 K)
  Nat.card V = g ∧ ∀ q : V, q.val.ramificationIdx ℤ = e ∧ q.val.inertiaDeg ℤ = f

private lemma low (x : K) (m : ℕ) (hx : x ^ 2 = m) : finrank ℚ ℚ⟮x⟯ ≤ 2 := by
  let f := X^2-C (m:ℚ)
  have mon : f.Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have h : aeval x f=0 := by simp [f,hx]
  rw [adjoin.finrank ⟨f,mon,h⟩]; exact (natDegree_le_of_dvd (minpoly.dvd ℚ x h) mon.ne_zero).trans
    (by dsimp [f]; compute_degree!)

private lemma mem5 (q : Pr K) : (5:𝓞 K) ∈ q.val := by
  have over5 := q.2.2
  rw [←map_ofNat (algebraMap ℤ (𝓞 K)) 5,← Ideal.mem_comap]; change (5:ℤ) ∈ q.val.under ℤ
  rw [←q.val.over_def p]; exact subset_span (by simp)

private def integralRoot (x : K) (m : ℕ) (hx : x ^ 2 = m) : 𝓞 K :=
  ⟨x,⟨X^2-C (m:ℤ),monic_X_pow_sub_C _ (by decide : 2≠0),by simp [hx]⟩⟩

private lemma ram (q : Pr K) {x : K} (r : ℕ) (hx : x ^ 2 = 5 * r) (h : Nat.Coprime r 5) :
    2 ≤ q.val.ramificationIdx ℤ := by
  let P := q.val
  have primeQ := q.2.1; have overQ := q.2.2
  let y := integralRoot x (5*r) (by simpa using hx)
  have hy : y^2=(5:𝓞 K)*r := Subtype.ext hx
  have hm : (5:𝓞 K)∈P := mem5 q
  have hp : y ∈ P := primeQ.mem_of_pow_mem 2 (hy ▸ P.mul_mem_right _ hm)
  have h1 := Ideal.pow_mem_pow hp 2; rw [hy] at h1
  have h2 := Ideal.pow_mem_pow hm 2
  have hbez := Nat.gcd_eq_gcd_ab r 5
  rw [h.gcd_eq_one] at hbez
  have H := congrArg (fun n : ℤ => (n:𝓞 K)) hbez
  push_cast at H
  have hfin : (5:𝓞 K)∈P^2 := by
    convert (P^2).add_mem ((P^2).mul_mem_left (r.gcdA 5 : ℤ) h1)
      ((P^2).mul_mem_left (r.gcdB 5 : ℤ) h2) using 1
    linear_combination 5*H
  have neq : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by simp [p,Ideal.map_span]
  change 2≤P.ramificationIdx ℤ; rw [IsDedekindDomain.ramificationIdx_eq_multiplicity p P neq]
  have pn : P ≠ ⊥ := by intro eq; simp [eq] at hm
  apply ((Ideal.prime_of_isPrime pn primeQ).finiteMultiplicity_iff_ne_zero.mpr neq)
    |>.le_multiplicity_of_pow_dvd
  apply Ideal.dvd_iff_le.mpr
  simpa [p,Ideal.map_span] using (Ideal.span_singleton_le_iff_mem _).mpr hfin

private lemma inert (q : Pr K) {x : K} (m : ℕ) (hx : x ^ 2 = m) (hm : m = 2 ∨ m = 3) :
    2 ≤ q.val.inertiaDeg ℤ := by
  let P := q.val
  have primeQ := q.2.1; have overQ := q.2.2
  have maxQ := Ideal.IsMaximal.of_liesOver_isMaximal P p
  let residueField := Ideal.Quotient.field P
  let infO : Infinite (𝓞 K) := Infinite.of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))
  by_contra! bad
  have pos := Ideal.inertiaDeg_pos P ℤ
  have one : P.inertiaDeg ℤ=1 := by change P.inertiaDeg ℤ<2 at bad; omega
  have D := Ideal.natAbs_pow_inertiaDeg (R:=𝓞 K) 5 P
  have card : Nat.card ((𝓞 K) ⧸ P)=5 := by
    simpa [one,Ideal.absNorm_apply,Submodule.cardQuot_apply] using D.symm
  let ft := Fintype.ofFinite ((𝓞 K) ⧸ P)
  let f := Ideal.Quotient.mk P
  have z5 : (5:(𝓞 K) ⧸ P)=0 := by rw [←map_ofNat f 5,Ideal.Quotient.eq_zero_iff_mem]; exact mem5 q
  let y := integralRoot x m hx
  let v := f y
  have sq : v^2=m := by
    change (f y)^2=_; rw [←map_pow,show y^2=(m:𝓞 K) from Subtype.ext hx,map_natCast]
  have frob := FiniteField.pow_card v; rw [←Nat.card_eq_fintype_card,card] at frob
  have eq : v*(m:((𝓞 K) ⧸ P))^2=v := by rw [←sq]; linear_combination frob
  rcases hm with rfl|rfl <;> norm_num only [Nat.cast_ofNat] at eq sq
  · have zv : v=0 := by linear_combination 2*eq-v*z5
    rw [zv] at sq; apply one_ne_zero (α:=(𝓞 K) ⧸ P); linear_combination -3*sq-z5
  · have zv : v=0 := by linear_combination 2*eq-3*v*z5
    rw [zv] at sq; apply one_ne_zero (α:=(𝓞 K) ⧸ P); linear_combination -2*sq-z5

private lemma sf6 : Squarefree (6:ℤ) := by rw [← Int.squarefree_natAbs]; decide +kernel

set_option maxHeartbeats 800000 in
-- Lifting the two quadratic primes elaborates both scalar towers on rings of integers.
private lemma split6 {x : K} (hx : x ^ 2 = 6) : 2 ≤ Nat.card (Pr K) := by
  classical
  let L := ℚ⟮x⟯
  let y : L := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hy : y^2=6 := Subtype.ext hx
  have fmon : (X^2-C (6:ℚ)).Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have hir : Irreducible (X^2-C (6:ℚ)) := irreducible_X_pow_sub_C_of_prime Nat.prime_two (by
    intro b eq; have : IsSquare (6:ℚ) := ⟨b,by linear_combination -eq⟩
    exact (by decide +kernel : ¬IsSquare (6:ℕ)) (Rat.isSquare_ofNat_iff.mp this))
  have mp := minpoly.eq_of_irreducible_of_monic hir (show aeval x (X^2-C (6:ℚ))=0 by simp [hx]) fmon
  have dim : finrank ℚ L=2 := by rw [adjoin.finrank ⟨_,fmon,by simp [hx]⟩,←mp]; compute_degree!
  have disc : discr L=24 := by
    simpa using discr_eq_of_sq_eq dim (m:=6) (by simpa using hy) sf6 (by decide)
  obtain ⟨I,J,hne,hI,hJ,eq,_,_,_⟩ :=
    (primeDecomposition_kroneckerSym_discr dim (by decide : Nat.Prime 5)).2.1
      (by rw [disc]; decide +kernel)
  have pri (T : Ideal (𝓞 L)) (hT : T.IsPrime) (hf : (5:𝓞 L)∈T) : T.LiesOver p := by
    have le : p ≤ T.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem]
      change algebraMap ℤ (𝓞 L) 5 ∈ T; simpa using hf
    have hpT : (T.under ℤ).IsPrime := Ideal.comap_isPrime _ T
    exact ⟨fiveMax.eq_of_le hpT.ne_top le⟩
  have fm : (5:𝓞 L)∈I*J := eq ▸ Ideal.mem_span_singleton_self _
  have overI := pri I hI ((Ideal.mul_le_left : I*J≤I) fm)
  have overJ := pri J hJ ((Ideal.mul_le_right : I*J≤J) fm)
  obtain ⟨u,hu,ou⟩ := (show Nonempty (I.primesOver (𝓞 K)) from inferInstance)
  obtain ⟨v,hv,ov⟩ := (show Nonempty (J.primesOver (𝓞 K)) from inferInstance)
  let U : Pr K := ⟨u,hu,Ideal.LiesOver.trans u I p⟩
  let V : Pr K := ⟨v,hv,Ideal.LiesOver.trans v J p⟩
  have neq : U ≠ V := fun e =>
    hne ((u.over_def I).trans ((congrArg (fun q : Pr K => q.val.under (𝓞 L)) e).trans
       (v.over_def J).symm))
  have nontriv : Nontrivial (Pr K) := ⟨U,V,neq⟩
  have fin := Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) p
  exact Finite.one_lt_card_iff_nontrivial.mpr nontriv

private lemma force_shape (e f g : ℕ) (he : 0 < e) (hf : 0 < f)
    (ub : finrank ℚ K ≤ g * (e * f)) (lb : g ≤ Nat.card (Pr K))
    (localBounds : ∀ q : Pr K, e ≤ q.val.ramificationIdx ℤ ∧ f ≤ q.val.inertiaDeg ℤ) :
    Profile K g e f ∧ finrank ℚ K=g*(e*f) := by
  classical
  let ft := (Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) p).fintype
  let w (q : Pr K) := q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ
  have hsum : ∑ q, w q = finrank ℚ K := by
    simpa only [NumberField.RingOfIntegers.rank] using
      Ideal.sum_ramification_inertia_eq_finrank p (𝓞 K)
  have base (q : Pr K) : e*f≤w q := Nat.mul_le_mul (localBounds q).1 (localBounds q).2
  have min : Fintype.card (Pr K)*(e*f) ≤ finrank ℚ K := by
    rw [←hsum]; simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => base i)
  have eq : Fintype.card (Pr K)=g := le_antisymm
     ((Nat.mul_le_mul_right_iff (Nat.mul_pos he hf)).mp (min.trans ub))
    (by simpa [Nat.card_eq_fintype_card] using lb)
  have dim := le_antisymm ub (eq ▸ min)
  refine ⟨⟨Nat.card_eq_fintype_card.trans eq,fun q => ?_⟩,dim⟩
  have all : ∀ i ∈ (Finset.univ : Finset (Pr K)), e*f=w i := by
    apply (Finset.sum_eq_sum_iff_of_le fun i _ => base i).mp
    simp [hsum,eq,dim]
  have W := all q (Finset.mem_univ q); change e*f=_*_ at W
  have ⟨lo,hi⟩ := localBounds q
  exact ⟨by nlinarith [Nat.mul_le_mul_right (q.val.ramificationIdx ℤ) hi],
    by nlinarith [Nat.mul_le_mul_right (q.val.inertiaDeg ℤ) lo]⟩

private lemma pos_e (q : Pr K) : 1 ≤ q.val.ramificationIdx ℤ := by
  have pr := q.2.1; have ov := q.2.2; exact Ideal.ramificationIdx_pos _ _
private lemma pos_f (q : Pr K) : 1 ≤ q.val.inertiaDeg ℤ := by
  have pr := q.2.1; exact Ideal.inertiaDeg_pos _ _
private lemma pos_g : 1 ≤ Nat.card (Pr K) := by
  have fin := Algebra.QuasiFinite.finite_primesOver (S:=𝓞 K) p
  exact Nat.card_pos

private lemma quad_inert (x : K) (n : ℕ) (hx : x ^ 2 = n) (hn : n = 2 ∨ n = 3) :
    Profile ℚ⟮x⟯ 1 1 2 := by
  let y : ℚ⟮x⟯ := ⟨x,mem_adjoin_simple_self ℚ _⟩
  exact (force_shape 1 2 1 (by decide) (by decide) (low x n hx) pos_g
    (fun q => ⟨pos_e _,inert q n (show y^2=n from Subtype.ext hx) hn⟩)).1

private lemma quad_ram (x : K) (r : ℕ) (hx : x ^ 2 = 5 * r) (hr : r.Coprime 5) :
    Profile ℚ⟮x⟯ 1 2 1 := by
  let y : ℚ⟮x⟯ := ⟨x,mem_adjoin_simple_self ℚ _⟩
  exact (force_shape 2 1 1 (by decide) (by decide) (low x (5*r) (by simpa using hx)) pos_g
    (fun q => ⟨ram q r (show y^2=5*r from Subtype.ext hx) hr,pos_f _⟩)).1

private lemma quad_split (x : K) (hx : x ^ 2 = 6) :
    Profile ℚ⟮x⟯ 2 1 1 := by
  let y : ℚ⟮x⟯ := ⟨x,mem_adjoin_simple_self ℚ _⟩
  exact (force_shape 1 1 2 (by decide) (by decide) (low x 6 (by simpa using hx))
    (split6 (show y^2=6 from Subtype.ext hx)) (fun q => ⟨pos_e _,pos_f _⟩)).1

private lemma pair_upper {x y : K} (d t : ℕ) (hx : x ^ 2 = d) (hy : y ^ 2 = t) :
    finrank ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) ≤ 4 :=
  (finrank_sup_le ..).trans (Nat.mul_le_mul (low x d hx) (low y t hy))

private lemma pair_local (x y : K) (m r : ℕ) (hx : x ^ 2 = m) (hm : m = 2 ∨ m = 3)
    (hy : y ^ 2 = 5 * r)
    (hr : r.Coprime 5) : Profile ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) 1 2 2 := by
  let L := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let a : L := ⟨x,(le_sup_left : ℚ⟮x⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  let b : L := ⟨y,(le_sup_right : ℚ⟮y⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  exact (force_shape 2 2 1 (by decide) (by decide) (pair_upper m (5*r) hx (by simpa using hy))
    pos_g (fun q => ⟨ram q r (show b^2=5*r from Subtype.ext hy) hr,
    inert q m (show a^2=m from Subtype.ext hx) hm⟩)).1

private lemma pair_split_ram (x y : K) (r : ℕ) (hx : x ^ 2 = 6) (hy : y ^ 2 = 5 * r)
    (hr : r.Coprime 5) :
    Profile ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) 2 2 1 := by
  let L := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let a : L := ⟨x,(le_sup_left : ℚ⟮x⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  let b : L := ⟨y,(le_sup_right : ℚ⟮y⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  exact (force_shape 2 1 2 (by decide) (by decide)
    (pair_upper 6 (5*r) (by simpa using hx) (by simpa using hy))
    (split6 (show a^2=6 from Subtype.ext hx))
    (fun q => ⟨ram q r (show b^2=5*r from Subtype.ext hy) hr,pos_f _⟩)).1

private lemma pair_split_inert (x y : K) (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) :
    Profile ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯) 2 1 2 := by
  let L := ℚ⟮x⟯ ⊔ ℚ⟮y⟯
  let a : L := ⟨x,(le_sup_left : ℚ⟮x⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  let b : L := ⟨y,(le_sup_right : ℚ⟮y⟯≤L) (mem_adjoin_simple_self ℚ _)⟩
  have hs : (a*b)^2=6 := Subtype.ext (by change (x*y)^2=6; rw [mul_pow,hx,hy]; norm_num)
  exact (force_shape 1 2 2 (by decide) (by decide)
    (pair_upper 2 3 (by simpa using hx) (by simpa using hy))
    (split6 hs) (fun q => ⟨pos_e _,inert q 2 (show a^2=2 from Subtype.ext hx) (Or.inl rfl)⟩)).1

private abbrev G (K : Type*) [Field K] [NumberField K] := K ≃ₐ[ℚ] K
private abbrev B := Multiplicative (ZMod 2)
private abbrev V := B × B × B
private def minus : B := Multiplicative.ofAdd 1
private lemma not_one : minus ≠ 1 := by decide
private lemma mm : minus*minus=1 := by decide

private lemma dich (σ : G K) {x : K} {m : ℕ} (hx : x ^ 2 = m) : σ x = x ∨ σ x = -x := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [← map_pow,hx,map_natCast]

private noncomputable def sign (x : K) (m : ℕ) (hx : x ^ 2 = m) (hn : x ≠ 0) : G K →* B := by
  classical
  exact {
    toFun σ := if σ x=x then 1 else minus
    map_one' := by simp
    map_mul' σ τ := by
      change (if σ (τ x)=x then 1 else minus)=_
      have ne : -x≠x := by intro h; exact hn (by linear_combination -h/2)
      rcases dich σ hx with hs|hs <;> rcases dich τ hx with ht|ht <;>
        simp [hs,ht,ne,mm] }

private lemma sign_one (x : K) (m : ℕ) (hx : x ^ 2 = m) (hn : x ≠ 0) (σ : G K) :
    sign x m hx hn σ=1 ↔ σ x=x := by
  classical
  by_cases h : σ x=x <;> simp [sign,h,not_one]

private lemma quad_normal (x : K) (m : ℕ) (hx : x ^ 2 = m) (hm : ¬IsSquare m) : Normal ℚ ℚ⟮x⟯ := by
  have mon : (X^2-C (m:ℚ)).Monic := monic_X_pow_sub_C _ (by decide : 2≠0)
  have ir := irreducible_X_pow_sub_C_of_prime Nat.prime_two (a:=(m:ℚ)) (by
    intro b eq; apply hm; apply Rat.isSquare_natCast_iff.mp; exact ⟨b,by linear_combination -eq⟩)
  have ev : aeval x (X^2-C (m:ℚ))=0 := by simp [hx]
  have mp := minpoly.eq_of_irreducible_of_monic ir ev mon
  have q : Algebra.IsQuadraticExtension ℚ ℚ⟮x⟯ := ⟨by
    rw [adjoin.finrank ⟨_,mon,ev⟩,←mp]; compute_degree!⟩
  infer_instance

private lemma global_shape (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : Profile K 2 2 2 ∧ finrank ℚ K = 8 := by
  have hi := (finrank_sup_le (ℚ⟮x⟯ ⊔ ℚ⟮y⟯) ℚ⟮z⟯).trans (Nat.mul_le_mul
    (pair_upper 2 3 (by simpa using hx) (by simpa using hy)) (low z 5 (by simpa using hz)))
  rw [ht,(topEquiv : (⊤ : IntermediateField ℚ K) ≃ₐ[ℚ] K).toLinearEquiv.finrank_eq] at hi
  exact force_shape 2 2 2 (by decide) (by decide) hi
    (split6 (x:=x*y) (by rw [mul_pow,hx,hy]; norm_num)) (fun q =>
      ⟨ram q 1 (by simpa using hz) (by decide),inert q 2 (by simpa using hx) (Or.inl rfl)⟩)

private lemma galois (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : IsGalois ℚ K := by
  have n2 := quad_normal x 2 (by simpa using hx) (by decide +kernel)
  have n3 := quad_normal y 3 (by simpa using hy) (by decide +kernel)
  have n5 := quad_normal z 5 (by simpa using hz) (by decide +kernel)
  have n : Normal ℚ ↥(ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯) := inferInstance
  rw [ht] at n
  have nK : Normal ℚ K := Normal.of_algEquiv (topEquiv : (⊤ : IntermediateField ℚ K) ≃ₐ[ℚ] K)
  exact ⟨⟩

private lemma signs (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : ∃ E : G K ≃* V, ∀ σ,
    ((E σ).1=1 ↔ σ x=x) ∧ ((E σ).2.1=1 ↔ σ y=y) ∧ ((E σ).2.2=1 ↔ σ z=z) := by
  have nx : x≠0 := by intro h; rw [h] at hx; norm_num at hx
  have ny : y≠0 := by intro h; rw [h] at hy; norm_num at hy
  have nz : z≠0 := by intro h; rw [h] at hz; norm_num at hz
  let s := (sign x 2 (by simpa using hx) nx).prod
    ((sign y 3 (by simpa using hy) ny).prod (sign z 5 (by simpa using hz) nz))
  have inj : Function.Injective s := by
    apply (MonoidHom.ker_eq_bot_iff s).mp
    apply eq_bot_iff.mpr
    intro σ h; change σ=1
    change s σ=1 at h
    have a := (sign_one x 2 _ nx σ).mp (congrArg Prod.fst h)
    have b := (sign_one y 3 _ ny σ).mp (congrArg (fun v : V => v.2.1) h)
    have c := (sign_one z 5 _ nz σ).mp (congrArg (fun v : V => v.2.2) h)
    let L : IntermediateField ℚ K := {
      toSubalgebra := AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ K)
      inv_mem' := fun {v} hv => by change σ v⁻¹=v⁻¹; change σ v=v at hv; simp [hv] }
    have H : (⊤ : IntermediateField ℚ K) ≤ L := ht ▸
      sup_le (sup_le (adjoin_simple_le_iff.mpr a) (adjoin_simple_le_iff.mpr b))
        (adjoin_simple_le_iff.mpr c)
    ext v; exact H (show v ∈ (⊤ : IntermediateField ℚ K) from trivial)
  have Hg := galois x y z hx hy hz ht
  have cG := (IsGalois.card_aut_eq_finrank ℚ K).trans (global_shape x y z hx hy hz ht).2
  have cV : Nat.card V=8 := by rw [Nat.card_eq_fintype_card]; decide
  let E := MulEquiv.ofBijective s (inj.bijective_of_nat_card_le (cV.trans cG.symm).le)
  exact ⟨E,fun σ => ⟨sign_one x 2 _ nx σ,sign_one y 3 _ ny σ,sign_one z 5 _ nz σ⟩⟩

open scoped Pointwise

/-- Action by signs on the generators and by restriction to the primes of the integer ring. -/
public def LocalSigns (K : Type*) [Field K] [NumberField K] (x y z : K) : Prop :=
  letI _signAction : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  let B := Multiplicative (ZMod 2)
  ∃ E : (K ≃ₐ[ℚ] K) ≃* B × B × B,
    (∀ σ, ((E σ).1=1 ↔ σ x=x) ∧ ((E σ).2.1=1 ↔ σ y=y) ∧ ((E σ).2.2=1 ↔ σ z=z)) ∧
    ∀ Q : (Ideal.span {(5:ℤ)}).primesOver (𝓞 K),
      (∀ σ, σ ∈ MulAction.stabilizer (K ≃ₐ[ℚ] K) Q.val ↔ (E σ).1=(E σ).2.1) ∧
      (∀ σ, σ ∈ Q.val.inertia (K ≃ₐ[ℚ] K) ↔ (E σ).1=1 ∧ (E σ).2.1=1) ∧
      ∃ σ : K ≃ₐ[ℚ] K, (∀ b : 𝓞 K, σ • b-b^5 ∈ Q.val) ∧ σ x = -x ∧ σ y = -y

private lemma int_mem (Q : Pr K) (n : ℤ) : (n:𝓞 K) ∈ Q.val ↔ (5:ℤ)∣n := by
  have overQ := Q.2.2
  change n ∈ Q.val.under ℤ ↔ _
  rw [←Q.val.over_def p,Ideal.mem_span_singleton]

private lemma fill {S U : Type*} [Finite S] [Finite U] (T : S → Prop) (W : U → Prop)
    (E : S ≃ U) (h : ∀ x, T x → W (E x)) (c : Nat.card {x // T x} = Nat.card {u // W u}) :
    ∀ x, T x ↔ W (E x) := by
  let f : {x // T x} → {u // W u} := fun x => ⟨E x.val,h x.val x.2⟩
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (E.injective (congrArg Subtype.val eq))
  intro x; refine ⟨h x,fun hx => ?_⟩
  obtain ⟨a,ha⟩ := (inj.bijective_of_nat_card_le c.ge).2 ⟨E x,hx⟩
  exact (E.injective (congrArg Subtype.val ha)) ▸ a.2

private lemma local_proof (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : LocalSigns K x y z := by
  classical
  let action : MulSemiringAction (G K) (𝓞 K) := IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have gal := galois x y z hx hy hz ht
  have grp : IsGaloisGroup (G K) ℤ (𝓞 K) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ K
  obtain ⟨E,hE⟩ := signs x y z hx hy hz ht
  refine ⟨E,hE,fun Q => ?_⟩
  let P := Q.val
  have pr := Q.2.1; have ov := Q.2.2
  have mx := Ideal.IsMaximal.of_liesOver_isMaximal P p
  have qcard : Nat.card (ℤ ⧸ P.under ℤ)=5 := by
    rw [←P.over_def p]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod 5).toEquiv).trans
      (Nat.card_zmod 5)
  have ⟨he,hf⟩ := (global_shape x y z hx hy hz ht).1.2 Q
  have cI := Ideal.card_inertia_eq_ramificationIdxIn (G:=G K) p P
  have cD := Ideal.card_stabilizer_eq (G:=G K) p P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p P (G K),he] at cI cD
  rw [Ideal.inertiaDegIn_eq_inertiaDeg p P (G K),hf] at cD
  have sm (σ : G K) (v : 𝓞 K) : ((σ • v : 𝓞 K):K) = σ v.val :=
    algebraMap_galRestrict_apply ℤ σ v
  have intn (n : ℤ) (hn : ¬5 ∣ n) : (n:𝓞 K) ∉ P := mt (int_mem Q n).mp hn
  have iFix (σ : G K) (hσ : σ ∈ P.inertia (G K)) {t : K} (m : ℕ) (ht : t^2=m)
      (hn : ¬(5:ℤ)∣4*m) : σ t=t := by
    rcases dich σ ht with h|h
    · exact h
    · let b := integralRoot t m ht
      have hb : b^2=(m:𝓞 K) := Subtype.ext ht
      have neg : σ • b = -b := Subtype.ext ((sm σ b).trans h)
      have H := (Ideal.mem_inertia.mp hσ) b; rw [neg] at H
      apply False.elim; apply intn _ hn
      convert P.mul_mem_left (-b-b) H using 1; push_cast; linear_combination -4*hb
  let r := x*y
  have hr : r^2=6 := by simp [r,mul_pow,hx,hy]; norm_num
  have dFix (σ : G K) (hσ : σ∈MulAction.stabilizer (G K) P) : σ r=r := by
    rcases dich σ (show r^2=(6:ℕ) by simpa using hr) with h|h
    · exact h
    · let b := integralRoot r 6 (by simpa using hr)
      have hb : b^2=6 := Subtype.ext hr
      have neg : σ • b = -b := Subtype.ext ((sm σ b).trans h)
      have stab {v : 𝓞 K} (hv : v∈P) : σ • v ∈ P :=
        (MulAction.mem_stabilizer_iff.mp hσ) ▸ Ideal.smul_mem_pointwise_smul_iff.mpr hv
      have H : (b-1)*(b+1)∈P := by rw [show (b-1)*(b+1)=5 by linear_combination hb]; exact mem5 Q
      have no : (2:𝓞 K)∉P := by simpa only [Int.cast_ofNat] using intn 2 (by decide)
      exfalso; apply no
      rcases pr.mem_or_mem H with hv|hv
      · have hs := stab hv; rw [smul_sub,neg,smul_one] at hs
        convert P.neg_mem (P.add_mem hs hv) using 1; ring
      · have hs := stab hv; rw [smul_add,neg,smul_one] at hs
        convert P.add_mem hs hv using 1; ring
  have bits : ∀ b : B, b=1 ∨ b=minus := by decide
  have Di (σ : G K) (h : σ∈MulAction.stabilizer (G K) P) : (E σ).1=(E σ).2.1 := by
    have H := dFix σ h; change σ (x*y)=x*y at H; rw [map_mul] at H
    have nx : x≠0 := fun h => by rw [h] at hx; norm_num at hx
    have ny : y≠0 := fun h => by rw [h] at hy; norm_num at hy
    have iff₁ : σ x=x ↔ σ y=y := by
      constructor <;> intro h'
      · rw [h'] at H; exact mul_left_cancel₀ nx H
      · rw [h'] at H; exact mul_right_cancel₀ ny H
    have iff₂ := ((hE σ).1.trans iff₁).trans (hE σ).2.1.symm
    by_cases h1 : (E σ).1=1
    · exact h1.trans (iff₂.mp h1).symm
    · exact ((bits _).resolve_left h1).trans ((bits _).resolve_left (mt iff₂.mpr h1)).symm
  have Ii (σ : G K) (h : σ∈P.inertia (G K)) := And.intro
    ((hE σ).1.mpr (iFix σ h 2 (by simpa using hx) (by decide)))
    ((hE σ).2.1.mpr (iFix σ h 3 (by simpa using hy) (by decide)))
  have dc : Nat.card {b : V // b.1=b.2.1}=4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have ic : Nat.card {b : V // b.1=1 ∧ b.2.1=1}=2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have de := fill _ _ E.toEquiv Di (cD.trans dc.symm)
  have ie := fill _ _ E.toEquiv Ii (cI.trans ic.symm)
  refine ⟨de,ie,?_⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (G K) P
  have congru (b : 𝓞 K) : σ • b-b^5∈P := by
    have H := hσ b
    change σ • b-b^Nat.card (ℤ ⧸ P.under ℤ) ∈ P at H
    rwa [qcard] at H
  have fix : σ x ≠ x := by
    intro h
    let b := integralRoot x 2 (by simpa using hx)
    have hb : b^2=2 := Subtype.ext hx
    have h' := congru b; rw [show σ • b=b from Subtype.ext ((sm σ b).trans h)] at h'
    have hh : b^5=4*b := calc b^5 = (b^2)^2*b := by ring
                               _ = 4*b := by rw [hb]; ring
    rw [hh] at h'; apply intn 18 (by decide)
    convert P.mul_mem_left (b-4*b) h' using 1; norm_num; linear_combination -9*hb
  have neq : (E σ).1 ≠ 1 := mt (hE σ).1.mp fix
  have other := (de σ).mp hσ.mem_stabilizer
  have fix' : σ y ≠ y := fun h => neq (other.trans ((hE σ).2.1.mpr h))
  exact ⟨σ,congru,(dich σ (show x^2=(2:ℕ) by simpa using hx)).resolve_left fix,
    (dich σ (show y^2=(3:ℕ) by simpa using hy)).resolve_left fix'⟩

private def words {S : Type*} [Monoid S] (x y z : S) : Fin 8 → S :=
  ![1,x,y,x*y,z,x*z,y*z,x*y*z]

private def keys : Fin 16 → Fin 8 × Fin 8 × Fin 8 :=
  ![(0,0,0),(1,0,0),(2,0,0),(3,0,0),(4,0,0),(5,0,0),(6,0,0),(7,0,0),
    (1,2,0),(3,4,0),(3,5,0),(1,4,0),(1,6,0),(2,4,0),(2,5,0),(1,2,4)]

private def cut (i : Fin 16) (v : V) : Prop :=
  let w := words v.1 v.2.1 v.2.2; let a := keys i
  w a.1=1 ∧ w a.2.1=1 ∧ w a.2.2=1

private instance cutDec (i : Fin 16) (v : V) : Decidable (cut i v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def closedTest (s : Finset V) : Prop := 1 ∈ s ∧ ∀ a ∈ s, ∀ b ∈ s, a*b∈s
private def hasCut (s : Finset V) : Prop := ∃ i : Fin 16, ∀ v : V, v∈s ↔ cut i v
private instance decClosed (s : Finset V) : Decidable (closedTest s) := by
  have d₁ : Decidable ((1:V)∈s) := Finset.decidableMem _ _
  have d₂ : Decidable (∀ a ∈ s, ∀ b ∈ s, a*b∈s) := Finset.decidableDforallFinset
  exact @instDecidableAnd _ _ d₁ d₂
private instance decCutExists (s : Finset V) : Decidable (hasCut s) := by
  unfold hasCut; infer_instance
private def passed (s : Finset V) := closedTest s → hasCut s
private instance decPassed (s : Finset V) : Decidable (passed s) := by unfold passed; infer_instance
private lemma planes (S : Finset V) (h : 1 ∈ S) (mul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) :
    ∃ i : Fin 16, ∀ v : V, v ∈ S ↔ cut i v := by
  have all : ∀ s ∈ (Finset.univ : Finset V).powerset, passed s := by decide +kernel
  exact all S (Finset.mem_powerset.mpr (Finset.subset_univ _)) ⟨h,mul⟩

private lemma word_hom {S U : Type*} [Monoid S] [Monoid U] (f : S →* U) (x y z : S) (j : Fin 8) :
    f (words x y z j) = words (f x) (f y) (f z) j := by fin_cases j <;> simp [words]

private noncomputable def scalarBit : B →* K := by
  classical
  exact {
    toFun b := if b=1 then 1 else -1
    map_one' := by simp
    map_mul' a b := by
      have bits : ∀ t : B, t=1 ∨ t=minus := by decide
      rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> simp [mm,not_one] }

private lemma fixed_simple (x : K) (σ : G K) : σ ∈ ℚ⟮x⟯.fixingSubgroup ↔ σ x=x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h x (mem_adjoin_simple_self ℚ x),fun h => ?_⟩
  let L : IntermediateField ℚ K := {
    toSubalgebra := AlgHom.equalizer σ.toAlgHom (AlgHom.id ℚ K)
    inv_mem' := fun {v} hv => by change σ v⁻¹=v⁻¹; change σ v=v at hv; simp [hv] }
  exact fun v hv => (adjoin_simple_le_iff.mpr (show x∈L from h)) hv

private noncomputable def roster (x y z : K) (i : Fin 16) : IntermediateField ℚ K :=
  let w := words x y z; let a := keys i
  ℚ⟮w a.1⟯ ⊔ ℚ⟮w a.2.1⟯ ⊔ ℚ⟮w a.2.2⟯

private lemma distinct_cuts : ∀ i j : Fin 16, (∀ v : V, cut i v ↔ cut j v) → i=j := by
  decide +kernel

private lemma exhaustive (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : Function.Bijective (roster x y z) := by
  classical
  have gal := galois x y z hx hy hz ht
  obtain ⟨E,hE⟩ := signs x y z hx hy hz ht
  have castbit (b : B) : scalarBit (K:=K) b=1 ↔ b=1 := by
    by_cases h : b=1 <;> simp [scalarBit,h]; norm_num
  have nx : x≠0 := by intro hh; rw [hh] at hx; norm_num at hx
  have ny : y≠0 := by intro hh; rw [hh] at hy; norm_num at hy
  have nz : z≠0 := by intro hh; rw [hh] at hz; norm_num at hz
  have eqn (σ : G K) {a : K} {m : ℕ} (ha : a^2=m) (v : B) (hv : v=1 ↔ σ a=a) :
      σ a=scalarBit v*a := by
    rcases dich σ ha with h|h
    · simp [scalarBit,hv.mpr h,h]
    · by_cases eq : σ a=a
      · simp [scalarBit,hv.mpr eq,eq]
      · simp [scalarBit,mt hv.mp eq,h]
  have wd (σ : G K) (j : Fin 8) : σ (words x y z j) = words x y z j ↔
      words (E σ).1 (E σ).2.1 (E σ).2.2 j = 1 := by
    obtain ⟨a,b,c⟩ := hE σ
    have e1 := eqn σ (show x^2=(2:ℕ) by simpa using hx) _ a
    have e2 := eqn σ (show y^2=(3:ℕ) by simpa using hy) _ b
    have e3 := eqn σ (show z^2=(5:ℕ) by simpa using hz) _ c
    have n : words x y z j ≠ 0 := by fin_cases j <;> simp [words,nx,ny,nz]
    rw [← castbit,word_hom]
    have H : σ (words x y z j) = words (scalarBit (E σ).1) (scalarBit (E σ).2.1)
        (scalarBit (E σ).2.2) j * words x y z j := by
      rw [show σ (words x y z j)=words (σ x) (σ y) (σ z) j from word_hom σ.toMonoidHom ..,e1,e2,e3]
      fin_cases j <;> simp [words] <;> ring
    rw [H,mul_eq_right₀ n]
  have row (i : Fin 16) (σ : G K) : σ ∈ (roster x y z i).fixingSubgroup ↔ cut i (E σ) := by
    rw [roster,fixingSubgroup_sup,fixingSubgroup_sup]
    simp only [Subgroup.mem_inf,fixed_simple,wd,cut,and_assoc]
  constructor
  · intro i j eq
    apply distinct_cuts i j
    intro v
    obtain ⟨σ,rfl⟩ := E.surjective v
    rw [←row,←row,eq]
  · intro L
    let H := L.fixingSubgroup.map E.toMonoidHom
    let S := H.carrier.toFinset
    have mem (v : V) : v ∈ S ↔ v ∈ H := Set.mem_toFinset
    obtain ⟨i,hi⟩ := planes S ((mem _).mpr H.one_mem)
      (fun a ha b hb => (mem _).mpr (H.mul_mem ((mem _).mp ha) ((mem _).mp hb)))
    refine ⟨i,?_⟩
    have eh : (roster x y z i).fixingSubgroup=L.fixingSubgroup := by
      ext σ; rw [row,←hi,mem]
      change (∃ a ∈ L.fixingSubgroup, E a=E σ) ↔ _
      simp only [E.injective.eq_iff,exists_eq_right]
    exact (IsGalois.fixedField_fixingSubgroup _).symm.trans
      ((congrArg IntermediateField.fixedField eh).trans (IsGalois.fixedField_fixingSubgroup _))

/-- For $x^2=2$, $y^2=3$, $z^2=5$ with $x,y,z$ generating $K$ over $\mathbb Q$, this lists
$\mathbb Q$, seven quadratic and seven biquadratic subfields, and $K$. Otherwise it is just
the indicated tuple of joins. -/
@[expose] public noncomputable def fields (x y z : K) : Fin 16 → IntermediateField ℚ K :=
  ![⊥,ℚ⟮x⟯,ℚ⟮y⟯,ℚ⟮x*y⟯,ℚ⟮z⟯,ℚ⟮x*z⟯,ℚ⟮y*z⟯,ℚ⟮x*y*z⟯,
    ℚ⟮x⟯ ⊔ ℚ⟮y⟯,ℚ⟮x*y⟯ ⊔ ℚ⟮z⟯,ℚ⟮x*y⟯ ⊔ ℚ⟮x*z⟯,ℚ⟮x⟯ ⊔ ℚ⟮z⟯,
    ℚ⟮x⟯ ⊔ ℚ⟮y*z⟯,ℚ⟮y⟯ ⊔ ℚ⟮z⟯,ℚ⟮y⟯ ⊔ ℚ⟮x*z⟯,⊤]

private lemma explicit_fields (x y z : K) (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) :
    roster x y z = fields x y z := by
  have one : ℚ⟮(1:K)⟯=⊥ := eq_bot_iff.mpr (adjoin_simple_le_iff.mpr (IntermediateField.one_mem _))
  funext i; fin_cases i <;> simp [roster,fields,keys,words,one,ht]

private lemma top_profile (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) : Profile (⊤ : IntermediateField ℚ K) 2 2 2 := by
  let a : (⊤ : IntermediateField ℚ K) := ⟨x,trivial⟩
  let b : (⊤ : IntermediateField ℚ K) := ⟨y,trivial⟩
  let c : (⊤ : IntermediateField ℚ K) := ⟨z,trivial⟩
  have d : finrank ℚ (⊤ : IntermediateField ℚ K) ≤ 8 :=
    ((topEquiv : (⊤ : IntermediateField ℚ K) ≃ₐ[ℚ] K).toLinearEquiv.finrank_eq.trans
      (global_shape x y z hx hy hz ht).2).le
  exact (force_shape 2 2 2 (by decide) (by decide) d (split6 (show (a*b)^2=6 from
    Subtype.ext (by change (x*y)^2=6; rw [mul_pow,hx,hy]; norm_num))) (fun q =>
    ⟨ram q 1 (show c^2=5*(1:ℕ) by simpa using (Subtype.ext hz : c^2=5)) (by decide),
      inert q 2 (show a^2=2 from Subtype.ext hx) (Or.inl rfl)⟩)).1

end FiveTriquadratic

open FiveTriquadratic in
/-- **Decomposition of five throughout a triquadratic field’s subfields.**
Let K be generated over the rationals by square roots x, y, z of two, three and five. The eight
automorphisms act by independent changes of sign. At either prime above five the decomposition
group consists of the sign changes that agree on x and y. Inertia can change only z. Arithmetic
Frobenius modulo inertia reverses both x and y. Each prime has ramification index and residue
degree two.

In the quadratic fields, five is inert for radicands two and three, split for six, and ramified
for five, ten, fifteen and thirty. Among the biquadratic fields, the one generated by x and y
has two primes of index one and residue degree two. Those generated by xy and z, or by xy and
xz, each have two primes of index two and residue degree one. Each of the other four has one
prime of index and residue degree two. Together with the rational field and K these exhaust
the intermediate fields.

Source: Matthew Baker, *Algebraic Number Theory: Course Notes* (2022),
[Chapter 4, §3, Exercise 5, pp. 113–114](https://drive.google.com/file/d/1WzKMLX5rb9INEYkSiaNHXjw6TZYHwWEV/view#page=119).
The exercise asks about prime behavior in composita. The simultaneous example and complete
subfield table above are derived here. -/
public theorem decomposition_of_five_in_the_full_triquadratic_subfield_lattice
    {K : Type*} [Field K] [NumberField K] (x y z : K)
    (hx : x ^ 2 = 2) (hy : y ^ 2 = 3) (hz : z ^ 2 = 5)
    (ht : ℚ⟮x⟯ ⊔ ℚ⟮y⟯ ⊔ ℚ⟮z⟯ = ⊤) :
    LocalSigns K x y z ∧ Function.Bijective (fields x y z) ∧ Profile K 2 2 2 ∧
    ∀ i : Fin 16, Profile (fields x y z i)
      (![1,1,1,2,1,1,1,1,2,2,2,1,1,1,1,2] i)
      (![1,1,1,1,2,2,2,2,1,2,2,2,2,2,2,2] i)
      (![1,2,2,1,1,1,1,1,2,1,1,2,2,2,2,2] i) := by
  refine ⟨local_proof x y z hx hy hz ht,?_,(global_shape x y z hx hy hz ht).1,?_⟩
  · rw [← explicit_fields x y z ht]
    exact exhaustive x y z hx hy hz ht
  · have h6 : (x*y)^2=6 := by rw [mul_pow,hx,hy]; norm_num
    have h10 : (x*z)^2=5*(2:ℕ) := by rw [mul_pow,hx,hz]; norm_num
    have h15 : (y*z)^2=5*(3:ℕ) := by rw [mul_pow,hy,hz]; norm_num
    have h30 : (x*y*z)^2=5*(6:ℕ) := by rw [mul_pow,h6,hz]; norm_num
    intro i; fin_cases i
    · exact (force_shape 1 1 1 (by decide) (by decide)
        ((botEquiv ℚ K).toLinearEquiv.finrank_eq.trans_le (by simp)) pos_g
        (fun q => ⟨pos_e q,pos_f q⟩)).1
    · exact quad_inert x 2 (by simpa using hx) (Or.inl rfl)
    · exact quad_inert y 3 (by simpa using hy) (Or.inr rfl)
    · exact quad_split _ h6
    · exact quad_ram z 1 (by simpa using hz) (by decide)
    · exact quad_ram _ 2 h10 (by decide)
    · exact quad_ram _ 3 h15 (by decide)
    · exact quad_ram _ 6 h30 (by decide)
    · exact pair_split_inert x y hx hy
    · exact pair_split_ram _ z 1 h6 (by simpa using hz) (by decide)
    · exact pair_split_ram _ _ 2 h6 h10 (by decide)
    · exact pair_local x z 2 1 (by simpa using hx) (Or.inl rfl) (by simpa using hz) (by decide)
    · exact pair_local x _ 2 3 (by simpa using hx) (Or.inl rfl) h15 (by decide)
    · exact pair_local y z 3 1 (by simpa using hy) (Or.inr rfl) (by simpa using hz) (by decide)
    · exact pair_local y _ 3 2 (by simpa using hy) (Or.inr rfl) h10 (by decide)
    · exact top_profile x y z hx hy hz ht

end MetaMathlibExt
