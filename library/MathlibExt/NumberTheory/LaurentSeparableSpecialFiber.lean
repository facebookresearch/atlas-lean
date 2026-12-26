/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic

/-!
# A Galois generic fiber with purely inseparable special fiber

## References

* Keith Conrad, *A separable extension with inseparable residue field*, Example 2.3.
-/

open Polynomial
namespace AdjoinRoot

private lemma fiber {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] (a : F)
    (ha : ∀ y : F, y^p≠a) :
    let s : F[X] := X^p-C a
    ∃ h : Irreducible s, let : Fact (Irreducible s) := ⟨h⟩
      Module.finrank F (AdjoinRoot s)=p ∧ IsPurelyInseparable F (AdjoinRoot s) := by
  intro s
  have h := irreducible_X_pow_sub_C_of_prime (Fact.out : p.Prime) ha
  refine ⟨h,?_⟩; let : Fact (Irreducible s) := ⟨h⟩
  have nd : s.natDegree=p := natDegree_X_pow_sub_C ..
  refine ⟨finrank_quotient_span_eq_natDegree.trans nd,?_⟩
  have rt : (root s)^p=algebraMap F (AdjoinRoot s) a := by
    have H := eval₂_root s; simpa [s,sub_eq_zero] using H
  apply (isPurelyInseparable_iff_pow_mem F p).mpr
  let : CharP (AdjoinRoot s) p :=
    charP_of_injective_ringHom (algebraMap F (AdjoinRoot s)).injective p
  intro y; obtain ⟨g,rfl⟩ := mk_surjective y
  refine ⟨1,?_⟩; rw [pow_one]
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,add_pow_char]; exact (algebraMap F (AdjoinRoot s)).range.add_mem hf hg
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,mk_X,mk_C,mul_pow,pow_right_comm,rt]
    exact ⟨b^p*a^n,by simp [algebraMap_eq]⟩

private lemma generic {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (u a : K)
    (hu : u ≠ 0) (g : K[X]) (hg : g = X ^ p - C (u ^ (p - 1)) * X - C a)
    (ir : Irreducible g) :
    let : Fact (Irreducible g) := ⟨ir⟩
    Module.finrank K (AdjoinRoot g)=p ∧ IsGalois K (AdjoinRoot g) ∧
      ∃ e : ZMod p ≃ g.rootSet (AdjoinRoot g), ∀ i, (e i).val = root g +
        (i.val : AdjoinRoot g) * algebraMap K _ u := by
  classical
  let : Fact (Irreducible g) := ⟨ir⟩
  let L := AdjoinRoot g
  let : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
  let ι := ZMod.castHom (dvd_refl p) L
  let x : L := algebraMap K L u
  let β := root g
  have gt := (Fact.out : p.Prime).one_lt
  have nd : g.natDegree=p := by
    rw [hg]; compute_degree! <;> simp [gt.le, gt.ne',(Fact.out : p.Prime).ne_zero]
  have mon : g.Monic := by rw [hg]; monicity!; simp [gt.le,gt.not_ge]
  have eqn : β^p-x^(p-1)*β-algebraMap K L a=0 := by
    have H : aeval β g=0 := (aeval_eq g).trans mk_self
    rw [congrArg (aeval β) hg] at H
    simpa only [map_sub,map_pow,aeval_X,map_mul,aeval_C,x] using H
  have xm : x≠0 := (_root_.map_ne_zero _).mpr hu
  let t (i : ZMod p) := β+ι i*x
  have roots (i) : t i ∈ g.rootSet L := by
    rw [mon.mem_rootSet,congrArg (aeval (t i)) hg]
    simp only [map_sub,aeval_X, map_pow,map_mul,aeval_C]
    change (β+ι i*x)^p-x^(p-1)*(β+ι i*x)-algebraMap K L a = 0
    rw [add_pow_char,mul_pow,←map_pow,ZMod.pow_card]
    have hx : x^p=x^(p-1)*x := by rw [←pow_succ]; congr 1; omega
    rw [hx]; linear_combination eqn
  have inj : Function.Injective t := fun i j H =>
    ι.injective (mul_right_cancel₀ xm (add_left_cancel H))
  let emb : ZMod p ↪ g.rootSet L :=
    ⟨fun i => ⟨t i,roots i⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩
  have upper : Fintype.card (g.rootSet L) ≤ g.natDegree := by
    rw [Set.fintypeCard_eq_ncard]; exact ncard_rootSet_le g L
  have lower := Fintype.card_le_of_embedding emb
  have card : Fintype.card (g.rootSet L)=p := le_antisymm (upper.trans_eq nd)
    (by simpa only [ZMod.card] using lower)
  let e := Equiv.ofBijective emb ((Fintype.bijective_iff_injective_and_card emb).mpr
    ⟨emb.injective,by rw [card,ZMod.card]⟩)
  have full : (g.aroots L).card=p := by
    have lo := (g.aroots L).toFinset_card_le
    have ht : (g.aroots L).toFinset.card=p := by simpa [Polynomial.rootSet_def] using card
    exact le_antisymm ((g.map (algebraMap K L)).card_roots'.trans_eq (by simp [nd])) (ht ▸ lo)
  have sp : (g.map (algebraMap K L)).Splits := Polynomial.splits_iff_card_roots.mpr
    (full.trans (by simp [nd]))
  let : g.IsSplittingField K L := ⟨sp,by
    apply top_unique; rw [←adjoinRoot_eq_top (f := g)]; apply Algebra.adjoin_mono
    exact Set.singleton_subset_iff.mpr (by simpa [t,β] using roots 0)⟩
  have sep := (card_rootSet_eq_natDegree_iff_of_splits ir.ne_zero sp).mp (card.trans nd.symm)
  refine ⟨finrank_quotient_span_eq_natDegree.trans nd,
    IsGalois.of_separable_splitting_field sep,e,?_⟩
  intro i; change β + ι i * x = β + (i.val : L) * x
  rw [←map_natCast ι, ZMod.natCast_zmod_val]


private noncomputable def quotientModel {A : Type*} [CommRing A] (f : A[X]) (I : Ideal A) :
    (AdjoinRoot f ⧸ I.map (of f)) ≃+* AdjoinRoot (f.map (Ideal.Quotient.mk I)) :=
  (quotEquivQuotMap f I).toRingEquiv

/-- **A Galois extension of a Laurent series field with purely inseparable special fiber.**
For $a$ outside the $p$th powers in a field $F$ of characteristic $p$, the polynomial
$T^p-x^{p-1}T-a$ defines a degree-$p$ Galois extension of $F((x))$. The quotient of the monic
model $F[[x]][T]/(T^p-x^{p-1}T-a)$ by $x$ is isomorphic, as an $F$-algebra, to $F[T]/(T^p-a)$,
which is a purely inseparable extension of $F$ of degree $p$.

Source: Keith Conrad, [*A separable extension with inseparable residue field*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/sepfield-and-insep-resfield.pdf), Example 2.3, pp. 1–2. The special fiber is identified here on the monic model; no identification of the integral closure is needed. -/
public theorem laurent_separable_generic_inseparable_special_fiber {F : Type*} [Field F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (a : F) (ha : ∀ y : F, y^p≠a) :
    let R := PowerSeries F; let K := LaurentSeries F
    let f : R[X] := X^p-C (PowerSeries.X^(p-1))*X-C (PowerSeries.C a)
    let g := f.map (algebraMap R K); let s : F[X] := X^p-C a
    ∃ (ig : Irreducible g) (ir : Irreducible s),
      let : Fact (Irreducible g) := ⟨ig⟩; let : Fact (Irreducible s) := ⟨ir⟩
      letI : Field (AdjoinRoot g) := instField (K := LaurentSeries F)
      Module.finrank K (AdjoinRoot g)=p ∧ IsGalois K (AdjoinRoot g) ∧
      (∃ e : ZMod p ≃ g.rootSet (AdjoinRoot g), ∀ i, (e i).val = root g +
        (i.val : AdjoinRoot g) * algebraMap K _ (algebraMap R K PowerSeries.X)) ∧
      Nonempty ((AdjoinRoot f ⧸ (Ideal.span {(PowerSeries.X : R)}).map (of f)) ≃ₐ[F]
        AdjoinRoot s) ∧
      Module.finrank F (AdjoinRoot s)=p ∧ IsPurelyInseparable F (AdjoinRoot s) := by
  classical
  intro R K f g s
  have gt := (Fact.out : p.Prime).one_lt
  obtain ⟨ir,df,pi⟩ := fiber p a ha
  let cc : R →+* F := PowerSeries.constantCoeff
  have red : f.map cc=s := by
    have cx : cc PowerSeries.X=0 := PowerSeries.constantCoeff_X
    have ca : cc (PowerSeries.C a)=a := PowerSeries.constantCoeff_C a
    simp only [f,s,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,Polynomial.map_mul,
      map_pow,cx,ca,zero_pow (by omega : p-1 ≠ 0),C_0,zero_mul,sub_zero]
  have mon : f.Monic := by dsimp [f]; monicity!; simp [gt.le,gt.not_ge]
  have if0 : Irreducible f := mon.irreducible_of_irreducible_map cc f (by rw [red]; exact ir)
  have ig := (mon.irreducible_iff_irreducible_map_fraction_map (K := K)).mp if0
  refine ⟨ig,ir,?_⟩
  let : Fact (Irreducible g) := ⟨ig⟩; let : Fact (Irreducible s) := ⟨ir⟩
  let I : Ideal R := Ideal.span {PowerSeries.X}
  have ik : I=RingHom.ker cc := by ext x; exact Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff
  let e : (R ⧸ I) ≃+* F := (Ideal.quotEquivOfEq ik).trans
    (RingHom.quotientKerEquivOfSurjective (f := cc)
    (fun b => ⟨PowerSeries.C b,PowerSeries.constantCoeff_C b⟩))
  have ec : e.toRingHom.comp (Ideal.Quotient.mk I) = cc := by ext x; rfl
  let q := f.map (Ideal.Quotient.mk I)
  let e₁ : (AdjoinRoot f ⧸ I.map (of f)) ≃+* AdjoinRoot q := quotientModel f I
  let e₂ := mapRingEquiv e q s (by change Associated ((f.map _).map e.toRingHom) s
                                   rw [Polynomial.map_map,ec,red])
  let ef := e₁.trans e₂
  have hc : ∀ c : F, ef (algebraMap F (AdjoinRoot f ⧸ I.map (of f)) c) =
      algebraMap F (AdjoinRoot s) c := by
    intro c
    change e₂ (quotEquivQuotMap f I (Ideal.Quotient.mk _ (mk f (Polynomial.C
      (PowerSeries.C c))))) = _
    rw [quotEquivQuotMap_apply_mk]
    simp only [Polynomial.map_C]
    change e₂ (of q (Ideal.Quotient.mk I (PowerSeries.C c))) = _
    rw [coe_mapRingEquiv, map_of]
    change of s (cc (PowerSeries.C c)) = _
    rw [PowerSeries.constantCoeff_C]; rfl
  let u := algebraMap R K (PowerSeries.X : R)
  let : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  have un : u≠0 := (map_eq_zero_iff _ (IsFractionRing.injective R K)).not.mpr PowerSeries.X_ne_zero
  have H := generic p u (algebraMap R K (PowerSeries.C a))
    un g (by simp [g,f,u]) ig
  exact ⟨H.1,H.2.1,H.2.2,⟨AlgEquiv.ofCommutes ef hc⟩,df,pi⟩

end AdjoinRoot
