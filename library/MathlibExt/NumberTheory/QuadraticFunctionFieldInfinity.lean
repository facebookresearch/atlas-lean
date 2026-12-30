/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
noncomputable section
open Polynomial Algebra IntermediateField
open scoped Polynomial IntermediateField
public instance infinityFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev k := ZMod 5
private abbrev K := RatFunc k
private abbrev poly (u : K) := Algebra.adjoin k {u}
private abbrev laur (u : K) := Algebra.adjoin k {u,u⁻¹}
private lemma frac {S : Set K} (gen : IntermediateField.adjoin k S = ⊤) :
    IsFractionRing (Algebra.adjoin k S) K := by
  apply IsFractionRing.of_field; intro z
  have hz : z∈IntermediateField.adjoin k S := by rw [gen]; trivial
  obtain ⟨a,ha,b,hb,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩
private lemma normalPoly (u : K) (tr : Transcendental k u) : IsIntegrallyClosed (poly u) := by
  let polynomialCoordinateUFD := tr.uniqueFactorizationMonoid_adjoin
  infer_instance
private lemma onlyConsts (u : K) (tr : Transcendental k u) (x : (poly u)ˣ) :
    ∃ c : kˣ, ((x:poly u):K)=algebraMap k K c := by
  let e := Polynomial.algEquivOfTranscendental k u tr
  obtain ⟨a,ha,h⟩ := Polynomial.isUnit_iff.mp (x.isUnit.map e.symm.toRingHom)
  obtain ⟨c,rfl⟩ := ha; refine ⟨c,?_⟩
  have eq := congrArg (fun p ↦ (e p:K)) h
  simpa [e] using eq.symm
private lemma laurData (u : K) (hu : u ≠ 0) (tr : Transcendental k u) :
    IsIntegrallyClosed (laur u) ∧ (∀ x : (laur u)ˣ, ∃ c : kˣ, ∃ j : ℤ,
      ((x:laur u):K)=algebraMap k K c*u^j) := by
  let R := poly u; let L := laur u
  have h : R≤L := Algebra.adjoin_mono (by simp)
  let embed := Subalgebra.inclusion h
  let coordinateLocalizationAlgebra := embed.toAlgebra
  let a : R := ⟨u,Algebra.self_mem_adjoin_singleton _ _⟩
  have au : IsUnit (embed a) := by
    apply isUnit_iff_exists_inv.mpr
    exact ⟨⟨u⁻¹,Algebra.subset_adjoin (by simp)⟩,Subtype.ext (mul_inv_cancel₀ hu)⟩
  have clear (z : K) (hz : z∈L) : ∃ n : ℕ, z*u^n∈R := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx => rcases hx with h|h
                  · subst x; exact ⟨0,by simpa only [pow_zero,mul_one] using (a.property : u∈R)⟩
                  · obtain rfl := Set.mem_singleton_iff.mp h
                    exact ⟨1,by simp [hu]⟩
    | algebraMap c => exact ⟨0,by rw [pow_zero,mul_one]; exact R.algebraMap_mem c⟩
    | add x y _ _ ex ey =>
      obtain ⟨m,hm⟩ := ex; obtain ⟨n,hn⟩ := ey; refine ⟨m+n,?_⟩
      rw [show (x+y)*u^(m+n)=x*u^m*u^n+y*u^n*u^m by rw [pow_add]; ring]
      exact R.add_mem (R.mul_mem hm (R.pow_mem a.2 _)) (R.mul_mem hn (R.pow_mem a.2 _))
    | mul x y _ _ ex ey =>
      obtain ⟨m,hm⟩ := ex; obtain ⟨n,hn⟩ := ey; refine ⟨m+n,?_⟩
      rw [show x*y*u^(m+n)=(x*u^m)*(y*u^n) by rw [pow_add]; ring]; exact R.mul_mem hm hn
  let coordinateAway : IsLocalization.Away a L := IsLocalization.Away.mk a au
    (fun z ↦ by obtain ⟨n,hn⟩ := clear z z.2; exact ⟨n,⟨_,hn⟩,rfl⟩)
    (fun x y e ↦ ⟨0,by simpa using Subalgebra.inclusion_injective h e⟩)
  let coordinateNormal := normalPoly u tr
  constructor
  · apply isIntegrallyClosed_of_isLocalization L (Submonoid.powers a)
    rintro _ ⟨n,rfl⟩; apply mem_nonZeroDivisors_of_ne_zero
    exact pow_ne_zero _ (fun e ↦ hu (congrArg Subtype.val e))
  · intro x; obtain ⟨n,b,eq⟩ := IsLocalization.Away.surj a (x:L)
    have ub : IsUnit (algebraMap R L b) := eq ▸ x.isUnit.mul (au.pow n)
    obtain ⟨m,hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (x := a)).mp ub
    let e := Polynomial.algEquivOfTranscendental k u tr
    have aa : e.symm a=Polynomial.X := Polynomial.algEquivOfTranscendental_symm_gen ..
    have dd := map_dvd e.symm.toRingHom hm; rw [map_pow] at dd; change e.symm b ∣ (e.symm a)^m at dd
    rw [aa] at dd
    obtain ⟨j,_,q,hq⟩ := (dvd_prime_pow (Polynomial.prime_X (R := k)) m).mp dd
    obtain ⟨c,hc,H⟩ := Polynomial.isUnit_iff.mp q.isUnit; obtain ⟨c,rfl⟩ := hc
    have pq := congrArg (fun z ↦ (e z:K)) hq
    simp only [← H,map_mul,map_pow,AlgEquiv.apply_symm_apply] at pq
    have pq2 : (b:K)*algebraMap k K c=u^j := by simpa [e] using pq
    have bb : (b:K)=algebraMap k K ↑c⁻¹*u^j := by
      calc (b:K) = (algebraMap k K ↑c⁻¹ * algebraMap k K c) * b := by
             rw [← map_mul,Units.inv_mul,map_one,one_mul]
           _ = _ := by rw [← pq2]; ring
    have ee := congrArg (fun x:L ↦ (x:K)) eq
    change ((x:L):K)*u^n=(b:K) at ee
    refine ⟨c⁻¹,(j:ℤ)-n,?_⟩; rw [zpow_sub₀ hu,zpow_natCast,zpow_natCast]
    field_simp [hu]; linear_combination ee+bb
private lemma normalization (A B : Subalgebra k K) (h : A ≤ B) [IsFractionRing B K]
    [IsIntegrallyClosed B] (intB : ∀ x ∈ B, IsIntegral A x) (z : K) : IsIntegral A z ↔ z∈B := by
  let coordinateTowerAlgebra := (Subalgebra.inclusion h).toAlgebra
  let coordinateTower := Subalgebra.inclusion.isScalarTower_right h K
  constructor
  · intro hz; obtain ⟨y,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hz.tower_top (A := B))
    exact e ▸ y.2
  · exact intB z
private lemma integralRoot (A : Subalgebra k K) (x : K) (a b : A)
    (h : x ^ 2 + (a : K) * x + b = 0) : IsIntegral A x := by
  refine ⟨X^2+C a*X+C b,?_,?_⟩
  · simpa [add_assoc] using (monic_X_pow_add (p := C a*X+C b) (n := 2) (by compute_degree!))
  · simpa using h

/-- **Moving infinity changes the unit rank in the same quadratic function field.**
In $\mathbb F_5(u)$ put $t=u+u^{-1}$, $t'=1/(t-2)$ and $v=1/(u-1)$, so that $t'=v^2+v$ and $\mathbb
F_5(t)=\mathbb F_5(t')$, over which $\mathbb F_5(u)$ is quadratic. The integral closure of $\mathbb
F_5[t]$ in $\mathbb F_5(u)$ is $\mathbb F_5[u,u^{-1}]$, whose units are the $cu^j$ with $c\in\mathbb
F_5^\times$, $j\in\mathbb Z$; that of $\mathbb F_5[t']$ is $\mathbb F_5[v]$, whose units are
constant. So the unit ranks are $1$ and $0$.

Source: A. V. Sutherland, MIT 18.785, Fall 2021, Lecture 15, Remark 15.14, p. 8,
<https://math.mit.edu/classes/18.785/2021fa/LectureNotes15.pdf#page=8>. The two coordinates and
normalizations are derived here as an illustration of the dependence described there. -/
public theorem quadratic_function_field_two_choices_of_infinity :
    let u := (RatFunc.X : RatFunc (ZMod 5)); let v := (u-1)⁻¹
    let t := u+u⁻¹; let t' := (t-2)⁻¹; let L := Algebra.adjoin (ZMod 5) {u,u⁻¹}
    let V := Algebra.adjoin (ZMod 5) {v}
    IntermediateField.adjoin (ZMod 5) {t}=IntermediateField.adjoin (ZMod 5) {t'} ∧
      Module.finrank (IntermediateField.adjoin (ZMod 5) {t}) (RatFunc (ZMod 5))=2 ∧
      t'=v^2+v ∧ (∀ z, IsIntegral (Algebra.adjoin (ZMod 5) {t}) z ↔ z∈L) ∧
      (∀ z, IsIntegral (Algebra.adjoin (ZMod 5) {t'}) z ↔ z∈V) ∧
      (∀ x : Lˣ, ∃ c : (ZMod 5)ˣ, ∃ j : ℤ, ((x:L):RatFunc (ZMod 5))=algebraMap (ZMod 5) _ c*u^j) ∧
      (∀ c : (ZMod 5)ˣ, ∀ j : ℤ, ∃ x : Lˣ, ((x:L):RatFunc (ZMod 5))=algebraMap (ZMod 5) _ c*u^j) ∧
      (∀ x : Vˣ, ∃ c : (ZMod 5)ˣ, ((x:V):RatFunc (ZMod 5))=algebraMap (ZMod 5) _ c) := by
  intro u v t t' L V
  have hu : u≠0 := RatFunc.X_ne_zero
  have hu1 : u-1≠0 := by
    intro eq; have e : u=RatFunc.C (1:k) := by simpa using sub_eq_zero.mp eq
    have huEq : (RatFunc.X : K)=1 := sub_eq_zero.mp eq
    have := congrArg RatFunc.intDegree huEq; simp at this
  have hbase : t-2=(u-1)^2/u := by dsimp [t]; field_simp [hu]; ring
  have ht : t'=v^2+v := by
    dsimp only [t',v]; rw [hbase,inv_div]; field_simp [hu1]; ring
  have fg : IntermediateField.adjoin k {t}=IntermediateField.adjoin k {t'} := by
    apply le_antisymm <;> apply IntermediateField.adjoin_simple_le_iff.mpr
    · let F := IntermediateField.adjoin k {t'}
      have h : t'∈F := IntermediateField.mem_adjoin_simple_self k _
      have e : t=t'⁻¹+2 := by simp [t']
      exact e ▸ F.add_mem (F.inv_mem h) (F.natCast_mem 2)
    · let F := IntermediateField.adjoin k {t}
      have h : t∈F := IntermediateField.mem_adjoin_simple_self k _
      exact F.inv_mem (F.sub_mem h (F.natCast_mem 2))
  have vg : IntermediateField.adjoin k {v}=⊤ := by
    rw [← RatFunc.adjoin_X (K:=k)]; apply le_antisymm
    · rw [RatFunc.adjoin_X]; exact le_top
    · apply IntermediateField.adjoin_simple_le_iff.mpr; let F := IntermediateField.adjoin k {v}
      have h : v∈F := IntermediateField.mem_adjoin_simple_self k _
      have e : u=v⁻¹+1 := by simp [v]
      change u ∈ F
      exact e ▸ F.add_mem (F.inv_mem h) F.one_mem
  have tv : Transcendental k v := v.transcendental_of_ne_C (by
    rintro ⟨c,h⟩
    have cm : RatFunc.C c ∈ (⊥ : IntermediateField k K) := ⟨c,rfl⟩
    have bot : IntermediateField.adjoin k {v}=⊥ :=
      IntermediateField.adjoin_simple_eq_bot_iff.mpr (h ▸ cm)
    have gen : (⊥ : IntermediateField k K)=⊤ := bot.symm.trans vg
    have mem : (RatFunc.X : K) ∈ (⊥ : IntermediateField k K) := by rw [gen]; trivial
    obtain ⟨a,ea⟩ := mem
    exact RatFunc.transcendental_X (ea ▸ (isIntegral_algebraMap (x:=a)).isAlgebraic))
  have lg : IntermediateField.adjoin k {u,u⁻¹}=⊤ := by
    apply top_unique; rw [← RatFunc.adjoin_X (K := k)]
    apply IntermediateField.adjoin.mono; intro z hz; obtain rfl := Set.mem_singleton_iff.mp hz
    exact Set.mem_insert u _
  let coordinateLaurFractions := frac lg
  let coordinatePolynomialFractions := frac vg
  have ⟨coordinateLaurNormal,lu⟩ := laurData u hu RatFunc.transcendental_X
  let coordinatePolyNormal := normalPoly v tv
  have U : u∈L := Algebra.subset_adjoin (by simp)
  have Ui : u⁻¹∈L := Algebra.subset_adjoin (by simp)
  have Vv : v∈V := Algebra.self_mem_adjoin_singleton _ _
  have a : poly t ≤ L := Algebra.adjoin_le (by simpa using L.add_mem U Ui)
  have b : poly t' ≤ V := Algebra.adjoin_le (by simpa [ht] using V.add_mem (V.pow_mem Vv 2) Vv)
  let tau : poly t := ⟨t,Algebra.self_mem_adjoin_singleton _ _⟩
  let rho : poly t' := ⟨t',Algebra.self_mem_adjoin_singleton _ _⟩
  have intl : ∀ z∈L, IsIntegral (poly t) z := by
    intro z hz; induction hz using Algebra.adjoin_induction with
    | mem x hx => rcases hx with e|e
                  · subst x; apply integralRoot _ _ (-tau) 1
                    change u^2+ -t*u+1=0; dsimp [t]; field_simp; ring
                  · obtain rfl := Set.mem_singleton_iff.mp e; apply integralRoot _ _ (-tau) 1
                    change (u⁻¹)^2+ -t*u⁻¹+1=0; dsimp [t]; field_simp; ring
    | algebraMap c => exact (isIntegral_algebraMap (A:=K) (x := algebraMap k (poly t) c))
    | add _ _ _ _ h g => exact h.add g
    | mul _ _ _ _ h g => exact h.mul g
  have intv : ∀ z∈V, IsIntegral (poly t') z := by
    intro z hz; induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl := Set.mem_singleton_iff.mp hx; apply integralRoot _ _ 1 (-rho)
      change v^2+1*v+ -t'=0; linear_combination -ht
    | algebraMap c => exact (isIntegral_algebraMap (A:=K) (x := algebraMap k (poly t') c))
    | add _ _ _ _ h g => exact h.add g
    | mul _ _ _ _ h g => exact h.mul g
  have degree : Module.finrank (IntermediateField.adjoin k {t}) K=2 := by
    rw [RatFunc.finrank_eq_max_natDegree]
    have form : t=algebraMap (Polynomial k) K (X^2+1)/algebraMap (Polynomial k) K X := by
      simp [t,u,RatFunc.algebraMap_X]; field_simp
    have cop : IsCoprime (X^2+1 : Polynomial k) X := ⟨1,-X,by ring⟩
    let coordinateClassicalEq : DecidableEq k := Classical.decEq k
    rw [form,RatFunc.num_div,RatFunc.denom_div _ X_ne_zero]
    have g : GCDMonoid.gcd (X^2+1 : Polynomial k) X = 1 := by
      rw [← normalize_gcd,normalize_eq_one]
      exact cop.isRelPrime (gcd_dvd_left ..) (gcd_dvd_right ..)
    rw [g]; simp
  let Uunit : Lˣ := Units.mkOfMulEqOne (⟨u,U⟩:L) (⟨u⁻¹,Ui⟩:L) (Subtype.ext (mul_inv_cancel₀ hu))
  refine ⟨fg,degree,ht,normalization _ L a intl,normalization _ V b intv,lu,?_,onlyConsts v tv⟩
  intro c j; refine ⟨Units.map (algebraMap k L) c*Uunit^j,?_⟩
  let inc := Units.map L.val.toMonoidHom
  have e : ((Uunit^j : Lˣ).val:K) = u^j := by
    change ((inc (Uunit^j) : Kˣ):K) = _
    rw [map_zpow,Units.val_zpow_eq_zpow_val]; rfl
  change algebraMap k K c*((Uunit^j : Lˣ).val:K)=_; rw [e]

end
end MetaMathlibExt
