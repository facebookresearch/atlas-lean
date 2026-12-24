/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.Idele
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic

/-!
# The positive unit representative of a rational idele class

## References

* J. S. Milne, *Class Field Theory*, Chapter V, Lemma 5.9.
-/

namespace NumberField.TopologicalIdeleGroup
open IsDedekindDomain Rat.HeightOneSpectrum Filter Topology
open scoped RestrictedProduct
private abbrev V := HeightOneSpectrum ℤ
private noncomputable instance rationalIdelePositiveUnitRepresentative_decEq : DecidableEq V :=
    Classical.decEq _
private noncomputable abbrev p (v : V) := primesEquiv v
local instance rationalIdelePositiveUnitRepresentative_factPrime (v : Nat.Primes) :
    Fact v.val.Prime := ⟨v.prop⟩
private abbrev I := TopologicalIdeleGroup ℤ ℚ
private abbrev J := FiniteIdeleGroup ℤ ℚ
private noncomputable abbrev U (v : V) := localIntegralUnitSubgroup ℤ ℚ v
private noncomputable abbrev inc :=
  RestrictedProduct.structureMap (fun v : V => (v.adicCompletion ℚ)ˣ)
    (fun v => (U v:Set _)) cofinite
private noncomputable abbrev di := principalEmbedding ℤ ℚ
private noncomputable abbrev vf (v : V) := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
private noncomputable abbrev realE :=
  InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
private noncomputable def arch : InfiniteIdeleGroup ℚ ≃ₜ* ℝˣ := by
  let e : Rat.infinitePlace.Completion ≃ₜ* ℝ := {
    __ := realE.toMulEquiv
    continuous_toFun :=
      (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).continuous
    continuous_invFun := (InfinitePlace.Completion.isometryEquivRealOfIsReal
      Rat.isReal_infinitePlace).symm.continuous }
  let f : InfiniteIdeleGroup ℚ ≃ₜ* Rat.infinitePlace.Completionˣ := {
    __ := Homeomorph.piUnique (fun v : InfinitePlace ℚ => v.Completionˣ)
    map_mul' := fun _ _ => rfl }
  exact f.trans (_root_.Units.mapContinuousMulEquiv e)
private lemma arch_di (q : ℚˣ) : (arch (di q).1:ℝ)=(q:ℚ) := by
  change realE (algebraMap ℚ _ q.val)=_
  rw [show algebraMap ℚ Rat.infinitePlace.Completion q.val=
    (q.val:Rat.infinitePlace.Completion) by simp]
  exact map_ratCast ..
private noncomputable abbrev P := _root_.Units.posSubgroup ℝ
private noncomputable abbrev A := P × (∀ v : V, U v)
private noncomputable def embed : A →* I where
  toFun a := (arch.symm a.1.val,inc a.2)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' _ _ := Prod.ext (map_mul _ _ _) rfl
private lemma em : Topology.IsOpenEmbedding embed := by
  have a : Topology.IsOpenEmbedding ((↑) : P → ℝˣ) := IsOpen.isOpenEmbedding_subtypeVal
    (isOpen_lt continuous_const _root_.Units.continuous_val)
  have b := RestrictedProduct.isOpenEmbedding_structureMap
    (fun v : V => FiniteIdeleGroup.isOpen_localIntegralUnitSubgroup ℤ ℚ v)
  exact (arch.symm.toHomeomorph.isOpenEmbedding.comp a).prodMap b
private lemma inRange (a : I) : a∈embed.range ↔ 0<(arch a.1:ℝ) ∧ ∀ v, a.2 v ∈ U v := by
  constructor
  · rintro ⟨⟨x,u⟩,rfl⟩; exact ⟨by
      change 0<(arch (arch.symm x.val):ℝ); rw [arch.apply_symm_apply]; exact x.2,fun v => (u v).2⟩
  · rintro ⟨pos,u⟩; exact ⟨(⟨arch a.1,pos⟩,fun v => ⟨a.2 v,u v⟩),
      Prod.ext (arch.symm_apply_apply _) rfl⟩
private noncomputable def ν (v : V) : (v.adicCompletion ℚ)ˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (vf v u.val).valuation
  map_one' := by change (vf v 1).valuation=0; simp
  map_mul' u t := by change (vf v (u.val*t.val)).valuation=_+_
                     rw [map_mul,Padic.valuation_mul] <;> simp
set_option backward.isDefEq.respectTransparency.types false in
private lemma valzero (v : V) (u : (v.adicCompletion ℚ)ˣ) : ν v u=1 ↔ u∈U v := by
  let e := vf v
  have eq (x : v.adicCompletion ℚ) : x∈v.adicCompletionIntegers ℚ ↔ ‖e x‖≤1 := by
    change _ ↔ e x ∈ PadicInt.subring (p v)
    constructor
    · intro hx; exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).mapsTo hx
    · intro hx
      obtain ⟨y,hy,he⟩ := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v).surjOn hx
      exact e.injective he ▸ hy
  have nz : e u.val ≠ 0 := (map_ne_zero e.toRingEquiv).mpr u.ne_zero
  rw [mem_localIntegralUnitSubgroup,eq,eq]
  have iv : e ((u⁻¹).val)=(e u.val)⁻¹ :=
    (congrArg e (_root_.Units.val_inv_eq_inv_val u)).trans (map_inv₀ e u.val)
  rw [iv,norm_inv]
  change (e u.val).valuation=0 ↔ _
  rw [Padic.norm_eq_zpow_neg_valuation nz]
  have h : 1<(p v:ℝ) := by exact_mod_cast (p v).prop.one_lt
  constructor
  · intro h0; rw [h0]; norm_num
  · rintro ⟨h1,h2⟩
    have eq : (p v:ℝ)^(-(e u.val).valuation) = (p v:ℝ)^(0:ℤ) := by
      rw [zpow_zero]
      exact le_antisymm h1 ((inv_le_one₀ (zpow_pos (by linarith : (0:ℝ)<p v) _)).mp h2)
    have := (zpow_right_inj₀ (by linarith : (0:ℝ)<p v) (by linarith : (p v:ℝ)≠1)).mp eq
    omega
set_option backward.isDefEq.respectTransparency.types false in
private lemma νdi (q : ℚˣ) (v : V) : (ν v ((di q).2 v)).toAdd=padicValRat (p v) q := by
  change (vf v (algebraMap ℚ _ q.val)).valuation=_
  exact (congrArg Padic.valuation ((vf v).commutes q.val)).trans (Padic.valuation_ratCast _)
private noncomputable def prime (v : V) : ℚˣ :=
  _root_.Units.mk0 ((p v).val:ℚ) (by exact_mod_cast (p v).prop.ne_zero)
private lemma delta (i j : V) : (ν i ((di (prime j)).2 i)).toAdd=if i=j then 1 else 0 := by
  rw [νdi]; change padicValRat (p i) ((p j).val:ℚ)=_; by_cases h : i=j
  · subst j; simp [padicValRat.self (p i).2.one_lt]
  · have nd : ¬(p i).val ∣ (p j).val := fun d => h (primesEquiv.injective (Subtype.ext
       ((Nat.prime_dvd_prime_iff_eq (p i).2 (p j).2).mp d)))
    simp [padicValRat.of_nat,h,multiplicity_eq_zero_of_not_dvd nd]
private noncomputable def divs (a : I) : V →₀ ℤ :=
  Finsupp.ofSupportFinite (fun v => (ν v (a.2 v)).toAdd) (by
  have h := a.2.2; rw [eventually_cofinite] at h
  exact h.subset (fun v hn => fun huv => hn ((valzero v _).mpr huv)))
private noncomputable def scalar (a : I) : ℚˣ :=
  (if (arch a.1:ℝ)<0 then -1 else 1) * (divs a).prod (fun v n => prime v ^ n)
set_option backward.isDefEq.respectTransparency.types false in
private lemma normalize (a : I) : a / di (scalar a) ∈ embed.range := by
  classical
  let f := divs a
  have vv (v : V) : ν v ((di (scalar a)).2 v)=ν v (a.2 v) := by
    let loc : ℚˣ →* (v.adicCompletion ℚ)ˣ := _root_.Units.map (algebraMap ℚ _).toMonoidHom
    let h := (ν v).comp loc
    have hprime (j : V) : (h (prime j)).toAdd=if v=j then 1 else 0 := delta v j
    have neg : h (-1)=1 := Multiplicative.toAdd.injective ((νdi (-1) v).trans (by simp))
    change h (scalar a)=_; dsimp only [scalar,Finsupp.prod]; rw [map_mul,map_prod]
    split <;> simp only [neg,map_one,one_mul]; all_goals
      apply Multiplicative.toAdd.injective; simp only [toAdd_prod,map_zpow,toAdd_zpow,hprime]
      simp only [Int.zsmul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
        Finsupp.mem_support_iff,ne_eq,ite_not]
      change (if (divs a) v = 0 then 0 else (divs a) v) = (divs a) v
      split <;> simp_all
  apply (inRange _).mpr
  constructor
  · have pos : 0<((f.prod fun v n => prime v^n : ℚˣ):ℚ) := by
      dsimp [Finsupp.prod]; change 0<(_root_.Units.coeHom ℚ (∏ i ∈ f.support,prime i ^ f i))
      rw [map_prod]; exact Finset.prod_pos (fun v _ => by
        rw [map_zpow]; exact zpow_pos (by exact_mod_cast (p v).prop.pos : (0:ℚ)<(p v).val) _)
    change 0<(arch (a.1/(di (scalar a)).1):ℝ); rw [map_div,_root_.Units.val_div_eq_div_val,arch_di]
    change 0<(arch a.1:ℝ)/(((if (arch a.1:ℝ)<0 then (-1:ℚˣ) else 1)*
      (f.prod fun v n => prime v^n):ℚˣ):ℚ)
    split <;> rename_i t
    · apply div_pos_of_neg_of_neg t
      exact_mod_cast (by simpa using pos : ((-1 * f.prod (fun v n => prime v^n):ℚˣ):ℚ)<0)
    · apply div_pos (lt_of_le_of_ne (not_lt.mp t) (arch a.1).ne_zero.symm)
      exact_mod_cast (by simpa using pos : ((1 * f.prod (fun v n => prime v^n):ℚˣ):ℚ)>0)
  · intro v; apply (valzero v _).mp; change ν v (a.2 v / ((di (scalar a)).2 v))=1
    exact (map_div (ν v) _ _).trans (div_eq_one.mpr (vv v).symm)
private lemma trivial (q : ℚˣ) (hq : di q ∈ embed.range) : q=1 := by
  obtain ⟨pos,h⟩ := (inRange _).mp hq
  have intg (r : ℚˣ) (hr : ∀ v, (di r).2 v∈U v) : ∃ t : ℤ, (t:ℚ)=r.val := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ r.val
    intro v; have H := (hr v).1
    change Valued.v (algebraMap ℚ (v.adicCompletion ℚ) r.val)≤1 at H
    have hv := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v r.val
    rw [congrFun (HeightOneSpectrum.algebraMap_adicCompletion ℤ ℚ v) r.val] at H
    exact hv ▸ H
  obtain ⟨x,hx⟩ := intg q h
  obtain ⟨y,hy⟩ := intg q⁻¹ (fun v => by
    rw [principalEmbedding_snd,finitePrincipalEmbedding_apply,map_inv]; exact (U v).inv_mem (h v))
  have xy : x*y=1 := by exact_mod_cast (show (x:ℚ)*y=1 by rw [hx,hy]; exact q.val_inv)
  rw [arch_di] at pos; have xp : 0<x := by exact_mod_cast (show (0:ℝ)<(x:ℚ) by simpa [hx] using pos)
  have := Int.eq_one_or_neg_one_of_mul_eq_one xy
  apply _root_.Units.ext; rw [←hx]; rcases this with rfl|rfl <;> norm_num at *

set_option backward.isDefEq.respectTransparency.types false in
private noncomputable def localUnit (v : V) : U v ≃ₜ* ℤ_[p v]ˣ := by
  letI : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v
  let g := ((Submonoid.ofClass (v.adicCompletionIntegers ℚ)).unitsEquivUnitsType).trans
    (_root_.Units.mapEquiv e.toRingEquiv.toMulEquiv)
  refine { g with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply _root_.Units.continuous_iff.mpr; constructor
    · exact e.continuous.comp
        (Continuous.subtype_mk (_root_.Units.continuous_val.comp continuous_subtype_val) _)
    · exact e.continuous.comp
        (Continuous.subtype_mk (_root_.Units.continuous_val.comp
          (continuous_inv.comp continuous_subtype_val)) _)
  · apply Continuous.subtype_mk; apply _root_.Units.continuous_iff.mpr; constructor
    · exact continuous_subtype_val.comp (e.symm.continuous.comp _root_.Units.continuous_val)
    · exact continuous_subtype_val.comp (e.symm.continuous.comp
        (_root_.Units.continuous_val.comp continuous_inv))
private abbrev B := P × (∀ l : Nat.Primes, ℤ_[l]ˣ)
private noncomputable def reindex : A ≃ₜ* B := by
  let e : (∀ v : V, U v) ≃ₜ* (∀ v : V, ℤ_[p v]ˣ) := {
    __ := MulEquiv.piCongrRight (fun v => (localUnit v).toMulEquiv)
    continuous_toFun := continuous_pi fun v => (localUnit v).continuous.comp (continuous_apply v)
    continuous_invFun := continuous_pi fun v =>
      (localUnit v).symm.continuous.comp (continuous_apply v) }
  let e' : (∀ v : V, ℤ_[p v]ˣ) ≃ₜ* (∀ l : Nat.Primes, ℤ_[l]ˣ) := {
    __ := Homeomorph.piCongrLeft (Y := fun l : Nat.Primes => ℤ_[l]ˣ) (primesEquiv (R := ℤ))
    map_mul' x y := by ext j; obtain ⟨v,rfl⟩ := (primesEquiv (R := ℤ)).surjective j; simp }
  let t := e.trans e'
  exact { (MulEquiv.refl P).prodCongr t.toMulEquiv with
    continuous_toFun := continuous_fst.prodMk (t.continuous.comp continuous_snd)
    continuous_invFun := continuous_fst.prodMk (t.symm.continuous.comp continuous_snd) }
private lemma reindex_local (a : A) (v : V) :
    (((reindex a).2 (p v)).val : ℚ_[p v]) = vf v (a.2 v).val.val := by
  change (((Equiv.piCongrLeft (fun q : Nat.Primes => ℤ_[q]ˣ) (primesEquiv (R := ℤ))
    (fun i => localUnit i (a.2 i))) (primesEquiv v)).val : ℚ_[p v])=_
  rw [Equiv.piCongrLeft_apply_apply]; rfl
private noncomputable def join : ℚˣ × B →* I :=
  (di.comp (MonoidHom.fst _ _)) * (embed.comp (reindex.symm.toMonoidHom.comp (MonoidHom.snd _ _)))
private lemma join_bij : Function.Bijective join := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr; rintro ⟨q,z⟩ h
    change di q*embed (reindex.symm z)=1 at h
    have eq := eq_inv_of_mul_eq_one_left h
    have q1 := trivial q ⟨(reindex.symm z)⁻¹,by rw [map_inv]; exact eq.symm⟩
    subst q; rw [map_one,one_mul] at h; have z1 := em.injective (h.trans embed.map_one.symm)
    exact Prod.ext rfl (by simpa using congrArg reindex z1)
  · intro a; obtain ⟨u,hu⟩ := normalize a
    refine ⟨(scalar a,reindex u),?_⟩; change di _ * embed (reindex.symm (reindex u))=_
    rw [reindex.symm_apply_apply,hu]
    change di (scalar a)*(a/di (scalar a))=a; rw [mul_comm,div_mul_cancel]
private lemma join_fst (a : I) : ((MulEquiv.ofBijective join join_bij).symm a).1=scalar a := by
  obtain ⟨u,hu⟩ := normalize a
  have eq : join (scalar a,reindex u)=a := by
    change di _*embed (reindex.symm (reindex u))=_
    rw [reindex.symm_apply_apply,hu]
    change di (scalar a)*(a/di (scalar a))=a; rw [mul_comm,div_mul_cancel]
  conv_lhs => rw [←eq]
  exact congrArg Prod.fst ((MulEquiv.ofBijective join join_bij).symm_apply_apply _)
private noncomputable def classMap : B →* TopologicalIdeleClassGroup ℤ ℚ :=
  (QuotientGroup.mk' (principalIdeles ℤ ℚ)).comp (embed.comp reindex.symm.toMonoidHom)
private lemma class_bij : Function.Bijective classMap := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr; intro u h
    obtain ⟨r,hr⟩ := (QuotientGroup.eq_one_iff _).mp h
    have r1 := trivial r ⟨reindex.symm u,hr.symm⟩
    rw [r1,map_one] at hr; have e := em.injective (hr.symm.trans embed.map_one.symm)
    simpa using congrArg reindex e
  · intro a; obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (principalIdeles ℤ ℚ) a
    obtain ⟨⟨r,u⟩,rfl⟩ := join_bij.2 x
    use u; change _=QuotientGroup.mk' _ (di r*embed (reindex.symm u)); rw [map_mul]
    have h : QuotientGroup.mk' (principalIdeles ℤ ℚ) (di r)=1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨r,rfl⟩
    rw [h,one_mul]; rfl

open scoped Classical in
/-- **Every rational idele class has a unique positive, everywhere finite-unit representative.**
Multiplication splits the idele group into discrete rational scalars, positive reals and
the product of the integral local unit groups. The rational scalar is the signed product of
the primes to their local valuation exponents; the restricted product makes support finite.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf),
v4.03, V, Lemma 5.9 and the ensuing idele-class example, pp. 180–181. -/
public theorem rational_idele_canonical_positive_unit_representative :
    letI : ∀ l : Nat.Primes, Fact l.val.Prime := fun l => ⟨l.prop⟩
    letI : TopologicalSpace ℚˣ := ⊥
    let B := _root_.Units.posSubgroup ℝ × (∀ l : Nat.Primes, ℤ_[l]ˣ)
    ∃ (d : TopologicalIdeleGroup ℤ ℚ ≃ₜ* (ℚˣ × B))
      (e : TopologicalIdeleClassGroup ℤ ℚ ≃ₜ* B),
      (∀ q, d (principalEmbedding ℤ ℚ q)=(q,1)) ∧
      (∀ a, e (QuotientGroup.mk a)=(d a).2) ∧
      (∀ a, let q := (d a).1; let u := a / principalEmbedding ℤ ℚ q
        (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
          ((u.1 Rat.infinitePlace).val) = ((d a).2.1.val:ℝ) ∧
        ∀ v : HeightOneSpectrum ℤ, Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (u.2 v).val =
          (((d a).2.2 (primesEquiv v)).val : ℚ_[primesEquiv v])) ∧
      ∀ a, let q := (d a).1
        q=(if ((InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
          ((a.1 Rat.infinitePlace).val))<0 then -1 else 1) *
          ∏ᶠ v : HeightOneSpectrum ℤ, (_root_.Units.mk0 (((primesEquiv v).val):ℚ)
            (by exact_mod_cast (primesEquiv v).prop.ne_zero)) ^
              (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v (a.2 v).val).valuation := by
  let : ∀ l : Nat.Primes, Fact l.val.Prime := fun l => ⟨l.prop⟩
  let : TopologicalSpace ℚˣ := ⊥
  let : DiscreteTopology ℚˣ := ⟨rfl⟩
  intro B
  have ct : Continuous join := ((continuous_of_discreteTopology (f := di)).comp continuous_fst).mul
    (em.continuous.comp (reindex.symm.continuous.comp continuous_snd))
  have op : IsOpenMap join := by
    intro s hs
    have eq : join '' s = ⋃ q : ℚˣ, (fun u => di q * embed (reindex.symm u)) ''
        ((fun u : B => (q,u)) ⁻¹' s) := by
      ext x; simp only [Set.mem_image,Set.mem_iUnion,Set.mem_preimage]
      exact ⟨fun ⟨⟨q,u⟩,h,e⟩ => ⟨q,u,h,e⟩,fun ⟨q,u,h,e⟩ => ⟨(q,u),h,e⟩⟩
    rw [eq]; apply isOpen_iUnion; intro q
    exact ((isOpenMap_mul_left (di q)).comp
      (em.isOpenMap.comp reindex.symm.toHomeomorph.isOpenMap)) _
      (hs.preimage (continuous_const.prodMk continuous_id))
  let j := MulEquiv.ofBijective join join_bij
  let d : (ℚˣ × B) ≃ₜ* I := { j with
    continuous_toFun := ct
    continuous_invFun := (j.toEquiv.toHomeomorphOfContinuousOpen ct op).symm.continuous }
  let h := MulEquiv.ofBijective classMap class_bij
  have hc : Continuous classMap :=
    QuotientGroup.continuous_mk.comp (em.continuous.comp reindex.symm.continuous)
  have ho : IsOpenMap classMap :=
    QuotientGroup.isOpenMap_coe.comp (em.isOpenMap.comp reindex.symm.toHomeomorph.isOpenMap)
  let e : B ≃ₜ* TopologicalIdeleClassGroup ℤ ℚ := { h with
    continuous_toFun := hc
    continuous_invFun := (h.toEquiv.toHomeomorphOfContinuousOpen hc ho).symm.continuous }
  refine ⟨d.symm,e.symm,?_,?_,?_,?_⟩
  · intro q; apply d.injective; rw [d.apply_symm_apply]
    change di q=di q*embed (reindex.symm 1); simp
  · intro a; obtain ⟨⟨r,u⟩,rfl⟩ := d.surjective a; rw [d.symm_apply_apply]
    apply e.injective; rw [e.apply_symm_apply]
    have zero : QuotientGroup.mk' (principalIdeles ℤ ℚ) (di r)=1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨r,rfl⟩
    exact (map_mul (QuotientGroup.mk' (principalIdeles ℤ ℚ)) (di r) (embed (reindex.symm u))).trans
      (by rw [zero,one_mul]; rfl)
  · intro a; obtain ⟨⟨q,u⟩,rfl⟩ := d.surjective a
    rw [d.symm_apply_apply]; dsimp only
    have norm : d (q,u)/di q=embed (reindex.symm u) := by
      change di q*embed (reindex.symm u)/di q=_; rw [mul_comm,mul_div_cancel_right]
    change (arch (d (q,u)/di q).1:ℝ)=u.1.val ∧ ∀ v, vf v ((d (q,u)/di q).2 v).val=_
    rw [norm]; constructor
    · change (arch (arch.symm (reindex.symm u).1.val):ℝ)=_; rw [arch.apply_symm_apply]; rfl
    · intro v; have hh := reindex_local (reindex.symm u) v
      rw [reindex.apply_symm_apply] at hh; exact hh.symm
  · intro a; rw [show (d.symm a).1=scalar a from join_fst a]
    dsimp only [scalar,Finsupp.prod]; congr 1
    symm; apply finprod_eq_prod_of_mulSupport_subset; intro v hv; apply Finsupp.mem_support_iff.mpr
    intro z; apply hv; change _ ^ ((divs a) v)=1; simp [z]

end NumberField.TopologicalIdeleGroup
