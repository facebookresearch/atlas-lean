/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# The finite-quotient completions of two additive groups

Reduction on finitely many prime powers and the Chinese remainder theorem give density
of the diagonal integers. Conversely every finite additive quotient of the integers is
read from a single composite modulus. Divisibility makes the rational case different.
-/

noncomputable section
namespace MathlibExt.NumberTheory
open CategoryTheory ProfiniteAddGrp.ProfiniteCompletion Filter Set Metric
open scoped Topology Function
public instance completionPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
private abbrev P := (p : Nat.Primes) → ℤ_[p.val]
private abbrev Z := AddGrpCat.of ℤ
private abbrev Q := AddGrpCat.of ℚ
private def diag : ℤ →+ P := AddMonoidHom.pi (fun p ↦ Int.castAddHom ℤ_[p.val])
private abbrev prodObj : ProfiniteAddGrp := ProfiniteAddGrp.of P
private def extZ : completion Z ⟶ prodObj := lift (AddGrpCat.ofHom (X := ℤ) (Y := P) diag)
private lemma marked (n : ℤ) : extZ (etaFn Z n)=diag n := by
  exact ConcreteCategory.congr_hom (lift_eta (P := prodObj)
    (AddGrpCat.ofHom (X := ℤ) (Y := P) diag)) n

private lemma red_cont (p : Nat.Primes) (k : ℕ) : Continuous (PadicInt.toZModPow (p:=p.val) k) := by
  apply continuous_iff_continuousAt.mpr; intro x
  apply Filter.EventuallyEq.continuousAt (y := PadicInt.toZModPow k x)
  apply Metric.eventually_nhds_iff.mpr
  have hp : 0<(p.val:ℝ) := by exact_mod_cast p.property.pos
  refine ⟨(p.val:ℝ)^(-(k:ℤ)),zpow_pos hp _, fun y hy ↦ ?_⟩
  apply sub_eq_zero.mp; rw [←map_sub,←RingHom.mem_ker,PadicInt.ker_toZModPow,
    ←PadicInt.norm_le_pow_iff_mem_span_pow]; exact le_of_lt (by simpa [dist_eq_norm] using hy)

private lemma denseDiag : DenseRange diag := by
  classical
  apply dense_iff_inter_open.mpr; rintro U hU ⟨x,hx⟩
  obtain ⟨T,s,hs,hsub⟩ := isOpen_pi_iff.mp hU x hx
  have approx (p : Nat.Primes) (hp : p∈T) : ∃ k : ℕ, ∀ z : ℤ_[p.val],
      PadicInt.toZModPow k z=PadicInt.toZModPow k (x p) → z∈s p := by
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (hs p hp).1 _ (hs p hp).2
    have pr : 1 < (p.val:ℝ) := by exact_mod_cast p.property.one_lt
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε
      (show (p.val:ℝ)⁻¹<1 by simpa using inv_lt_one_of_one_lt₀ pr)
    refine ⟨k,fun z hz ↦ hball ?_⟩
    have H : z-x p ∈ Ideal.span {(p.val:ℤ_[p.val])^k} := by
      rw [←PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,hz,sub_self]
    apply lt_of_le_of_lt _ hk; rw [dist_eq_norm,inv_pow,←zpow_natCast,←zpow_neg]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr H
  let k (p : Nat.Primes) := if h : p∈T then (approx p h).choose else 0
  let modp (p : Nat.Primes) := p.val ^ k p
  let a (p : Nat.Primes) := (PadicInt.toZModPow (k p) (x p)).val
  have cop : Set.Pairwise (T:Set Nat.Primes) (Nat.Coprime on modp) := fun p _ q _ h ↦
    ((Nat.coprime_primes p.property q.property).mpr (Subtype.val_injective.ne h)).pow _ _
  obtain ⟨n,hn⟩ := Nat.chineseRemainderOfFinset a modp T
    (fun p _ ↦ pow_ne_zero _ p.property.ne_zero) cop
  refine ⟨diag (n:ℤ),hsub ?_,⟨n,rfl⟩⟩
  intro p hp; apply (approx p hp).choose_spec
  have kp : k p=(approx p hp).choose := dite_eq_left (show p∈T from hp)
  rw [← kp]
  change PadicInt.toZModPow _ ((n:ℤ):ℤ_[p.val])=_
  rw [map_intCast]; push_cast
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (hn p hp) |>.trans (ZMod.natCast_zmod_val _)

private instance completionFactorFact (n : ℕ) (p : n.primeFactors) : Fact p.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩
private def reduce (n : ℕ) (hn : n ≠ 0) (x : P) : ZMod n :=
  (ZMod.equivPi n hn).symm (fun p ↦ PadicInt.toZModPow (n.factorization p)
    (x ⟨p.val, Nat.prime_of_mem_primeFactors p.2⟩))
private lemma reduce_diag (n : ℕ) (hn : n ≠ 0) (z : ℤ) : reduce n hn (diag z)=z := by
  apply (ZMod.equivPi n hn).injective; rw [reduce,RingEquiv.apply_symm_apply,map_intCast]
  ext p; change PadicInt.toZModPow _ (z:ℤ_[(p:ℕ)]) = _; rw [map_intCast]; rfl
private lemma reduce_cont (n : ℕ) (hn : n ≠ 0) : Continuous (reduce n hn) := by
  apply continuous_of_discreteTopology.comp
  exact continuous_pi fun p ↦ (red_cont ⟨p.val,Nat.prime_of_mem_primeFactors p.2⟩ _).comp
    (continuous_apply _)

private lemma inj_extZ : Function.Injective extZ := by
  intro x y h; apply Subtype.ext; funext H
  let G := ℤ ⧸ H.toAddSubgroup
  let n := Nat.card G
  have hn : n≠0 := Nat.card_pos.ne'
  let f := QuotientAddGroup.mk' H.toAddSubgroup
  have annih : f (n:ℤ)=0 := by
    rw [show (n:ℤ) = n • (1:ℤ) by simp, map_nsmul]; exact card_nsmul_eq_zero'
  let u := ZMod.lift n ⟨f,annih⟩
  let π : completion Z → G := fun x ↦ x.1 H
  have hc : Continuous π := (continuous_apply H).comp continuous_subtype_val
  have eq : (fun z : completion Z ↦ u (reduce n hn (extZ z))) = π := by
    apply (denseRange (G := Z)).equalizer _ hc
    · funext a; rw [Function.comp_apply,marked,reduce_diag]; exact ZMod.lift_coe ..
    · exact continuous_of_discreteTopology.comp ((reduce_cont n hn).comp extZ.hom.continuous)
  exact (congrFun eq x).symm.trans ((congrArg (fun p ↦ u (reduce n hn p)) h).trans (congrFun eq y))

/-- **The profinite completion maps for the integers and rationals.**
The discrete additive integers map diagonally to the product of all the p-adic integer rings;
this map is injective but not onto. The additive rational completion is trivial.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 26,
Example 26.17, p. 6, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes26.pdf>. -/
public theorem integer_and_rational_profinite_completion_maps :
    (∃ e : completion (AddGrpCat.of ℤ) ≃ₜ+ ((p : Nat.Primes) → ℤ_[p.val]),
      ∀ (z : ℤ) (p : Nat.Primes), e (etaFn (AddGrpCat.of ℤ) z) p = z) ∧
      Function.Injective (etaFn (AddGrpCat.of ℤ)) ∧ ¬Function.Surjective (etaFn (AddGrpCat.of ℤ)) ∧
      Subsingleton (completion (AddGrpCat.of ℚ)) ∧ Function.Surjective (etaFn (AddGrpCat.of ℚ)) ∧
      ¬Function.Injective (etaFn (AddGrpCat.of ℚ)) := by
  classical
  have dense : DenseRange extZ := by
    intro x; apply closure_mono _ (denseDiag x)
    rintro _ ⟨n,rfl⟩; exact ⟨etaFn Z n,marked n⟩
  have sur : Function.Surjective extZ := by
    intro x; have cl := dense x
    have hc : IsClosed (Set.range (fun z : completion Z ↦ extZ z)) :=
      extZ.hom.continuous.isClosedMap.isClosed_range
    change x ∈ closure (Set.range (fun z : completion Z ↦ extZ z)) at cl
    rw [hc.closure_eq] at cl; exact cl
  let e := AddEquiv.ofBijective extZ.hom.toAddMonoidHom ⟨inj_extZ,sur⟩
  let home := e.toEquiv.toHomeomorphOfContinuousClosed extZ.hom.continuous
    extZ.hom.continuous.isClosedMap
  let E : completion Z ≃ₜ+ P := {e with
    continuous_toFun := home.continuous
    continuous_invFun := home.symm.continuous}
  have injD : Function.Injective diag := fun a b eq ↦ Int.cast_injective (α := ℤ_[2])
    (congrFun eq (⟨2,Nat.prime_two⟩:Nat.Primes))
  have no : ¬Function.Surjective diag := by
    let x : P := fun p ↦ if p.val=2 then 0 else 1
    intro H; obtain ⟨a,ha⟩ := H x
    have at2 := congrFun ha (⟨2,Nat.prime_two⟩:Nat.Primes)
    have za : a=0 := by change (a:ℤ_[2])=ite _ _ _ at at2; simpa [x] using at2
    have at3 := congrFun ha (⟨3,Nat.prime_three⟩:Nat.Primes)
    change (a:ℤ_[3])=ite _ _ _ at at3; norm_num [za] at at3
  have trivial : Subsingleton (completion Q) := by
    constructor; intro x y; apply Subtype.ext; funext H
    have all (z : ℚ) : QuotientAddGroup.mk' H.toAddSubgroup z=0 := by
      let d := Nat.card (ℚ ⧸ H.toAddSubgroup)
      have hd : (d:ℚ)≠0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
      have hz : z = d • (z/d) := by rw [nsmul_eq_mul]; field_simp
      rw [hz,map_nsmul]; exact card_nsmul_eq_zero'
    obtain ⟨a,ha⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup (x.1 H)
    obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective H.toAddSubgroup (y.1 H)
    exact ha.symm.trans ((all a).trans ((all b).symm.trans hb))
  refine ⟨⟨E,fun a p ↦ congrFun (marked a) p⟩,fun a b eq ↦ injD ?_,fun H ↦ no ?_,trivial,
    fun x ↦ ⟨0,Subsingleton.elim _ _⟩,fun inj ↦ zero_ne_one (inj (Subsingleton.elim _ _))⟩
  · rw [← marked,← marked,eq]
  · intro x; obtain ⟨y,rfl⟩ := sur x; obtain ⟨a,rfl⟩ := H y; exact ⟨a,(marked a).symm⟩

end MathlibExt.NumberTheory
end
