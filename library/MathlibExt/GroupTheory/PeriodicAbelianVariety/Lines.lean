/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Placement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group

/-! # Cyclic centralisers of nonidentity elements under drift and prime torsion conditions -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal

open Subgroup

/-- Nontrivial elements of finite order generate large prime subgroups with rigid conjugates. -/
public structure PrimeKernel (G : Type*) [Group G] : Prop where
  /-- Nonidentity torsion elements have prime order greater than `10 ^ 130`. -/
  size (u : G) : u ≠ 1 → IsOfFinOrder u → (orderOf u).Prime ∧ 10 ^ 130 < orderOf u
  /-- If such an element commutes with a conjugate, the conjugator is a power of it. -/
  normal (u a : G) : u ≠ 1 → IsOfFinOrder u → Commute u (a * u * a⁻¹) → a ∈ zpowers u

/-- Every nontrivial element has a cyclic centraliser. -/
@[expose] public def CentralLines (G : Type*) [Group G] : Prop :=
  ∀ t : G, t ≠ 1 → ∃ u : G, ∀ a, Commute a t ↔ a ∈ zpowers u

/-- Every bounded collection of movers of a fixed point is finite. -/
@[expose] public def ProperOrbit (G X : Type*) [Group G] [PseudoMetricSpace X] [MulAction G X] :
    Prop := ∀ (o : X) (R : ℝ), {g : G | mv g o ≤ R}.Finite

variable {G : Type*} [Group G] {t u a b : G}

/-- A prime-order element under this condition has no extra centraliser. -/
private theorem PrimeKernel.mem (p : PrimeKernel G) (ht : t ≠ 1) (hf : IsOfFinOrder t)
    (hc : Commute a t) : a ∈ zpowers t := by
  apply p.normal t a ht hf
  rw [hc.eq, mul_inv_cancel_right]

/-- Under `PrimeKernel`, powers from one to `10 ^ 130` preserve nonidentity. -/
private theorem PrimeKernel.power (p : PrimeKernel G) (ht : t ≠ 1)
    {n : ℕ} (hn : 0 < n) (hle : n ≤ 10 ^ 130) : t ^ n ≠ 1 := by
  intro H
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, H⟩
  have hd := Nat.le_of_dvd hn (orderOf_dvd_iff_pow_eq_one.mpr H)
  exact not_le.mpr (p.size _ ht hf).2 (hd.trans hle)

/-- Cyclic centralisers of nonidentity elements give transitivity of commutation through a
nonidentity element. -/
public theorem CentralLines.trans (c : CentralLines G) : RigidCentre G := by
  intro x y z hy hxy hyz
  obtain ⟨r, hr⟩ := c y hy
  obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp ((hr _).mp hxy)
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ((hr _).mp hyz.symm)
  exact ((Commute.refl r).zpow_left m).zpow_right n

/-- Cyclic centralisers and the prime torsion condition give reflection of commutation for
positive powers up to `10 ^ 130`. -/
public theorem CentralLines.reflects (c : CentralLines G) (p : PrimeKernel G)
    {n : ℕ} (hn : 0 < n) (hle : n ≤ 10 ^ 130) : Reflects G n := by
  intro x y h
  by_cases hy : y = 1
  · rw [hy]; exact Commute.one_right _
  exact c.trans _ _ _ (p.power hy hn hle) h ((Commute.refl y).pow_left n)

private theorem normalizes_line (c : CentralLines G) (ht : t ≠ 1)
    (hu : ∀ x, Commute x t ↔ x ∈ zpowers u) (hc : Commute t (a * t * a⁻¹)) :
    a * u * a⁻¹ ∈ zpowers u := by
  have H := ((hu u).mpr (mem_zpowers _)).map (MulAut.conj a).toMonoidHom
  have he : a * t * a⁻¹ ≠ 1 := by
    intro e
    apply ht
    simpa [mul_assoc] using congrArg (fun z => a⁻¹ * (z * a)) e
  exact (hu _).mp (c.trans _ _ _ he H hc.symm)

/-- Cyclic centralisers and the prime torsion condition imply conjugacy rigidity. -/
public theorem CentralLines.rigid (c : CentralLines G) (p : PrimeKernel G) : ConjRigid G := by
  intro g h hc
  by_cases hg : g = 1
  · rw [hg]; exact Commute.one_left _
  by_cases hf : IsOfFinOrder g
  · obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (p.normal g h hg hf hc)
    exact (Commute.refl _).zpow_right n
  obtain ⟨r, hr⟩ := c g hg
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp ((hr _).mp (Commute.refl g))
  have hinf : ¬ IsOfFinOrder r := fun e => hf (hk ▸ e.zpow)
  have h₁ := normalizes_line c hg hr hc
  have h₂ : Commute g (h⁻¹ * g * (h⁻¹)⁻¹) := by
    have H := hc.symm.map (MulAut.conj h⁻¹).toMonoidHom
    simpa [MulAut.conj_apply, mul_assoc] using H
  obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (normalizes_line c hg hr h₂)
  have h₃ : zpowers r = zpowers (h * r * h⁻¹) := by
    apply le_antisymm _ (zpowers_le.mpr h₁)
    apply zpowers_le.mpr
    refine mem_zpowers_iff.mpr ⟨n, ?_⟩
    have e := congrArg (fun z => h * z * h⁻¹) hn
    rw [conj_zpow]
    simpa [mul_assoc] using e
  have hs : h ^ 2 * r * (h ^ 2)⁻¹ = r := by
    rw [sq, show h * h * r * (h * h)⁻¹ = h * (h * r * h⁻¹) * h⁻¹ by group]
    rcases (Subgroup.zpowers_eq_zpowers_iff hinf).mp h₃ with H | H
    · rw [← H, ← H]
    · rw [← H, show h * r⁻¹ * h⁻¹ = (h * r * h⁻¹)⁻¹ by group, ← H, inv_inv]
  have hpow : Commute (h ^ 2) r := by
    change h ^ 2 * r = r * h ^ 2
    exact mul_inv_eq_iff_eq_mul.mp hs
  have hcomm := hpow.zpow_right k
  rw [hk] at hcomm
  exact c.reflects p (by decide : 0 < 2) (by decide) _ _ hcomm.symm

private theorem cyclic_of_finite_central {C : Type*} [Group C] (f : C)
    (hf : f ∈ center C) [(zpowers f).FiniteIndex]
    (ht : ∀ a : C, IsOfFinOrder a → a = 1) : IsCyclic C := by
  let H := zpowers f
  let _ : CommGroup H := IsCyclic.commGroup
  have hc : H ≤ center C := zpowers_le.mpr hf
  let F : C →* H := MonoidHom.transfer (MonoidHom.id H)
  refine isCyclic_of_injective F ((MonoidHom.ker_eq_bot_iff _).mp ?_)
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  apply ht
  have hkey : ∀ (k : ℕ) (g : C), g⁻¹ * x ^ k * g ∈ H → g⁻¹ * x ^ k * g = x ^ k := by
    intro k g he
    have hw := Subgroup.mem_center_iff.mp (hc he) g
    apply mul_right_cancel (b := g)
    simpa [mul_assoc] using hw.symm
  change MonoidHom.transfer (MonoidHom.id H) x = 1 at hx
  rw [MonoidHom.transfer_eq_pow _ x hkey] at hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨H.index, Subgroup.index_pos, congrArg Subtype.val hx⟩

section Action

variable {X : Type*} [PseudoMetricSpace X] [MulAction G X] [IsIsometricSMul G X]
  {δ : ℝ} {m : ℕ}

private theorem finite_index (v : VertexMetric X) (h : Metric.IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (dr : Drift G X δ m) (pr : ProperOrbit G X) (o : X)
    (ht : ¬ IsOfFinOrder t) :
    (zpowers (⟨t, mem_centralizer_singleton_iff.mpr (Commute.refl t)⟩ :
      centralizer {t})).FiniteIndex := by
  let C := centralizer {t}
  let f : C := ⟨t, mem_centralizer_singleton_iff.mpr (Commute.refl t)⟩
  let H := zpowers f
  let R := placeBound m δ (mv t o)
  let S : Set C := {g | mv (g : G) o ≤ R}
  have hs : S.Finite := Set.Finite.preimage (f := C.subtype) C.subtype_injective.injOn (pr o R)
  have covers : Set.univ ⊆ (fun a : C => (a : C ⧸ H)) '' S := by
    intro z _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    have hc : Commute (a : G) t := mem_centralizer_singleton_iff.mp a.property
    have ha : mv t ((a : G) • o) ≤ mv t o := by
      unfold mv
      rw [← mul_smul, ← hc.eq, mul_smul, dist_smul]
    obtain ⟨b, hb, hd'⟩ := place v h hd dr ht ht (Commute.refl t) ha (le_refl (mv t o))
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hb
    refine ⟨a * f ^ j, ?_, QuotientGroup.eq.mpr ?_⟩
    · change dist o (((a : G) * t ^ j) • o) ≤ _
      rw [(hc.zpow_right j).eq, mul_smul]
      exact hd'
    · rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact H.inv_mem (Subgroup.zpow_mem _ (mem_zpowers _) _)
  have : Finite (C ⧸ H) := Set.finite_univ_iff.mp ((hs.image _).subset covers)
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Cyclic centralisers of nonidentity elements under drift, properness and the prime torsion
condition on a nonempty δ-hyperbolic vertex space with `1 ≤ δ`. -/
public theorem central_lines (v : VertexMetric X) (h : Metric.IsDeltaHyperbolic X δ)
    (hd : 1 ≤ δ) (dr : Drift G X δ m) (pr : ProperOrbit G X) (o : X) (p : PrimeKernel G) :
    CentralLines G := by
  intro g hg
  by_cases hf : IsOfFinOrder g
  · refine ⟨g, fun a => ⟨p.mem hg hf, ?_⟩⟩
    rintro ha
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp ha
    exact (Commute.refl g).zpow_left i
  let C := centralizer {g}
  let f : C := ⟨g, mem_centralizer_singleton_iff.mpr (Commute.refl g)⟩
  have : (zpowers f).FiniteIndex := finite_index v h hd dr pr o hf
  have hc : f ∈ center C := mem_center_iff.mpr fun a =>
    Subtype.ext (mem_centralizer_singleton_iff.mp a.property).eq
  have ht (a : C) (ha : IsOfFinOrder a) : a = 1 := by
    by_contra hne
    have ha' : IsOfFinOrder (a : G) := by
      obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val he⟩
    have hm := p.mem (show (a : G) ≠ 1 from fun e => hne (Subtype.ext e)) ha'
      (mem_centralizer_singleton_iff.mp a.property).symm
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp hm
    exact hf (hn ▸ ha'.zpow)
  have : IsCyclic C := cyclic_of_finite_central f hc ht
  obtain ⟨r, hr⟩ := IsCyclic.exists_generator (α := C)
  refine ⟨r.val, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem_zpowers_iff.mp (hr ⟨a, mem_centralizer_singleton_iff.mpr ha⟩)
    exact mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val hn⟩
  · obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ha
    exact (mem_centralizer_singleton_iff.mp r.property).zpow_left n

end Action

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal
