/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.CoherentStep

/-!
# Free-by-finite groups are coherent
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence

open Approx

section FreeByFinite

-- A finitely generated free group is finitely presented.
theorem isFinitelyPresented_of_free {L : Type*} [Group L] [IsFreeGroup L] [hL : Group.FG L] :
    Group.IsFinitelyPresented L := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hL
  let σ : L →* FreeGroup α :=
    IsFreeGroup.lift fun g => Function.surjInv hφ (IsFreeGroup.of g)
  refine isFinitelyPresented_of_retract φ σ fun x => ?_
  have h : φ.comp σ = MonoidHom.id L := by
    apply IsFreeGroup.ext_hom
    intro a
    simp only [σ, MonoidHom.comp_apply, IsFreeGroup.lift_of, MonoidHom.id_apply]
    exact Function.surjInv_eq hφ _
  exact congrArg (fun F => F x) h

section Extension

variable {L : Type*} [Group L] (N : Subgroup L) [N.Normal]

private noncomputable def rp (q : L ⧸ N) : L := Quotient.out q

omit [N.Normal] in
private theorem mk_rp (q : L ⧸ N) : (QuotientGroup.mk (rp N q) : L ⧸ N) = q := Quotient.out_eq q

private theorem cocycle_mem (q q' : L ⧸ N) : rp N q * rp N q' * (rp N (q * q'))⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    mk_rp, mk_rp, mk_rp, mul_inv_cancel]

private noncomputable def coc (q q' : L ⧸ N) : N := ⟨_, cocycle_mem N q q'⟩

private theorem isFinitelyPresented_of_finiteIndex
    [Finite (L ⧸ N)] [hN : Group.IsFinitelyPresented N] :
    Group.IsFinitelyPresented L := by
  classical
  obtain ⟨n, ψ, hψ, -⟩ := hN.out
  let P := Monoid.Coprod N (FreeGroup (L ⧸ N))
  let ι : N →* P := Monoid.Coprod.inl
  let τ : L ⧸ N → P := fun q => Monoid.Coprod.inr (FreeGroup.of q)
  let π : P →* L := Monoid.Coprod.lift N.subtype (FreeGroup.lift (rp N))
  have hπι : ∀ a, π (ι a) = a := fun a => Monoid.Coprod.lift_apply_inl _ _ _
  have hπτ : ∀ q, π (τ q) = rp N q := fun q =>
    (Monoid.Coprod.lift_apply_inr _ _ _).trans FreeGroup.lift_apply_of
  let A₁ : Set P := Set.range fun p : (L ⧸ N) × Fin n => τ p.1 * ι (ψ (FreeGroup.of p.2)) *
    (τ p.1)⁻¹ * (ι (MulAut.conjNormal (rp N p.1) (ψ (FreeGroup.of p.2))))⁻¹
  let A₂ : Set P := Set.range fun p : (L ⧸ N) × (L ⧸ N) => τ p.1 * τ p.2 *
    (ι (coc N p.1 p.2) * τ (p.1 * p.2))⁻¹
  have hsurj : Function.Surjective π := by
    intro x
    have hx : x * (rp N (QuotientGroup.mk x))⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mk_rp,
        mul_inv_cancel]
    refine ⟨ι ⟨_, hx⟩ * τ (QuotientGroup.mk x), ?_⟩
    rw [map_mul, hπι, hπτ, inv_mul_cancel_right]
  refine Group.IsFinitelyPresented.of_surjective π hsurj
    ⟨A₁ ∪ A₂, (Set.finite_range _).union (Set.finite_range _), le_antisymm ?_ ?_⟩
  · apply Subgroup.normalClosure_le_normal
    rintro _ (⟨⟨q, i⟩, rfl⟩ | ⟨⟨q, q'⟩, rfl⟩)
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hπι, hπτ, MulAut.conjNormal_apply]
      group
    · rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hπι, hπτ, coc]
      group
  · set M := Subgroup.normalClosure (A₁ ∪ A₂)
    let ι' : N →* P ⧸ M := (QuotientGroup.mk' M).comp ι
    let τ' : L ⧸ N → P ⧸ M := fun q => QuotientGroup.mk' M (τ q)
    have hrel1 : ∀ q a, τ' q * ι' a * (τ' q)⁻¹ = ι' (MulAut.conjNormal (rp N q) a) := by
      intro q a
      have h : ((MulAut.conj (τ' q)).toMonoidHom.comp ι').comp ψ =
          (ι'.comp (MulAut.conjNormal (rp N q)).toMonoidHom).comp ψ := by
        apply FreeGroup.ext_hom
        intro i
        have hmem : τ q * ι (ψ (FreeGroup.of i)) * (τ q)⁻¹ *
            (ι (MulAut.conjNormal (rp N q) (ψ (FreeGroup.of i))))⁻¹ ∈ M :=
          Subgroup.subset_normalClosure (Or.inl ⟨(q, i), rfl⟩)
        rw [← QuotientGroup.eq_one_iff] at hmem
        exact mul_inv_eq_one.mp hmem
      obtain ⟨w, rfl⟩ := hψ a
      exact congrArg (fun F => F w) h
    have hrel2 : ∀ q q', τ' q * τ' q' = ι' (coc N q q') * τ' (q * q') := by
      intro q q'
      have hmem : τ q * τ q' * (ι (coc N q q') * τ (q * q'))⁻¹ ∈ M :=
        Subgroup.subset_normalClosure (Or.inr ⟨(q, q'), rfl⟩)
      rw [← QuotientGroup.eq_one_iff] at hmem
      exact mul_inv_eq_one.mp hmem
    have hone : τ' 1 = ι' (coc N 1 1) := by
      have h := hrel2 1 1
      rw [mul_one] at h
      exact mul_right_cancel h
    have hinv : ∀ q, ∃ a, (τ' q)⁻¹ = ι' a * τ' q⁻¹ := by
      intro q
      refine ⟨(coc N q⁻¹ q * coc N 1 1)⁻¹, ?_⟩
      have h := hrel2 q⁻¹ q
      rw [inv_mul_cancel, hone, ← map_mul ι'] at h
      rw [map_inv, eq_inv_mul_iff_mul_eq, ← h, mul_inv_cancel_right]
    have hconj : ∀ q a, τ' q * ι' a = ι' (MulAut.conjNormal (rp N q) a) * τ' q := by
      intro q a
      rw [← hrel1, inv_mul_cancel_right]
    -- normal form
    have hform : ∀ x : P, ∃ a q, QuotientGroup.mk' M x = ι' a * τ' q := by
      intro x
      have hι : ∀ b y, (∃ a q, y = ι' a * τ' q) → ∃ a q, ι' b * y = ι' a * τ' q := by
        rintro b _ ⟨a, q, rfl⟩
        exact ⟨b * a, q, by rw [map_mul, mul_assoc]⟩
      have hτ : ∀ q' y, (∃ a q, y = ι' a * τ' q) → ∃ a q, τ' q' * y = ι' a * τ' q := by
        rintro q' _ ⟨a, q, rfl⟩
        refine ⟨MulAut.conjNormal (rp N q') a * coc N q' q, q' * q, ?_⟩
        rw [← mul_assoc, hconj, mul_assoc, hrel2, map_mul, mul_assoc]
      have hτi : ∀ q' y, (∃ a q, y = ι' a * τ' q) → ∃ a q, (τ' q')⁻¹ * y = ι' a * τ' q := by
        intro q' y hy
        obtain ⟨b, hb⟩ := hinv q'
        rw [hb, mul_assoc]
        exact hι b _ (hτ q'⁻¹ y hy)
      have hgen : ∀ x : P, ∀ y, (∃ a q, y = ι' a * τ' q) →
          ∃ a q, QuotientGroup.mk' M x * y = ι' a * τ' q := by
        intro x
        induction x using Monoid.Coprod.induction_on with
        | inl a => exact fun y hy => hι a y hy
        | inr w =>
          induction w using FreeGroup.induction_on with
          | one => intro y hy; simpa using hy
          | of q => exact fun y hy => hτ q y hy
          | inv_of q _ =>
            intro y hy
            rw [map_inv, map_inv]
            exact hτi q y hy
          | mul a b ha hb =>
            intro y hy
            rw [map_mul, map_mul, mul_assoc]
            exact ha _ (hb _ hy)
        | mul a b ha hb =>
          intro y hy
          rw [map_mul, mul_assoc]
          exact ha _ (hb _ hy)
      have h1 : ∃ a q, (1 : P ⧸ M) = ι' a * τ' q :=
        ⟨(coc N 1 1)⁻¹, 1, by rw [hone, ← map_mul, inv_mul_cancel, map_one]⟩
      simpa using hgen x 1 h1
    -- conclusion
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    obtain ⟨a, q, haq⟩ := hform x
    have hxM : x * (ι a * τ q)⁻¹ ∈ M := by
      rw [← QuotientGroup.eq_one_iff]
      exact mul_inv_eq_one.mpr haq
    have hMker : M ≤ π.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ (⟨⟨q, i⟩, rfl⟩ | ⟨⟨q, q'⟩, rfl⟩)
      · rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp only [map_mul, map_inv, hπι, hπτ, MulAut.conjNormal_apply]
        group
      · rw [SetLike.mem_coe, MonoidHom.mem_ker]
        simp only [map_mul, map_inv, hπι, hπτ, coc]
        group
    have h2 : (a : L) * rp N q = 1 := by
      have := MonoidHom.mem_ker.mp (hMker hxM)
      rw [map_mul, map_inv, hx, one_mul, inv_eq_one, map_mul, hπι, hπτ] at this
      exact this
    have hq : q = 1 := by
      have h3 := congrArg (QuotientGroup.mk (s := N)) h2
      rw [QuotientGroup.mk_mul, mk_rp, (QuotientGroup.eq_one_iff _).mpr a.2, one_mul] at h3
      exact h3
    subst hq
    have hc : a * coc N 1 1 = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul]
      simp only [coc]
      rw [mul_one, mul_inv_cancel_right]
      exact h2
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' M x = 1
    rw [haq, hone, ← map_mul, hc, map_one]

end Extension

-- Coherence when the kernel of a homomorphism to a finite group is free.
theorem coh_of_free_ker {G C : Type*} [Group G] [Group C] [Finite C] (ρ : G →* C)
    [IsFreeGroup ρ.ker] : Coh G := by
  intro L hL
  have : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr hL
  let N : Subgroup L := (ρ.comp L.subtype).ker
  have hfin : Finite (L ⧸ N) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective (ρ.comp L.subtype))
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNfg : Group.FG N := inferInstance
  -- `N` is free
  let f : N →* ρ.ker :=
    ((L.subtype).comp N.subtype).codRestrict _ (fun x => x.2)
  have hf : Function.Injective f := by
    intro x y hxy
    have h := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext h)
  have : IsFreeGroup f.range := inferInstance
  have hNfree : IsFreeGroup N := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hf).symm
  have : Group.IsFinitelyPresented N := isFinitelyPresented_of_free
  exact isFinitelyPresented_of_finiteIndex N

-- Coherence passes to groups embedded in a coherent group.
theorem Coh.of_injective {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (h : Coh G') : Coh G := by
  intro Q hQ
  let e := Q.equivMapOfInjective f hf
  have := h _ ((isMulFG_congr e).mp hQ)
  exact Group.IsFinitelyPresented.equiv e.symm

end FreeByFinite

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.GroupCoherence
