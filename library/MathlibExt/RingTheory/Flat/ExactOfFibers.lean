/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic

/-!
# Exactness of a complex of flat modules from its fibres

Let `E` be a cochain complex of flat modules over a Noetherian ring `A`, indexed by the natural
numbers, with `E 0 = 0`. If, for every prime ideal `p` of `A`, the complex `K ⊗ E` is exact in the
degrees `1, …, m` for some extension `K` of the residue field of `p`, then `J ⊗ E` is exact in the
same degrees for every `A`-module `J`. The modules `E i` need not be finitely generated.

## Main definitions

* `Module.Flat.ExactUpTo`: exactness of `J ⊗ E` in the degrees `1, …, m`.

## Main results

* `Module.Flat.exactUpTo_of_forall_residueField`: the statement above.
* `Module.Flat.exact_lTensor_of_forall_residueField`: the case of a complex
  `0 → M₁ → M₂ → M₃ → M₄`.
-/

public section

open TensorProduct

universe u v w

namespace Module.Flat

variable {A : Type u} [CommRing A] {E : ℕ → Type v} [∀ i, AddCommGroup (E i)]
  [∀ i, Module A (E i)] (d : ∀ i, E i →ₗ[A] E (i + 1)) (m : ℕ)

/-- For a sequence `d i : E i → E (i + 1)` of linear maps and a module `J`, the condition that the
sequence `J ⊗ E` is exact at `J ⊗ E 1, …, J ⊗ E m`. -/
@[expose] def ExactUpTo (J : Type w) [AddCommGroup J] [Module A J] : Prop :=
  ∀ i < m, Function.Exact ((d i).lTensor J) ((d (i + 1)).lTensor J)

variable {d m}

section Naturality

variable {J : Type*} [AddCommGroup J] [Module A J] {J' : Type*} [AddCommGroup J'] [Module A J']

private theorem rTensor_lTensor (g : J →ₗ[A] J') (i : ℕ) (x : J ⊗[A] E i) :
    g.rTensor (E (i + 1)) ((d i).lTensor J x) = (d i).lTensor J' (g.rTensor (E i) x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

private theorem lTensor_lTensor (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (i : ℕ) (x : J ⊗[A] E i) :
    (d (i + 1)).lTensor J ((d i).lTensor J x) = 0 := by
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hd, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

/-- Exactness of `J ⊗ E` passes to direct summands of `J`. -/
private theorem ExactUpTo.of_retract (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (h : ExactUpTo d m J)
    (f : J' →ₗ[A] J) (g : J →ₗ[A] J') (hfg : g ∘ₗ f = LinearMap.id) : ExactUpTo d m J' := by
  intro i hi x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h i hi (f.rTensor _ x)).mp (by
      rw [← rTensor_lTensor, hx, map_zero])
    refine ⟨g.rTensor _ y, ?_⟩
    rw [← rTensor_lTensor, hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hfg,
      LinearMap.rTensor_id, LinearMap.id_apply]
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd i y

end Naturality

variable [∀ i, Module.Flat A (E i)]

section Extension

variable {J₁ J₂ J₃ : Type*} [AddCommGroup J₁] [Module A J₁] [AddCommGroup J₂] [Module A J₂]
  [AddCommGroup J₃] [Module A J₃] {f : J₁ →ₗ[A] J₂} {g : J₂ →ₗ[A] J₃}

private theorem rTensor_injective (hf : Function.Injective f) (i : ℕ) :
    Function.Injective (f.rTensor (E i)) :=
  Module.Flat.rTensor_preserves_injective_linearMap f hf

omit [∀ i, Module.Flat A (E i)] in
private theorem exists_rTensor_eq (hg : Function.Surjective g) (hfg : Function.Exact f g) {i : ℕ}
    {x : J₂ ⊗[A] E i} (hx : g.rTensor _ x = 0) : ∃ y, f.rTensor (E i) y = x :=
  (_root_.rTensor_exact (E i) hfg hg x).mp hx

/-- For a complex `E` of flat modules and a short exact sequence `J₁ → J₂ → J₃`, exactness of
`J₁ ⊗ E` and `J₃ ⊗ E` gives exactness of `J₂ ⊗ E`. -/
private theorem ExactUpTo.extension (hd : ∀ i, d (i + 1) ∘ₗ d i = 0) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (h₁ : ExactUpTo d m J₁)
    (h₃ : ExactUpTo d m J₃) : ExactUpTo d m J₂ := by
  intro i hi x
  constructor
  · intro hx
    obtain ⟨y₃, hy₃⟩ := (h₃ i hi (g.rTensor _ x)).mp (by rw [← rTensor_lTensor, hx, map_zero])
    obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective (E i) hg y₃
    obtain ⟨x₁, hx₁⟩ := exists_rTensor_eq hg hfg (x := x - (d i).lTensor J₂ y) (by
      rw [map_sub, rTensor_lTensor, hy₃, sub_self])
    obtain ⟨y₁, rfl⟩ := (h₁ i hi x₁).mp (rTensor_injective hf (i + 2) (by
      rw [rTensor_lTensor, hx₁, map_sub, hx, lTensor_lTensor hd, sub_zero, map_zero]))
    refine ⟨y + f.rTensor _ y₁, ?_⟩
    rw [map_add, ← rTensor_lTensor, hx₁, add_sub_cancel]
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd i y

/-- For a complex `E` of flat modules with `E 0 = 0` and a short exact sequence `J₁ → J₂ → J₃`,
exactness of `J₂ ⊗ E` and `J₃ ⊗ E` gives exactness of `J₁ ⊗ E`. -/
private theorem ExactUpTo.left [Subsingleton (E 0)] (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (h₂ : ExactUpTo d m J₂) (h₃ : ExactUpTo d m J₃) : ExactUpTo d m J₁ := by
  intro i hi x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h₂ i hi (f.rTensor _ x)).mp (by rw [← rTensor_lTensor, hx, map_zero])
    have hy₃ : (d i).lTensor J₃ (g.rTensor _ y) = 0 := by
      rw [← rTensor_lTensor, hy, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
        hfg.linearMap_comp_eq_zero, LinearMap.rTensor_zero, LinearMap.zero_apply]
    obtain ⟨z, hz⟩ : ∃ z : J₂ ⊗[A] E i, (d i).lTensor J₂ z = 0 ∧ g.rTensor _ (y - z) = 0 := by
      cases i with
      | zero => exact ⟨0, map_zero _, by rw [Subsingleton.elim (y - 0) 0, map_zero]⟩
      | succ i =>
        obtain ⟨z₃, hz₃⟩ := (h₃ i (by omega) (g.rTensor _ y)).mp hy₃
        obtain ⟨z, rfl⟩ := LinearMap.rTensor_surjective (E i) hg z₃
        refine ⟨(d i).lTensor J₂ z, lTensor_lTensor hd i z, ?_⟩
        rw [map_sub, rTensor_lTensor, hz₃, sub_self]
    obtain ⟨y₁, hy₁⟩ := exists_rTensor_eq hg hfg hz.2
    refine ⟨y₁, rTensor_injective hf (i + 1) ?_⟩
    rw [rTensor_lTensor, hy₁, map_sub, hy, hz.1, sub_zero]
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd i y

end Extension

/-- `J ⊗ E` is exact if every finitely generated submodule of `J` is contained in a submodule `N`
such that `N ⊗ E` is exact. -/
private theorem ExactUpTo.of_directed {J : Type*} [AddCommGroup J] [Module A J]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (h : ∀ N₀ : Submodule A J, N₀.FG → ∃ N : Submodule A J, N₀ ≤ N ∧ ExactUpTo d m N) :
    ExactUpTo d m J := by
  intro i hi x
  constructor
  · intro hx
    obtain ⟨N₀, hN₀, x₀, hx₀⟩ := Submodule.exists_fg_le_eq_rTensor_subtype x
    obtain ⟨N, hN, hE⟩ := h N₀ hN₀
    have hx₁ : N.subtype.rTensor _ ((Submodule.inclusion hN).rTensor _ x₀) = x := by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, Submodule.subtype_comp_inclusion,
        ← hx₀]
    obtain ⟨y, hy⟩ := (hE i hi ((Submodule.inclusion hN).rTensor _ x₀)).mp
      (rTensor_injective N.injective_subtype (i + 2) (by
        rw [rTensor_lTensor, hx₁, hx, map_zero]))
    exact ⟨N.subtype.rTensor _ y, by rw [← rTensor_lTensor, hy, hx₁]⟩
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd i y

/-- For a complex `E` of flat modules over a Noetherian ring `A` with `E 0 = 0`, if `κ(p) ⊗ E` is
exact in the degrees `1, …, m` for the residue field `κ(p)` of every prime ideal `p` of `A`, then so
is `J ⊗ E` for every finitely generated module `J` killed by the ideal `I`. -/
private theorem exactUpTo_of_smul_eq_zero [IsNoetherianRing A] [Subsingleton (E 0)]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (h : ∀ p : PrimeSpectrum A, ExactUpTo d m p.asIdeal.ResidueField) (I : Ideal A) :
    ∀ (J : Type u) [AddCommGroup J] [Module A J] [Module.Finite A J],
      (∀ a ∈ I, ∀ x : J, a • x = 0) → ExactUpTo d m J := by
  induction I using WellFoundedGT.induction with
  | ind I ih =>
  intro J _ _ hJ
  induction hJ using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton N =>
    intro _ i _ x
    exact ⟨fun _ ↦ ⟨0, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    intro hN
    refine ExactUpTo.extension hd hf hg hfg (h₁ fun a ha x ↦ hf ?_) (h₃ fun a ha x ↦ ?_)
    · rw [map_smul, hN a ha, map_zero]
    · obtain ⟨y, rfl⟩ := hg x
      rw [← map_smul, hN a ha, map_zero]
  | quotient N p e =>
    intro hN
    have hIp : I ≤ p.asIdeal := by
      intro a ha
      have h1 := congrArg e (hN a ha (e.symm (Ideal.Quotient.mk _ 1)))
      rw [map_smul, e.apply_symm_apply, map_zero] at h1
      have h2 : a • (Ideal.Quotient.mk p.asIdeal 1) = Ideal.Quotient.mk p.asIdeal a := by
        rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul]
        simp
      rwa [h2, Ideal.Quotient.eq_zero_iff_mem] at h1
    obtain hlt | rfl := hIp.lt_or_eq
    · refine ih _ hlt N fun a ha x ↦ e.injective ?_
      rw [map_smul, map_zero]
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (e x)
      rw [← hy, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right _ _ ha
    · let K := p.asIdeal.ResidueField
      let L := LinearMap.range (Algebra.linearMap A K)
      -- a finitely generated submodule of `K ⧸ L` is killed by an ideal larger than `p`
      have hkill : ∀ N₀ : Submodule A (K ⧸ L), N₀.FG → ∃ b ∉ p.asIdeal, ∀ x ∈ N₀, b • x = 0 := by
        intro N₀ hN₀
        induction N₀, hN₀ using Submodule.fg_induction with
        | singleton x =>
          obtain ⟨k, rfl⟩ := L.mkQ_surjective x
          obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ p.asIdeal) k
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hb0 : algebraMap (A ⧸ p.asIdeal) K (Ideal.Quotient.mk _ b) ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
          refine ⟨b, fun h ↦ hb0 (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]), ?_⟩
          intro y hy
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          have h1 : b • (algebraMap (A ⧸ p.asIdeal) K (Ideal.Quotient.mk _ a) /
              algebraMap (A ⧸ p.asIdeal) K (Ideal.Quotient.mk _ b)) ∈ L := by
            refine ⟨a, ?_⟩
            rw [Algebra.smul_def, Algebra.linearMap_apply]
            exact (mul_div_cancel₀ _ hb0).symm
          rw [smul_comm, ← map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr h1,
            smul_zero]
        | sup N₁ N₂ _ _ h₁ h₂ =>
          obtain ⟨b₁, hb₁, h₁⟩ := h₁
          obtain ⟨b₂, hb₂, h₂⟩ := h₂
          refine ⟨b₁ * b₂, p.isPrime.mul_notMem hb₁ hb₂, fun x hx ↦ ?_⟩
          obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hx
          rw [smul_add, mul_smul, mul_smul, h₂ _ hx₂, smul_comm, h₁ _ hx₁, smul_zero, smul_zero,
            add_zero]
      have hp : ∀ a ∈ p.asIdeal, ∀ x : K, a • x = 0 := fun a ha x ↦ by
        rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.mpr ha, zero_mul]
      have hQ : ExactUpTo d m (K ⧸ L) := ExactUpTo.of_directed hd fun N₀ hN₀ ↦ by
        obtain ⟨b, hb, h0⟩ := hkill N₀ hN₀
        have : Module.Finite A N₀ := Module.Finite.iff_fg.mpr hN₀
        refine ⟨N₀, le_rfl, ih (p.asIdeal ⊔ Ideal.span {b}) ?_ N₀ fun a ha x ↦ ?_⟩
        · exact lt_of_le_of_ne le_sup_left fun h ↦ hb
            (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
        · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp ha
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha₂
          obtain ⟨k, hk⟩ := L.mkQ_surjective x
          refine Subtype.ext ?_
          rw [Submodule.coe_smul, add_smul, mul_smul, h0 _ x.2, smul_zero, add_zero, ← hk,
            ← map_smul, hp a₁ ha₁, map_zero, Submodule.coe_zero]
      let f : (A ⧸ p.asIdeal) →ₗ[A] K := (IsScalarTower.toAlgHom A (A ⧸ p.asIdeal) K).toLinearMap
      have hf : Function.Injective f := IsFractionRing.injective (A ⧸ p.asIdeal) K
      have hfg : Function.Exact f L.mkQ := by
        intro x
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨Ideal.Quotient.mk _ a, rfl⟩
        · rintro ⟨a, rfl⟩
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          exact ⟨a, rfl⟩
      exact (ExactUpTo.left hd hf L.mkQ_surjective hfg (h p) hQ).of_retract hd e.toLinearMap
        e.symm.toLinearMap (by ext; simp)

/-- Let `E` be a complex of flat modules over a Noetherian ring `A`, indexed by the natural numbers,
with `E 0 = 0`. Suppose that, for every prime ideal `p` of `A`, there is an extension `K` of the
residue field of `p` such that `K ⊗ E` is exact in the degrees `1, …, m`. Then `J ⊗ E` is exact in
the degrees `1, …, m` for every `A`-module `J`. -/
theorem exactUpTo_of_forall_residueField [IsNoetherianRing A] [Subsingleton (E 0)]
    (hd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (h : ∀ p : PrimeSpectrum A, ∃ (K : Type u) (_ : Field K) (_ : Algebra p.asIdeal.ResidueField K)
      (_ : Algebra A K) (_ : IsScalarTower A p.asIdeal.ResidueField K), ExactUpTo d m K)
    (J : Type u) [AddCommGroup J] [Module A J] : ExactUpTo d m J := by
  refine ExactUpTo.of_directed hd fun N₀ hN₀ ↦ ⟨N₀, le_rfl, ?_⟩
  have : Module.Finite A N₀ := Module.Finite.iff_fg.mpr hN₀
  refine exactUpTo_of_smul_eq_zero hd (fun p ↦ ?_) ⊥ N₀ fun a ha x ↦ by
    rw [(Submodule.mem_bot A).mp ha, zero_smul]
  obtain ⟨K, _, _, _, _, hK⟩ := h p
  obtain ⟨g, hg⟩ := (Algebra.linearMap p.asIdeal.ResidueField K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap p.asIdeal.ResidueField K).injective)
  exact hK.of_retract hd ((Algebra.linearMap p.asIdeal.ResidueField K).restrictScalars A)
    (g.restrictScalars A) (LinearMap.ext fun x ↦ LinearMap.congr_fun hg x)

section FourTerms

variable {M₁ M₂ M₃ M₄ : Type v} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
  [AddCommGroup M₄] [Module A M₁] [Module A M₂] [Module A M₃] [Module A M₄]
  (a : M₁ →ₗ[A] M₂) (b : M₂ →ₗ[A] M₃) (c : M₃ →ₗ[A] M₄)

variable (M₁ M₂ M₃ M₄) in
/-- The terms of the complex `0 → M₁ → M₂ → M₃ → M₄ → 0 → ⋯`. -/
private def terms : ℕ → Type v
  | 0 => PUnit
  | 1 => M₁
  | 2 => M₂
  | 3 => M₃
  | 4 => M₄
  | _ + 5 => PUnit

private instance instAddCommGroupTerms : ∀ i, AddCommGroup (terms M₁ M₂ M₃ M₄ i)
  | 0 => inferInstanceAs (AddCommGroup PUnit)
  | 1 => inferInstanceAs (AddCommGroup M₁)
  | 2 => inferInstanceAs (AddCommGroup M₂)
  | 3 => inferInstanceAs (AddCommGroup M₃)
  | 4 => inferInstanceAs (AddCommGroup M₄)
  | _ + 5 => inferInstanceAs (AddCommGroup PUnit)

private instance instModuleTerms : ∀ i, Module A (terms M₁ M₂ M₃ M₄ i)
  | 0 => inferInstanceAs (Module A PUnit)
  | 1 => inferInstanceAs (Module A M₁)
  | 2 => inferInstanceAs (Module A M₂)
  | 3 => inferInstanceAs (Module A M₃)
  | 4 => inferInstanceAs (Module A M₄)
  | _ + 5 => inferInstanceAs (Module A PUnit)

private instance instFlatTerms [Module.Flat A M₁] [Module.Flat A M₂] [Module.Flat A M₃]
    [Module.Flat A M₄] : ∀ i, Module.Flat A (terms M₁ M₂ M₃ M₄ i)
  | 0 => inferInstanceAs (Module.Flat A PUnit)
  | 1 => inferInstanceAs (Module.Flat A M₁)
  | 2 => inferInstanceAs (Module.Flat A M₂)
  | 3 => inferInstanceAs (Module.Flat A M₃)
  | 4 => inferInstanceAs (Module.Flat A M₄)
  | _ + 5 => inferInstanceAs (Module.Flat A PUnit)

private instance instSubsingletonTerms : Subsingleton (terms M₁ M₂ M₃ M₄ 0) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The differentials of the complex `0 → M₁ → M₂ → M₃ → M₄ → 0 → ⋯`. -/
private def differential : ∀ i, terms M₁ M₂ M₃ M₄ i →ₗ[A] terms M₁ M₂ M₃ M₄ (i + 1)
  | 0 => (0 : PUnit →ₗ[A] M₁)
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => (0 : M₄ →ₗ[A] PUnit)
  | _ + 5 => (0 : PUnit →ₗ[A] PUnit)

private theorem exactUpTo_differential_iff {J : Type*} [AddCommGroup J] [Module A J] :
    ExactUpTo (differential a b c) 3 J ↔ Function.Injective (a.lTensor J) ∧
      Function.Exact (a.lTensor J) (b.lTensor J) ∧ Function.Exact (b.lTensor J) (c.lTensor J) := by
  have h0 : Function.Exact ((0 : PUnit.{v + 1} →ₗ[A] M₁).lTensor J) (a.lTensor J) ↔
      Function.Injective (a.lTensor J) := by
    rw [LinearMap.lTensor_zero]
    exact LinearMap.exact_zero_iff_injective _ _
  constructor
  · intro h
    exact ⟨h0.mp (h 0 (by omega)), h 1 (by omega), h 2 (by omega)⟩
  · rintro ⟨h₁, h₂, h₃⟩ i hi
    interval_cases i
    exacts [h0.mpr h₁, h₂, h₃]

/-- Let `M₁ → M₂ → M₃ → M₄` be a complex of flat modules over a Noetherian ring `A`. Suppose that,
for every prime ideal `p` of `A`, there is an extension `K` of the residue field of `p` such that
`0 → K ⊗ M₁ → K ⊗ M₂ → K ⊗ M₃ → K ⊗ M₄` is exact. Then `0 → J ⊗ M₁ → J ⊗ M₂ → J ⊗ M₃ → J ⊗ M₄` is
exact for every `A`-module `J`. -/
theorem exact_lTensor_of_forall_residueField [IsNoetherianRing A] [Module.Flat A M₁]
    [Module.Flat A M₂] [Module.Flat A M₃] [Module.Flat A M₄] (hba : b ∘ₗ a = 0) (hcb : c ∘ₗ b = 0)
    (h : ∀ p : PrimeSpectrum A, ∃ (K : Type u) (_ : Field K) (_ : Algebra p.asIdeal.ResidueField K)
      (_ : Algebra A K) (_ : IsScalarTower A p.asIdeal.ResidueField K),
        Function.Injective (a.lTensor K) ∧ Function.Exact (a.lTensor K) (b.lTensor K) ∧
          Function.Exact (b.lTensor K) (c.lTensor K))
    (J : Type u) [AddCommGroup J] [Module A J] :
    Function.Injective (a.lTensor J) ∧ Function.Exact (a.lTensor J) (b.lTensor J) ∧
      Function.Exact (b.lTensor J) (c.lTensor J) := by
  rw [← exactUpTo_differential_iff a b c]
  refine exactUpTo_of_forall_residueField (fun i ↦ ?_) (fun p ↦ ?_) J
  · match i with
    | 0 => exact LinearMap.comp_zero _
    | 1 => exact hba
    | 2 => exact hcb
    | 3 => exact LinearMap.zero_comp _
    | 4 => exact LinearMap.zero_comp _
    | _ + 5 => exact LinearMap.zero_comp _
  · obtain ⟨K, i₁, i₂, i₃, i₄, hK⟩ := h p
    exact ⟨K, i₁, i₂, i₃, i₄, (exactUpTo_differential_iff a b c).mpr hK⟩

end FourTerms

end Module.Flat
