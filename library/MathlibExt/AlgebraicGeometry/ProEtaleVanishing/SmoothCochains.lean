/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic

/-!
# Locally constant homogeneous cochains

Let a topological group `Γ` act on a space `Y`. For a subgroup `U` of `Γ` and a `Γ`-module `M`, the
`U`-cochains are the locally constant `U`-equivariant functions on powers of `Y` with values in `M`.
This file proves the lifting of cochains along surjections, the transfer from a subgroup of index
prime to `ℓ`, and the behaviour of the vanishing of degree two cohomology in extensions.
-/

@[expose] public section

open Topology

namespace MathlibExt.AlgebraicGeometry.ProEtaleVanishing

section Defs

variable (Γ : Type*) [Group Γ] [TopologicalSpace Γ] (M : Type*) [AddCommGroup M]
  [DistribMulAction Γ M]

-- Every element of the module is fixed by an open subgroup.
def IsSmooth : Prop := ∀ m : M, ∃ U : Subgroup Γ, IsOpen (U : Set Γ) ∧ ∀ u ∈ U, u • m = m

variable {Γ M} {X : Type*} [TopologicalSpace X] [MulAction Γ X]

-- Locally constant functions that are equivariant under a subgroup.
structure IsCochain (U : Subgroup Γ) (φ : X → M) : Prop where
  lc : IsLocallyConstant φ
  equiv : ∀ u ∈ U, ∀ x, φ (u • x) = u • φ x

-- The cocycle condition for functions of three variables.
def IsCocycleTwo {Y : Type*} (φ : Y × Y × Y → M) : Prop :=
  ∀ a b c d, φ (b, c, d) - φ (a, c, d) + φ (a, b, d) - φ (a, b, c) = 0

-- The function `ψ` of two variables has coboundary `φ`.
def IsPrimitive {Y : Type*} (ψ : Y × Y → M) (φ : Y × Y × Y → M) : Prop :=
  ∀ a b c, ψ (b, c) - ψ (a, c) + ψ (a, b) = φ (a, b, c)

end Defs

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : Type*} [AddCommGroup M] [DistribMulAction Γ M]
  {X : Type*} [TopologicalSpace X] [MulAction Γ X]

omit [MulAction Γ X] in
-- Acting by a continuous family on a locally constant family is locally constant.
theorem isLocallyConstant_smul (hM : IsSmooth Γ M) {ρ : X → Γ} (hρ : Continuous ρ) {m : X → M}
    (hm : IsLocallyConstant m) : IsLocallyConstant fun x ↦ ρ x • m x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨U, hU, hUm⟩ := hM (m x)
  have h1 : ∀ᶠ y in 𝓝 x, (ρ x)⁻¹ * ρ y ∈ U := by
    have hc : Continuous fun y ↦ (ρ x)⁻¹ * ρ y := continuous_const.mul hρ
    exact hc.continuousAt.eventually (hU.mem_nhds (by simp))
  filter_upwards [h1, (IsLocallyConstant.iff_eventually_eq m).1 hm x] with y hy hy'
  rw [hy']
  have h2 := hUm _ hy
  rw [mul_smul, inv_smul_eq_iff] at h2
  exact h2

namespace IsCochain

variable {U : Subgroup Γ} {φ ψ : X → M}

section Basic

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem add (hφ : IsCochain U φ) (hψ : IsCochain U ψ) : IsCochain U (fun x ↦ φ x + ψ x) :=
  ⟨hφ.lc.add hψ.lc, fun u hu x ↦ by rw [hφ.equiv u hu, hψ.equiv u hu, smul_add]⟩

theorem sub (hφ : IsCochain U φ) (hψ : IsCochain U ψ) : IsCochain U (fun x ↦ φ x - ψ x) :=
  ⟨hφ.lc.sub hψ.lc, fun u hu x ↦ by rw [hφ.equiv u hu, hψ.equiv u hu, smul_sub]⟩

theorem mono {V : Subgroup Γ} (hφ : IsCochain U φ) (h : V ≤ U) : IsCochain V φ :=
  ⟨hφ.lc, fun u hu ↦ hφ.equiv u (h hu)⟩

theorem comp {X' : Type*} [TopologicalSpace X'] [MulAction Γ X'] (hφ : IsCochain U φ)
    {f : X' → X} (hf : Continuous f) (hf' : ∀ (g : Γ) x, f (g • x) = g • f x) :
    IsCochain U (fun x ↦ φ (f x)) :=
  ⟨hφ.lc.comp_continuous hf, fun u hu x ↦ by rw [hf', hφ.equiv u hu]⟩

theorem map {N : Type*} [AddCommGroup N] [DistribMulAction Γ N] (hφ : IsCochain U φ) (p : M → N)
    (hp : ∀ u ∈ U, ∀ m, p (u • m) = u • p m) : IsCochain U (fun x ↦ p (φ x)) :=
  ⟨hφ.lc.comp p, fun u hu x ↦ by rw [hφ.equiv u hu, hp u hu]⟩

end Basic

-- **Lifting of cochains** along an equivariant map that hits all values.
theorem exists_lift [ContinuousSMul Γ X] {N : Type*} [AddCommGroup N] [DistribMulAction Γ N]
    (hM : IsSmooth Γ M) {ρ : X → Γ} (hρ : Continuous ρ) (hρU : ∀ x, ρ x ∈ U)
    (hρ' : ∀ u ∈ U, ∀ x, ρ (u • x) = u * ρ x) (p : M → N)
    (hp : ∀ u ∈ U, ∀ m, p (u • m) = u • p m) {χ : X → N} (hχ : IsCochain U χ)
    (hs : ∀ x, ∃ m, p m = χ x) : ∃ φ : X → M, IsCochain U φ ∧ ∀ x, p (φ x) = χ x := by
  classical
  let s : N → M := fun n ↦ if h : ∃ m, p m = n then h.choose else 0
  have hs' : ∀ x, p (s (χ x)) = χ x := fun x ↦ by
    simp only [s, dite_eq_left (hs x)]
    exact (hs x).choose_spec
  have hc : Continuous fun x ↦ (ρ x)⁻¹ • x := hρ.inv.smul continuous_id
  refine ⟨fun x ↦ ρ x • s (χ ((ρ x)⁻¹ • x)),
    ⟨isLocallyConstant_smul hM hρ ((hχ.lc.comp_continuous hc).comp s), fun u hu x ↦ ?_⟩,
    fun x ↦ ?_⟩
  · simp only [hρ' u hu, mul_inv_rev, mul_smul, inv_smul_smul]
  · rw [hp _ (hρU x), hs', hχ.equiv _ (inv_mem (hρU x)), smul_inv_smul]

end IsCochain

section Rho

variable {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y]

-- An equivariant continuous map to the group gives one to every open subgroup.
theorem exists_equivariant_subgroup {ρ : Y → Γ} (hρ : Continuous ρ)
    (hρ' : ∀ (g : Γ) y, ρ (g • y) = g * ρ y) (U : Subgroup Γ) (hU : IsOpen (U : Set Γ)) :
    ∃ ρ' : Y → Γ, Continuous ρ' ∧ (∀ y, ρ' y ∈ U) ∧ ∀ u ∈ U, ∀ y, ρ' (u • y) = u * ρ' y := by
  -- `t g` is a representative of the coset `U g`
  let t : Γ → Γ := fun g ↦ ((Quotient.out (QuotientGroup.mk (s := U) g⁻¹) : Γ))⁻¹
  have ht : ∀ g, g * (t g)⁻¹ ∈ U := fun g ↦ by
    have h := QuotientGroup.out_eq' (QuotientGroup.mk (s := U) g⁻¹)
    have h1 := QuotientGroup.eq.1 h.symm
    simpa [t] using h1
  have htU : ∀ u ∈ U, ∀ g, t (u * g) = t g := fun u hu g ↦ by
    have h : (QuotientGroup.mk (s := U) (u * g)⁻¹) = QuotientGroup.mk (s := U) g⁻¹ :=
      QuotientGroup.eq.2 (by simpa using hu)
    simp only [t, h]
  have htc : Continuous t := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq t).2 fun g ↦ ?_)
    have hc : Continuous fun y : Γ ↦ y * g⁻¹ := continuous_id.mul continuous_const
    have h : ∀ᶠ y in 𝓝 g, y * g⁻¹ ∈ U :=
      hc.continuousAt.eventually (hU.mem_nhds (by simp))
    filter_upwards [h] with y hy
    have h2 := htU _ hy g
    rwa [inv_mul_cancel_right] at h2
  refine ⟨fun y ↦ ρ y * (t (ρ y))⁻¹, hρ.mul (htc.comp hρ).inv, fun y ↦ ht _, fun u hu y ↦ ?_⟩
  simp only [hρ', htU u hu, mul_assoc]

end Rho

section Transfer

variable {Y : Type*} [TopologicalSpace Y] [MulAction Γ Y] [ContinuousConstSMul Γ Y]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
-- **Transfer.** A cocycle with a primitive over a subgroup of finite index prime to `ℓ` has a
-- primitive, if the module is killed by `ℓ`.
theorem exists_primitive_of_coprime {U : Subgroup Γ} [U.FiniteIndex] {ℓ : ℕ}
    (hℓ : Nat.Coprime U.index ℓ) (hM : ∀ m : M, ℓ • m = 0) {φ : Y × Y × Y → M}
    (hφ : IsCochain (⊤ : Subgroup Γ) φ)
    {ψ : Y × Y → M} (hψ : IsCochain U ψ) (hψφ : IsPrimitive ψ φ) :
    ∃ ψ' : Y × Y → M, IsCochain (⊤ : Subgroup Γ) ψ' ∧ IsPrimitive ψ' φ := by
  classical
  let _ : Fintype (Γ ⧸ U) := Fintype.ofFinite _
  let F : Y × Y → Γ → M := fun x g ↦ g • ψ (g⁻¹ • x)
  have hF : ∀ x (a b : Γ), QuotientGroup.leftRel U a b → F x a = F x b := fun x a b h ↦ by
    have h1 : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.1 h
    have h2 := hψ.equiv _ h1 (b⁻¹ • x)
    change a • ψ (a⁻¹ • x) = b • ψ (b⁻¹ • x)
    have h3 : (a⁻¹ * b) • b⁻¹ • x = a⁻¹ • x := by rw [mul_smul, smul_inv_smul]
    rw [h3] at h2
    rw [h2, mul_smul, smul_inv_smul]
  let Q : Y × Y → Γ ⧸ U → M := fun x ↦ Quotient.lift (F x) (hF x)
  have hQmk : ∀ x g, Q x (QuotientGroup.mk g) = g • ψ (g⁻¹ • x) := fun _ _ ↦ rfl
  let Ψ : Y × Y → M := fun x ↦ ∑ q, Q x q
  have hΨ : IsCochain (⊤ : Subgroup Γ) Ψ := by
    refine ⟨?_, fun g _ x ↦ ?_⟩
    · have h1 : ∀ q, IsLocallyConstant fun x ↦ Q x q := fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        have hc : Continuous fun x : Y × Y ↦ g⁻¹ • x := continuous_const_smul _
        exact (hψ.lc.comp_continuous hc).comp (g • ·)
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      have h2 : ∀ᶠ y in 𝓝 x, ∀ q, Q y q = Q x q :=
        Filter.eventually_all.2 fun q ↦ (IsLocallyConstant.iff_eventually_eq _).1 (h1 q) x
      filter_upwards [h2] with y hy
      exact Finset.sum_congr rfl fun q _ ↦ hy q
    · change ∑ q, Q (g • x) q = g • ∑ q, Q x q
      rw [Finset.smul_sum]
      refine (Fintype.sum_equiv (MulAction.toPerm g) (fun q ↦ g • Q x q)
        (fun q ↦ Q (g • x) q) fun q ↦ ?_).symm
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      change g • (a • ψ (a⁻¹ • x)) = (g * a) • ψ ((g * a)⁻¹ • g • x)
      rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul]
  have hΨφ : ∀ a b c, Ψ (b, c) - Ψ (a, c) + Ψ (a, b) = U.index • φ (a, b, c) := fun a b c ↦ by
    change ∑ q, Q (b, c) q - ∑ q, Q (a, c) q + ∑ q, Q (a, b) q = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have h1 : ∀ q : Γ ⧸ U, Q (b, c) q - Q (a, c) q + Q (a, b) q = φ (a, b, c) := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [hQmk, hQmk, hQmk, ← smul_sub, ← smul_add]
      have h2 := hψφ (g⁻¹ • a) (g⁻¹ • b) (g⁻¹ • c)
      have h3 : φ (g⁻¹ • a, g⁻¹ • b, g⁻¹ • c) = g⁻¹ • φ (a, b, c) :=
        hφ.equiv g⁻¹ trivial (a, b, c)
      rw [h3] at h2
      exact (congrArg (g • ·) h2).trans (smul_inv_smul g _)
    rw [Finset.sum_congr rfl fun q _ ↦ h1 q, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  -- divide by the index
  have hbez := Nat.gcd_eq_gcd_ab U.index ℓ
  rw [hℓ.gcd_eq_one] at hbez
  let r := Nat.gcdA U.index ℓ
  have hr : ∀ m : M, r • (U.index • m) = m := fun m ↦ by
    have h1 : (ℓ : ℤ) • m = 0 := by rw [natCast_zsmul, hM]
    have h2 : m = (((U.index : ℤ) * r) + (ℓ : ℤ) * Nat.gcdB U.index ℓ) • m := by
      rw [← hbez, Nat.cast_one, one_zsmul]
    rw [add_smul, mul_comm (ℓ : ℤ), mul_smul _ (ℓ : ℤ), h1, smul_zero, add_zero, mul_comm,
      mul_smul, natCast_zsmul] at h2
    exact h2.symm
  refine ⟨fun x ↦ r • Ψ x, hΨ.map (r • ·) fun u _ m ↦ (smul_comm _ _ _), fun a b c ↦ ?_⟩
  rw [← smul_sub, ← smul_add, hΨφ, hr]

end Transfer

section Modules

-- The action on a quotient by a stable subgroup.
abbrev quotientAction {Γ M : Type*} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]
    (S : AddSubgroup M) (hS : ∀ (g : Γ), ∀ m ∈ S, g • m ∈ S) : DistribMulAction Γ (M ⧸ S) where
  smul g := QuotientAddGroup.map S S (DistribSMul.toAddMonoidHom M g) (hS g)
  one_smul x := by
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (one_smul Γ m)
  mul_smul g h x := by
    obtain ⟨m, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact congrArg _ (mul_smul g h m)
  smul_zero g := map_zero (QuotientAddGroup.map S S (DistribSMul.toAddMonoidHom M g) (hS g))
  smul_add g := map_add (QuotientAddGroup.map S S (DistribSMul.toAddMonoidHom M g) (hS g))

-- The action on a stable subgroup.
abbrev subAction {Γ M : Type*} [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]
    (S : AddSubgroup M) (hS : ∀ (g : Γ), ∀ m ∈ S, g • m ∈ S) : DistribMulAction Γ S where
  smul g m := ⟨g • m.1, hS g _ m.2⟩
  one_smul m := Subtype.ext (one_smul Γ m.1)
  mul_smul g h m := Subtype.ext (mul_smul g h m.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g m n := Subtype.ext (smul_add g m.1 n.1)

end Modules

section Vanish

variable (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (Y : Type*) [TopologicalSpace Y] [MulAction Γ Y] (M : Type*) [AddCommGroup M]
  [DistribMulAction Γ M]

-- Every two-cocycle has a primitive.
def VanishTwo : Prop := ∀ φ : Y × Y × Y → M, IsCochain (⊤ : Subgroup Γ) φ → IsCocycleTwo φ →
  ∃ ψ : Y × Y → M, IsCochain (⊤ : Subgroup Γ) ψ ∧ IsPrimitive ψ φ

variable {Γ Y M}

-- **Extensions.**
theorem VanishTwo.extension [ContinuousSMul Γ Y] {ρ : Y → Γ} (hρ : Continuous ρ)
    (hρ' : ∀ (g : Γ) y, ρ (g • y) = g * ρ y) {M' N : Type*} [AddCommGroup M']
    [DistribMulAction Γ M'] [AddCommGroup N] [DistribMulAction Γ N] (hM' : IsSmooth Γ M')
    (hM : IsSmooth Γ M) (i : M' →+ M) (p : M →+ N) (hi : ∀ (g : Γ) m, i (g • m) = g • i m)
    (hp : ∀ (g : Γ) m, p (g • m) = g • p m) (hinj : Function.Injective i)
    (hsurj : Function.Surjective p) (hex : ∀ m, p m = 0 ↔ ∃ m', i m' = m)
    (h' : VanishTwo Γ Y M') (h'' : VanishTwo Γ Y N) : VanishTwo Γ Y M := by
  intro φ hφ hcoc
  obtain ⟨χ, hχ, hχφ⟩ := h'' (fun x ↦ p (φ x)) (hφ.map p fun u _ ↦ hp u) fun a b c d ↦ by
    rw [← map_sub, ← map_add, ← map_sub, hcoc, map_zero]
  obtain ⟨χ', hχ', hχ''⟩ := IsCochain.exists_lift (X := Y × Y) hM (ρ := fun x ↦ ρ x.1)
    (hρ.comp continuous_fst) (fun _ ↦ trivial) (fun u _ x ↦ hρ' u x.1) p (fun u _ ↦ hp u) hχ
    fun x ↦ hsurj _
  let δ : Y × Y × Y → M := fun x ↦ φ x - (χ' (x.2.1, x.2.2) - χ' (x.1, x.2.2) + χ' (x.1, x.2.1))
  have hδ : IsCochain (⊤ : Subgroup Γ) δ := hφ.sub (((hχ'.comp
    (f := fun x : Y × Y × Y ↦ (x.2.1, x.2.2)) (by fun_prop) fun _ _ ↦ rfl).sub (hχ'.comp
    (f := fun x : Y × Y × Y ↦ (x.1, x.2.2)) (by fun_prop) fun _ _ ↦ rfl)).add (hχ'.comp
    (f := fun x : Y × Y × Y ↦ (x.1, x.2.1)) (by fun_prop) fun _ _ ↦ rfl))
  have hδp : ∀ x, ∃ m', i m' = δ x := fun ⟨a, b, c⟩ ↦ (hex _).1 (by
    simp only [δ, map_sub, map_add, hχ'']
    rw [hχφ a b c, sub_self])
  obtain ⟨θ, hθ, hθδ⟩ := IsCochain.exists_lift (X := Y × Y × Y) hM' (ρ := fun x ↦ ρ x.1)
    (hρ.comp continuous_fst) (fun _ ↦ trivial) (fun u _ x ↦ hρ' u x.1) i (fun u _ ↦ hi u) hδ hδp
  obtain ⟨η, hη, hηθ⟩ := h' θ hθ fun a b c d ↦ hinj (by
    simp only [map_sub, map_add, map_zero, hθδ, δ]
    have := hcoc a b c d
    rw [← this]
    abel)
  refine ⟨fun x ↦ i (η x) + χ' x, (hη.map i fun u _ ↦ hi u).add hχ', fun a b c ↦ ?_⟩
  have h1 := congrArg i (hηθ a b c)
  simp only [map_sub, map_add, hθδ, δ] at h1
  rw [eq_sub_iff_add_eq] at h1
  rw [← h1]
  beta_reduce
  abel

end Vanish

end MathlibExt.AlgebraicGeometry.ProEtaleVanishing
