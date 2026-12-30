/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
import MathlibExt.LinearAlgebra.TensorProduct.Basic

/-!
# Flatness modulo powers of an ideal for quotients of polynomial rings

Let `J` be an ideal of a ring `A` and let `B` be an `A`-algebra that is flat modulo every power of
`J`. This file proves that certain quotients of a polynomial ring over `B` are flat and faithful
modulo every power of `J`. The quotients are by a pair of elements congruent modulo `J` to two
elements `z₁, z₂` of `B` with only trivial relations modulo `J`, the quotient of `B` by `(z₁, z₂)`
being flat and faithful for modules killed by `J`, and by one element for each variable `θ`, which
modulo `J` is `θ ^ p`, for some `p > 0`, up to an invertible change of variables.
-/

open LinearMap (lTensor_rTensor_comm)
open scoped TensorProduct

namespace DirectSummandAux.Internal

universe u

namespace EnvelopeFlat

section Devissage

variable {A : Type u} [CommRing A] (J : Ideal A)

/-- A property of modules that holds for modules killed by `J` and passes to extensions holds for
modules killed by a power of `J`. -/
private theorem devissage (P : ∀ (N : Type u) [AddCommGroup N] [Module A N], Prop)
    (h₁ : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) → P N)
    (h₂ : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] (N' : Submodule A N),
      (∀ r ∈ J ^ n, ∀ y : N, r • y = 0) → P N' → P (N ⧸ N') → P N)
    (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N]
    (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) : P N := by
  induction n generalizing N with
  | zero =>
    refine h₁ N fun r _ y => ?_
    have h := hN 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) (r • y)
    rwa [one_smul] at h
  | succ n ih =>
    refine h₂ (n + 1) N (J • (⊤ : Submodule A N)) hN ?_ ?_
    · refine ih _ fun r hr y => ?_
      obtain ⟨y, hy⟩ := y
      apply Subtype.ext
      change r • y = 0
      refine Submodule.smul_induction_on hy (fun s hs m _ => ?_) (fun a b ha hb => ?_)
      · rw [smul_smul]
        exact hN _ (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hs) m
      · rw [smul_add, ha, hb, add_zero]
    · refine h₁ _ fun r hr y => ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top

variable {J}

/-- Flatness modulo powers of `J` passes to direct sums. -/
private theorem flatModIdeal_finsupp {M : Type u} [AddCommGroup M] [Module A M]
    (hM : FlatModIdeal A J M) (κ : Type) : FlatModIdeal A J (κ →₀ M) := by
  classical
  intro n N₁ N₂ _ _ _ _ i hi hN
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply (TensorProduct.finsuppLeft A A M N₁ κ).injective
  rw [map_zero]
  ext k
  rw [TensorProduct.finsuppLeft_apply, Finsupp.zero_apply]
  apply hM n N₁ N₂ i hi hN
  rw [map_zero, lTensor_rTensor_comm, hx, map_zero]

/-- Flatness modulo powers of `J` passes along a map that becomes bijective after tensoring with
every module killed by a power of `J`. -/
private theorem flatModIdeal_of_bijective {M M' : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (h : FlatModIdeal A J M) (Φ : M →ₗ[A] M')
    (hΦ : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N],
      (∀ r ∈ J ^ n, ∀ y : N, r • y = 0) → Function.Bijective (Φ.rTensor N)) :
    FlatModIdeal A J M' := by
  intro n N₁ N₂ _ _ _ _ i hi hN
  have hN₁ : ∀ r ∈ J ^ n, ∀ y : N₁, r • y = 0 := fun r hr y =>
    hi (by rw [map_smul, hN r hr, map_zero])
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := (hΦ n N₁ hN₁).2 y
  have h0 : i.lTensor M x = 0 := by
    apply (hΦ n N₂ hN).1
    rw [map_zero, ← lTensor_rTensor_comm, hy]
  rw [h n N₁ N₂ i hi hN (h0.trans (map_zero _).symm), map_zero]

/-- A linear map that is bijective modulo `J` becomes bijective after tensoring with every module
killed by `J`. -/
private theorem bijective_of_mod {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] (Ψ : X →ₗ[A] Y) (hs : ∀ y, ∃ x, y - Ψ x ∈ J • (⊤ : Submodule A Y))
    (hi : ∀ x, Ψ x ∈ J • (⊤ : Submodule A Y) → x ∈ J • (⊤ : Submodule A X)) (N : Type u)
    [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) :
    Function.Bijective (Ψ.rTensor N) := by
  have kill : ∀ {M : Type u} [AddCommGroup M] [Module A M] (m : M),
      m ∈ J • (⊤ : Submodule A M) → ∀ y : N, m ⊗ₜ[A] y = 0 := by
    intro M _ _ m hm y
    refine Submodule.smul_induction_on hm (fun s hs m _ => ?_) (fun a b ha hb => ?_)
    · rw [TensorProduct.smul_tmul, hN s hs, TensorProduct.tmul_zero]
    · rw [TensorProduct.add_tmul, ha, hb, add_zero]
  constructor
  · have hle : J • (⊤ : Submodule A X) ≤ (J • (⊤ : Submodule A Y)).comap Ψ := by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    have hb : Function.Bijective (Submodule.mapQ _ _ Ψ hle) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro x hx
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hi x hx)
      · intro y
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        obtain ⟨x, hx⟩ := hs y
        refine ⟨Submodule.Quotient.mk x, ?_⟩
        rw [Submodule.mapQ_apply, Submodule.Quotient.eq, ← neg_sub, neg_mem_iff]
        exact hx
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h1 : (J • (⊤ : Submodule A X)).mkQ.rTensor N ξ = 0 := by
      apply ((LinearEquiv.ofBijective _ hb).rTensor N).injective
      rw [map_zero]
      have h2 : (Submodule.mapQ _ _ Ψ hle).rTensor N ((J • (⊤ : Submodule A X)).mkQ.rTensor N ξ) =
          (J • (⊤ : Submodule A Y)).mkQ.rTensor N (Ψ.rTensor N ξ) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
          ← LinearMap.rTensor_comp]
        rfl
      rw [hξ, map_zero] at h2
      exact h2
    obtain ⟨η, rfl⟩ := (rTensor_exact N (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) ξ).mp h1
    have h3 : (J • (⊤ : Submodule A X)).subtype.rTensor N = 0 :=
      TensorProduct.ext' fun m y => kill _ m.2 y
    rw [h3, LinearMap.zero_apply]
  · intro y
    induction y using TensorProduct.inductionOn with
    | tmul y n =>
      obtain ⟨x, hx⟩ := hs y
      refine ⟨x ⊗ₜ n, ?_⟩
      rw [LinearMap.rTensor_tmul, eq_comm, ← sub_eq_zero, ← TensorProduct.sub_tmul]
      exact kill _ hx n
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁
      obtain ⟨x₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, map_add _ _ _⟩

/-- A linear map to a module flat modulo powers of `J` that becomes bijective after tensoring with
modules killed by `J` does so for modules killed by a power of `J`. -/
private theorem bijective_devissage {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] (hY : FlatModIdeal A J Y) (Ψ : X →ₗ[A] Y)
    (h₁ : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Function.Bijective (Ψ.rTensor N)) (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N]
    (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) : Function.Bijective (Ψ.rTensor N) := by
  refine devissage J (fun N _ _ => Function.Bijective (Ψ.rTensor N)) h₁ ?_ n N hN
  intro n N _ _ N' hN h' h''
  have exX := lTensor_exact X (LinearMap.exact_subtype_mkQ N') N'.mkQ_surjective
  have exY := lTensor_exact Y (LinearMap.exact_subtype_mkQ N') N'.mkQ_surjective
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : N'.mkQ.lTensor X x = 0 :=
      h''.1 (by rw [← lTensor_rTensor_comm, hx, map_zero, map_zero])
    obtain ⟨x', rfl⟩ := (exX x).mp h0
    rw [← lTensor_rTensor_comm] at hx
    have h1 := hY n _ _ N'.subtype N'.injective_subtype hN (hx.trans (map_zero _).symm)
    rw [h'.1 (h1.trans (map_zero _).symm), map_zero]
  · intro y
    obtain ⟨x'', hx''⟩ := h''.2 (N'.mkQ.lTensor Y y)
    obtain ⟨x, rfl⟩ := LinearMap.lTensor_surjective X N'.mkQ_surjective x''
    rw [← lTensor_rTensor_comm] at hx''
    obtain ⟨y', hy'⟩ := (exY (y - Ψ.rTensor N x)).mp (by rw [map_sub, ← hx'', sub_self])
    obtain ⟨x', rfl⟩ := h'.2 y'
    refine ⟨x + N'.subtype.lTensor X x', ?_⟩
    rw [map_add, ← lTensor_rTensor_comm, hy', add_sub_cancel]

/-- The pair of commuting operators `ρ₁, ρ₂` has only trivial relations. -/
private def Syz {V : Type u} [AddCommGroup V] [Module A V] (ρ₁ ρ₂ : V →ₗ[A] V) : Prop :=
  ∀ a b : V, ρ₁ a + ρ₂ b = 0 → ∃ c, a = ρ₂ c ∧ b = -ρ₁ c

/-- The absence of nontrivial relations for modules killed by `J` implies it for modules killed by
a power of `J`. -/
private theorem syz_devissage {M : Type u} [AddCommGroup M] [Module A M]
    (hM : FlatModIdeal A J M) (ρ₁ ρ₂ : M →ₗ[A] M) (hρ : ρ₁ ∘ₗ ρ₂ = ρ₂ ∘ₗ ρ₁)
    (h₁ : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Syz (ρ₁.rTensor N) (ρ₂.rTensor N)) (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N]
    (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) : Syz (ρ₁.rTensor N) (ρ₂.rTensor N) := by
  refine devissage J (fun N _ _ => Syz (ρ₁.rTensor N) (ρ₂.rTensor N)) h₁ ?_ n N hN
  intro n N _ _ N' hN h' h'' a b hab
  have comm : ∀ x, ρ₁.rTensor N (ρ₂.rTensor N x) = ρ₂.rTensor N (ρ₁.rTensor N x) := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, hρ]
  have ex := lTensor_exact M (LinearMap.exact_subtype_mkQ N') N'.mkQ_surjective
  obtain ⟨c', hc₁, hc₂⟩ := h'' (N'.mkQ.lTensor M a) (N'.mkQ.lTensor M b)
    (by rw [← lTensor_rTensor_comm, ← lTensor_rTensor_comm, ← map_add, hab, map_zero])
  obtain ⟨c, rfl⟩ := LinearMap.lTensor_surjective M N'.mkQ_surjective c'
  rw [← lTensor_rTensor_comm] at hc₁ hc₂
  obtain ⟨a', ha'⟩ := (ex (a - ρ₂.rTensor N c)).mp (by rw [map_sub, hc₁, sub_self])
  obtain ⟨b', hb'⟩ := (ex (b + ρ₁.rTensor N c)).mp (by rw [map_add, hc₂, neg_add_cancel])
  have h0 : ρ₁.rTensor N' a' + ρ₂.rTensor N' b' = 0 := by
    apply hM n _ _ N'.subtype N'.injective_subtype hN
    rw [map_zero, map_add, lTensor_rTensor_comm, lTensor_rTensor_comm, ha', hb', map_sub, map_add,
      comm, ← hab]
    abel
  obtain ⟨c'', hc''₁, hc''₂⟩ := h' a' b' h0
  refine ⟨c + N'.subtype.lTensor M c'', ?_, ?_⟩
  · rw [map_add, ← lTensor_rTensor_comm, ← hc''₁, ha', add_sub_cancel]
  · have h2 : ρ₁.rTensor N' c'' = -b' := by rw [hc''₂, neg_neg]
    rw [map_add, ← lTensor_rTensor_comm, h2, map_neg, hb']
    abel

/-- After tensoring, the kernel of the projection to the cokernel of `(ρ₁, ρ₂)` is still the image
of `(ρ₁, ρ₂)`. -/
private theorem ker_rTensor_cokernel {M C : Type u} [AddCommGroup M] [Module A M] [AddCommGroup C]
    [Module A C] (ρ₁ ρ₂ : M →ₗ[A] M) (π : M →ₗ[A] C) (hπs : Function.Surjective π)
    (hπ : ∀ m, π m = 0 ↔ ∃ a b, m = ρ₁ a + ρ₂ b) (N : Type u) [AddCommGroup N] [Module A N]
    (x : M ⊗[A] N) :
    π.rTensor N x = 0 ↔ ∃ a b, x = ρ₁.rTensor N a + ρ₂.rTensor N b := by
  constructor
  · intro hx
    have hex : Function.Exact (ρ₁.coprod ρ₂) π := fun m => by
      rw [hπ]
      constructor
      · rintro ⟨a, b, rfl⟩
        exact ⟨(a, b), LinearMap.coprod_apply _ _ _⟩
      · rintro ⟨⟨a, b⟩, rfl⟩
        exact ⟨a, b, LinearMap.coprod_apply _ _ _⟩
    obtain ⟨y, rfl⟩ := (rTensor_exact N hex hπs x).mp hx
    clear hx
    induction y using TensorProduct.inductionOn with
    | tmul m n =>
      exact ⟨m.1 ⊗ₜ n, m.2 ⊗ₜ n, by
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.coprod_apply, TensorProduct.add_tmul]⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨a₁, b₁, h₁⟩ := h₁
      obtain ⟨a₂, b₂, h₂⟩ := h₂
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [map_add, h₁, h₂, map_add, map_add]
      abel
  · rintro ⟨a, b, rfl⟩
    have h₁ : π ∘ₗ ρ₁ = 0 := LinearMap.ext fun m => (hπ _).mpr ⟨m, 0, by simp⟩
    have h₂ : π ∘ₗ ρ₂ = 0 := LinearMap.ext fun m => (hπ _).mpr ⟨0, m, by simp⟩
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, h₁, h₂]
    simp

/-- Let `M` be flat modulo powers of `J`, and let the commuting pair `ρ₁, ρ₂` of endomorphisms of
`M` have only trivial relations on `M ⊗ N` for every `N` killed by a power of `J`. Then the cokernel
`C` of the pair, given by `π : M → C` onto with kernel `ρ₁ M + ρ₂ M`, is flat modulo powers of `J`.
-/
private theorem flatModIdeal_of_syz {M C : Type u} [AddCommGroup M] [Module A M] [AddCommGroup C]
    [Module A C] (hM : FlatModIdeal A J M) (ρ₁ ρ₂ : M →ₗ[A] M) (hρ : ρ₁ ∘ₗ ρ₂ = ρ₂ ∘ₗ ρ₁)
    (hs : ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N],
      (∀ r ∈ J ^ n, ∀ y : N, r • y = 0) → Syz (ρ₁.rTensor N) (ρ₂.rTensor N))
    (π : M →ₗ[A] C) (hπs : Function.Surjective π)
    (hπ : ∀ m, π m = 0 ↔ ∃ a b, m = ρ₁ a + ρ₂ b) : FlatModIdeal A J C := by
  intro n N₁ N₂ _ _ _ _ i hi hN
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective N₁ hπs y
  rw [lTensor_rTensor_comm, ker_rTensor_cokernel ρ₁ ρ₂ π hπs hπ] at hy
  obtain ⟨a, b, hab⟩ := hy
  have ex := lTensor_exact M (LinearMap.exact_map_mkQ_range i) (LinearMap.range i).mkQ_surjective
  have hQ : ∀ r ∈ J ^ n, ∀ y : N₂ ⧸ LinearMap.range i, r • y = 0 := by
    intro r hr y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, hN r hr, Submodule.Quotient.mk_zero]
  have comm : ∀ x, ρ₁.rTensor N₂ (ρ₂.rTensor N₂ x) = ρ₂.rTensor N₂ (ρ₁.rTensor N₂ x) := fun x => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, hρ]
  obtain ⟨c', hc₁, hc₂⟩ := hs n _ hQ ((LinearMap.range i).mkQ.lTensor M a)
    ((LinearMap.range i).mkQ.lTensor M b) (by
      rw [← lTensor_rTensor_comm, ← lTensor_rTensor_comm, ← map_add, ← hab]
      exact (ex _).mpr ⟨x, rfl⟩)
  obtain ⟨c, rfl⟩ := LinearMap.lTensor_surjective M (LinearMap.range i).mkQ_surjective c'
  rw [← lTensor_rTensor_comm] at hc₁ hc₂
  obtain ⟨a', ha'⟩ := (ex (a - ρ₂.rTensor N₂ c)).mp (by rw [map_sub, hc₁, sub_self])
  obtain ⟨b', hb'⟩ := (ex (b + ρ₁.rTensor N₂ c)).mp (by rw [map_add, hc₂, neg_add_cancel])
  have h0 : x = ρ₁.rTensor N₁ a' + ρ₂.rTensor N₁ b' := by
    apply hM n _ _ i hi hN
    rw [map_add, lTensor_rTensor_comm, lTensor_rTensor_comm, ha', hb', map_sub, map_add, comm, hab]
    abel
  exact (ker_rTensor_cokernel ρ₁ ρ₂ π hπs hπ N₁ x).mpr ⟨a', b', h0⟩

/-- The absence of nontrivial relations passes to direct sums. -/
private theorem Syz.finsupp {V : Type u} [AddCommGroup V] [Module A V] {ρ₁ ρ₂ : V →ₗ[A] V}
    (h : Syz ρ₁ ρ₂) (κ : Type*) (a b : κ →₀ V) (hab : ∀ k, ρ₁ (a k) + ρ₂ (b k) = 0) :
    ∃ c : κ →₀ V, ∀ k, a k = ρ₂ (c k) ∧ b k = -ρ₁ (c k) := by
  classical
  choose c hc using fun k => h (a k) (b k) (hab k)
  refine ⟨Finsupp.onFinset (a.support ∪ b.support)
    (fun k => if a k = 0 ∧ b k = 0 then 0 else c k) (fun k hk => ?_), fun k => ?_⟩
  · by_contra hk'
    rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hk'
    exact hk (ite_eq_left hk')
  · rw [Finsupp.onFinset_apply]
    split_ifs with hk
    · rw [hk.1, hk.2, map_zero, map_zero, neg_zero]
      exact ⟨rfl, rfl⟩
    · exact hc k

end Devissage

section Polynomial

open MvPolynomial

/-- The exponents all of whose entries are smaller than `p`. -/
private abbrev Red (S : Type) (p : ℕ) := {α : S →₀ ℕ // ∀ v, α v < p}

/-- Division of exponents by `p` with remainder. -/
private noncomputable def divMod (S : Type) {p : ℕ} (hp : 0 < p) :
    Red S p × (S →₀ ℕ) ≃ (S →₀ ℕ) where
  toFun x := p • x.2 + x.1.1
  invFun γ := ⟨⟨γ.mapRange (· % p) (Nat.zero_mod p), fun v => by
    rw [Finsupp.mapRange_apply]
    exact Nat.mod_lt _ hp⟩, γ.mapRange (· / p) (Nat.zero_div p)⟩
  left_inv := by
    rintro ⟨⟨α, hα⟩, β⟩
    refine Prod.ext (Subtype.ext (Finsupp.ext fun v => ?_)) (Finsupp.ext fun v => ?_)
    · simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (hα v)]
    · simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Nat.mul_add_div hp, Nat.div_eq_of_lt (hα v), add_zero]
  right_inv γ := Finsupp.ext fun v => by
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      Nat.div_add_mod]

/-- The linear map sending `f` in the summand `α` to `h f * θ ^ α`. -/
private noncomputable def combine (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (S : Type) (p : ℕ) (h : MvPolynomial S B →ₐ[B] MvPolynomial S B) :
    (Red S p →₀ MvPolynomial S B) →ₗ[A] MvPolynomial S B :=
  Finsupp.lsum ℕ fun α =>
    LinearMap.mulRight A (monomial α.1 (1 : B)) ∘ₗ (h.restrictScalars A).toLinearMap

private theorem combine_single (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (S : Type) (p : ℕ) (h : MvPolynomial S B →ₐ[B] MvPolynomial S B) (α : Red S p)
    (f : MvPolynomial S B) :
    combine A S p h (Finsupp.single α f) = h f * monomial α.1 1 := by
  rw [combine, Finsupp.lsum_single]
  rfl

/-- Up to an automorphism of the polynomial ring, `θ ↦ θ ^ p` makes the polynomial ring free over
itself on the monomials with exponents smaller than `p`. -/
private theorem combine_expand_bijective (R : Type u) [CommRing R] (S : Type) {p : ℕ} (hp : 0 < p)
    (τ : MvPolynomial S R ≃ₐ[R] MvPolynomial S R) :
    Function.Bijective (combine R S p ((expand p).comp τ.toAlgHom)) := by
  let e : (Σ _ : Red S p, S →₀ ℕ) ≃ (S →₀ ℕ) := (Equiv.sigmaEquivProd _ _).trans (divMod S hp)
  let E := (Finsupp.basis fun _ : Red S p => basisMonomials S R).equiv (basisMonomials S R) e
  have h₁ : combine R S p (expand p) = E.toLinearMap := by
    refine Module.Basis.ext (Finsupp.basis fun _ : Red S p => basisMonomials S R) fun x => ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Finsupp.coe_basis, coe_basisMonomials]
    dsimp only
    rw [combine_single, expand_monomial, monomial_mul_monomial, one_mul]
    rfl
  have h₂ : ⇑(combine R S p ((expand p).comp τ.toAlgHom)) =
      E ∘ Finsupp.mapRange.linearEquiv τ.toLinearEquiv := by
    funext x
    have h₃ : combine R S p ((expand p).comp τ.toAlgHom) =
        combine R S p (expand p) ∘ₗ (Finsupp.mapRange.linearEquiv τ.toLinearEquiv).toLinearMap := by
      refine Finsupp.lhom_ext fun α f => ?_
      rw [combine_single, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, combine_single]
      rfl
    rw [h₃, h₁]
    rfl
  rw [h₂]
  exact E.bijective.comp (LinearEquiv.bijective _)

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (J : Ideal A) (S : Type)

private theorem mem_smul_top_iff (f : MvPolynomial S B) :
    f ∈ J • (⊤ : Submodule A (MvPolynomial S B)) ↔
      map (Ideal.Quotient.mk (J.map (algebraMap A B))) f = 0 := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem,
    IsScalarTower.algebraMap_eq A B (MvPolynomial S B), ← Ideal.map_map, MvPolynomial.algebraMap_eq,
    mem_map_C_iff, MvPolynomial.ext_iff]
  refine forall_congr' fun m => ?_
  rw [coeff_map, show (0 : MvPolynomial S (B ⧸ J.map (algebraMap A B))).coeff m = 0 from rfl,
    Ideal.Quotient.eq_zero_iff_mem]

private theorem mem_smul_top_finsupp {M : Type u} [AddCommGroup M] [Module A M] (κ : Type)
    (x : κ →₀ M) (h : ∀ k, x k ∈ J • (⊤ : Submodule A M)) :
    x ∈ J • (⊤ : Submodule A (κ →₀ M)) := by
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 := Submodule.mem_map_of_mem (f := Finsupp.lsingle (R := A) k) (h k)
  rw [Submodule.map_smul''] at h1
  exact Submodule.smul_mono le_rfl le_top h1

variable {J S}

private theorem map_combine {p : ℕ} (t : S → MvPolynomial S B)
    (τ : MvPolynomial S (B ⧸ J.map (algebraMap A B)) ≃ₐ[B ⧸ J.map (algebraMap A B)]
      MvPolynomial S (B ⧸ J.map (algebraMap A B)))
    (ht : ∀ v, map (Ideal.Quotient.mk (J.map (algebraMap A B))) (t v) = expand p (τ (X v)))
    (x : Red S p →₀ MvPolynomial S B) :
    map (Ideal.Quotient.mk (J.map (algebraMap A B))) (combine A S p (aeval t) x) =
      combine (B ⧸ J.map (algebraMap A B)) S p ((expand p).comp τ.toAlgHom)
        (x.mapRange (map (Ideal.Quotient.mk (J.map (algebraMap A B)))) (map_zero _)) := by
  have hring : (map (Ideal.Quotient.mk (J.map (algebraMap A B)))).comp
      (aeval t : MvPolynomial S B →ₐ[B] MvPolynomial S B).toRingHom =
      ((expand p).comp τ.toAlgHom).toRingHom.comp
        (map (Ideal.Quotient.mk (J.map (algebraMap A B)))) := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) (fun v => ?_)
    · change map _ (aeval t (C b)) = expand p (τ (map _ (C b)))
      rw [aeval_C, MvPolynomial.algebraMap_eq, map_C, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, MvPolynomial.algebraMap_eq, expand_C]
    · change map _ (aeval t (X v)) = expand p (τ (map _ (X v)))
      rw [aeval_X, map_X, ht]
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Finsupp.mapRange_add (map_add _), map_add]
  | single α f =>
    rw [combine_single, Finsupp.mapRange_single, combine_single, map_mul, map_monomial, map_one]
    exact congrArg (· * _) (RingHom.congr_fun hring f)

private theorem flatModIdeal_mvPolynomial (hB : FlatModIdeal A J B) :
    FlatModIdeal A J (MvPolynomial S B) :=
  flatModIdeal_of_bijective (flatModIdeal_finsupp hB (S →₀ ℕ))
    ((basisMonomials S B).repr.symm.restrictScalars A).toLinearMap
    fun _ N _ _ _ => (((basisMonomials S B).repr.symm.restrictScalars A).rTensor N).bijective

/-- If the elements `t v` are modulo `J` the images of the variables under an automorphism followed
by `θ ↦ θ ^ p`, then modulo powers of `J` the polynomial ring is free over the polynomials in the
`t v`, on the monomials with exponents smaller than `p`. -/
private theorem combine_tensor_bijective (hB : FlatModIdeal A J B) {p : ℕ} (hp : 0 < p)
    (t : S → MvPolynomial S B)
    (τ : MvPolynomial S (B ⧸ J.map (algebraMap A B)) ≃ₐ[B ⧸ J.map (algebraMap A B)]
      MvPolynomial S (B ⧸ J.map (algebraMap A B)))
    (ht : ∀ v, map (Ideal.Quotient.mk (J.map (algebraMap A B))) (t v) = expand p (τ (X v)))
    (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) :
    Function.Bijective ((combine A S p (aeval t)).rTensor N) := by
  have hb := combine_expand_bijective (B ⧸ J.map (algebraMap A B)) S hp τ
  refine bijective_devissage (flatModIdeal_mvPolynomial hB) _
    (fun N _ _ hN => bijective_of_mod _ (fun y => ?_) (fun x hx => ?_) N hN) n N hN
  · obtain ⟨x', hx'⟩ := hb.2 (map (Ideal.Quotient.mk (J.map (algebraMap A B))) y)
    obtain ⟨x, rfl⟩ := Finsupp.mapRange_surjective
      (map (Ideal.Quotient.mk (J.map (algebraMap A B)))) (map_zero _)
      (map_surjective _ Ideal.Quotient.mk_surjective) x'
    refine ⟨x, ?_⟩
    rw [mem_smul_top_iff, map_sub, map_combine t τ ht, hx', sub_self]
  · rw [mem_smul_top_iff, map_combine t τ ht] at hx
    have h1 := hb.1 (hx.trans (map_zero _).symm)
    refine mem_smul_top_finsupp J _ x fun k => (mem_smul_top_iff J S _).mpr ?_
    have h2 := DFunLike.congr_fun h1 k
    rwa [Finsupp.mapRange_apply] at h2

/-- The map from the free `B`-module on the monomials with exponents smaller than `p` to the
quotient of the polynomial ring by the elements `t v`. -/
private noncomputable def toQuot (A : Type u) {B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {S : Type} (p : ℕ) (t : S → MvPolynomial S B) :
    (Red S p →₀ B) →ₗ[A] MvPolynomial S B ⧸ Ideal.span (Set.range t) :=
  (Ideal.Quotient.mkₐ A (Ideal.span (Set.range t))).toLinearMap ∘ₗ combine A S p (aeval t) ∘ₗ
    Finsupp.mapRange.linearMap ((Algebra.ofId B (MvPolynomial S B)).restrictScalars A).toLinearMap

/-- Under the same hypothesis, modulo powers of `J` the quotient by the elements `t v` is free over
`B` on the monomials with exponents smaller than `p`. -/
private theorem toQuot_tensor_bijective (hB : FlatModIdeal A J B) {p : ℕ} (hp : 0 < p)
    (t : S → MvPolynomial S B)
    (τ : MvPolynomial S (B ⧸ J.map (algebraMap A B)) ≃ₐ[B ⧸ J.map (algebraMap A B)]
      MvPolynomial S (B ⧸ J.map (algebraMap A B)))
    (ht : ∀ v, map (Ideal.Quotient.mk (J.map (algebraMap A B))) (t v) = expand p (τ (X v)))
    (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J ^ n, ∀ y : N, r • y = 0) :
    Function.Bijective ((toQuot A p t).rTensor N) := by
  set I := Ideal.span (Set.range t) with hI
  let Ψ := combine A S p (aeval t)
  let π := (Ideal.Quotient.mkₐ A I).toLinearMap
  let j : (Red S p →₀ B) →ₗ[A] (Red S p →₀ MvPolynomial S B) := Finsupp.mapRange.linearMap
    ((Algebra.ofId B (MvPolynomial S B)).restrictScalars A).toLinearMap
  let ε : (Red S p →₀ MvPolynomial S B) →ₗ[A] (Red S p →₀ B) := Finsupp.mapRange.linearMap
    ((aeval fun _ => (0 : B) : MvPolynomial S B →ₐ[B] B).restrictScalars A).toLinearMap
  have hεj : ε ∘ₗ j = LinearMap.id := by
    refine Finsupp.lhom_ext fun α b => ?_
    simp only [LinearMap.comp_apply, ε, j, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, LinearMap.id_apply]
    exact congrArg (Finsupp.single α) (aeval_C _ b)
  have hπ : π ∘ₗ Ψ ∘ₗ j ∘ₗ ε = π ∘ₗ Ψ := by
    have halg : (Ideal.Quotient.mkₐ B I).comp ((aeval t).comp ((Algebra.ofId B
        (MvPolynomial S B)).comp (aeval fun _ => (0 : B)))) =
        (Ideal.Quotient.mkₐ B I).comp (aeval t) := by
      refine MvPolynomial.algHom_ext fun v => ?_
      simp only [AlgHom.comp_apply, aeval_X, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr
        (show t v ∈ I from Ideal.subset_span (Set.mem_range_self v))).symm
    refine Finsupp.lhom_ext fun α f => ?_
    simp only [LinearMap.comp_apply, ε, j, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, Ψ, combine_single]
    change Ideal.Quotient.mk I (_ * _) = Ideal.Quotient.mk I (_ * _)
    rw [map_mul, map_mul]
    exact congrArg (· * _) (DFunLike.congr_fun halg f)
  have hΨ := combine_tensor_bijective hB hp t τ ht n N hN
  have hπs : Function.Surjective π := Ideal.Quotient.mk_surjective
  constructor
  · let κ := (ε.rTensor N) ∘ₗ (LinearEquiv.ofBijective _ hΨ).symm.toLinearMap
    have hκ : ∀ i ∈ I, ∀ (f : MvPolynomial S B) (y : N), κ ((f * i) ⊗ₜ y) = 0 := by
      intro i hi
      induction hi using Submodule.span_induction with
      | mem i hi =>
        obtain ⟨v, rfl⟩ := hi
        intro f y
        let μ : (Red S p →₀ MvPolynomial S B) →ₗ[A] (Red S p →₀ MvPolynomial S B) :=
          Finsupp.mapRange.linearMap (LinearMap.mulLeft A (X v))
        have h₁ : Ψ ∘ₗ μ = LinearMap.mulLeft A (t v) ∘ₗ Ψ := by
          refine Finsupp.lhom_ext fun α g => ?_
          simp only [LinearMap.comp_apply, μ, Finsupp.mapRange.linearMap_apply,
            Finsupp.mapRange_single, Ψ, combine_single, LinearMap.mulLeft_apply, map_mul, aeval_X,
            mul_assoc]
        have h₂ : ε ∘ₗ μ = 0 := by
          refine Finsupp.lhom_ext fun α g => ?_
          simp only [LinearMap.comp_apply, μ, ε, Finsupp.mapRange.linearMap_apply,
            Finsupp.mapRange_single, LinearMap.mulLeft_apply, LinearMap.zero_apply]
          change Finsupp.single α (aeval (fun _ => (0 : B)) (X v * g)) = 0
          rw [map_mul, aeval_X, zero_mul, Finsupp.single_zero]
        obtain ⟨ξ, hξ⟩ := hΨ.2 (f ⊗ₜ y)
        have h₃ : (f * t v) ⊗ₜ[A] y = Ψ.rTensor N (μ.rTensor N ξ) := by
          rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h₁, LinearMap.rTensor_comp,
            LinearMap.comp_apply, hξ, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_comm]
        rw [h₃]
        change ε.rTensor N ((LinearEquiv.ofBijective _ hΨ).symm
          ((LinearEquiv.ofBijective _ hΨ) (μ.rTensor N ξ))) = 0
        rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, h₂,
          LinearMap.rTensor_zero, LinearMap.zero_apply]
      | zero =>
        intro f y
        rw [mul_zero, TensorProduct.zero_tmul, map_zero]
      | add i₁ i₂ _ _ h₁ h₂ =>
        intro f y
        rw [mul_add, TensorProduct.add_tmul, map_add, h₁, h₂, add_zero]
      | smul g i _ h =>
        intro f y
        rw [smul_eq_mul, ← mul_assoc]
        exact h _ y
    rw [injective_iff_map_eq_zero]
    intro m hm
    have h₁ : π.rTensor N (Ψ.rTensor N (j.rTensor N m)) = 0 := by
      rw [toQuot, LinearMap.rTensor_comp, LinearMap.rTensor_comp] at hm
      exact hm
    have hex : Function.Exact (I.restrictScalars A).subtype π := fun f => by
      change Ideal.Quotient.mk I f = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
    obtain ⟨w, hw⟩ := (rTensor_exact N hex hπs _).mp h₁
    have h₂ : κ (Ψ.rTensor N (j.rTensor N m)) = m := by
      change ε.rTensor N ((LinearEquiv.ofBijective _ hΨ).symm
        ((LinearEquiv.ofBijective _ hΨ) (j.rTensor N m))) = m
      rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hεj,
        LinearMap.rTensor_id, LinearMap.id_apply]
    have h₃ : κ ∘ₗ (I.restrictScalars A).subtype.rTensor N = 0 :=
      TensorProduct.ext' fun i y => by
        have h := hκ i.1 i.2 1 y
        rw [one_mul] at h
        exact h
    rw [← h₂, ← hw, ← LinearMap.comp_apply, h₃, LinearMap.zero_apply]
  · intro y
    obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective N hπs y
    obtain ⟨ξ, rfl⟩ := hΨ.2 x
    refine ⟨ε.rTensor N ξ, ?_⟩
    have h : toQuot A p t ∘ₗ ε = π ∘ₗ Ψ := by
      rw [← hπ]
      rfl
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, h]

end Polynomial

section Assembly

open MvPolynomial

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {J : Ideal A}

/-- A linear map with values in `J • ⊤` vanishes after tensoring with a module killed by `J`. -/
private theorem rTensor_eq_zero {X Y : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] (D : X →ₗ[A] Y) (hD : ∀ x, D x ∈ J • (⊤ : Submodule A Y)) (N : Type u)
    [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) : D.rTensor N = 0 :=
  TensorProduct.ext' fun x y => by
    rw [LinearMap.rTensor_tmul, LinearMap.zero_apply]
    refine Submodule.smul_induction_on (hD x) (fun s hs m _ => ?_) (fun a b ha hb => ?_)
    · rw [TensorProduct.smul_tmul, hN s hs, TensorProduct.tmul_zero]
    · rw [TensorProduct.add_tmul, ha, hb, add_zero]

/-- The absence of nontrivial relations on `M ⊗ N` passes to `(κ →₀ M) ⊗ N`. -/
private theorem syz_finsupp_tensor {M : Type u} [AddCommGroup M] [Module A M] (κ : Type)
    (ρ₁ ρ₂ : M →ₗ[A] M) (N : Type u) [AddCommGroup N] [Module A N]
    (h : Syz (ρ₁.rTensor N) (ρ₂.rTensor N)) :
    Syz ((Finsupp.mapRange.linearMap ρ₁ : (κ →₀ M) →ₗ[A] (κ →₀ M)).rTensor N)
      ((Finsupp.mapRange.linearMap ρ₂ : (κ →₀ M) →ₗ[A] (κ →₀ M)).rTensor N) := by
  classical
  intro a b hab
  let E := TensorProduct.finsuppLeft A A M N κ
  have hE : ∀ (ρ : M →ₗ[A] M) (x : (κ →₀ M) ⊗[A] N) (k : κ),
      E ((Finsupp.mapRange.linearMap ρ : (κ →₀ M) →ₗ[A] (κ →₀ M)).rTensor N x) k =
        ρ.rTensor N (E x k) := by
    intro ρ x k
    rw [TensorProduct.finsuppLeft_apply, TensorProduct.finsuppLeft_apply, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp]
    rfl
  obtain ⟨c, hc⟩ := h.finsupp κ (E a) (E b) (fun k => by
    rw [← hE, ← hE, ← Finsupp.add_apply, ← map_add, hab, map_zero, Finsupp.zero_apply])
  refine ⟨E.symm c, E.injective (Finsupp.ext fun k => ?_), E.injective (Finsupp.ext fun k => ?_)⟩
  · rw [hE, LinearEquiv.apply_symm_apply]
    exact (hc k).1
  · rw [map_neg, Finsupp.neg_apply, hE, LinearEquiv.apply_symm_apply]
    exact (hc k).2

/-- If `r - z` lies in `J` times the polynomial ring, then multiplication by `r` on the quotient by
the elements `t v` is, after tensoring with a module killed by `J`, multiplication by `z` on the
coefficients. -/
private theorem mulLeft_toQuot {S : Type} (p : ℕ) (t : S → MvPolynomial S B) (z : B)
    (r : MvPolynomial S B) (hr : r - C z ∈ J • (⊤ : Submodule A (MvPolynomial S B))) (N : Type u)
    [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) (m : (Red S p →₀ B) ⊗[A] N) :
    (LinearMap.mulLeft A (Ideal.Quotient.mk (Ideal.span (Set.range t)) r)).rTensor N
        ((toQuot A p t).rTensor N m) =
      (toQuot A p t).rTensor N ((Finsupp.mapRange.linearMap (LinearMap.mulLeft A z) :
        (Red S p →₀ B) →ₗ[A] (Red S p →₀ B)).rTensor N m) := by
  set I := Ideal.span (Set.range t)
  have hs : ∀ (α : Red S p) (b : B), toQuot A p t (Finsupp.single α b) =
      Ideal.Quotient.mk I (C b * monomial α.1 1) := by
    intro α b
    simp only [toQuot, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
      Finsupp.mapRange_single, combine_single]
    change Ideal.Quotient.mk I (aeval t (C b) * _) = _
    rw [aeval_C, MvPolynomial.algebraMap_eq]
  let D : (Red S p →₀ B) →ₗ[A] MvPolynomial S B ⧸ I :=
    LinearMap.mulLeft A (Ideal.Quotient.mk I r) ∘ₗ toQuot A p t -
      toQuot A p t ∘ₗ Finsupp.mapRange.linearMap (LinearMap.mulLeft A z)
  have hD : ∀ x, D x ∈ J • (⊤ : Submodule A (MvPolynomial S B ⧸ I)) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | single α b =>
      have h := Submodule.smul_top_le_comap_smul_top J ((Ideal.Quotient.mkₐ A I).toLinearMap ∘ₗ
        LinearMap.mulRight A (C b * monomial α.1 (1 : B))) hr
      have e : D (Finsupp.single α b) = ((Ideal.Quotient.mkₐ A I).toLinearMap ∘ₗ
          LinearMap.mulRight A (C b * monomial α.1 (1 : B))) (r - C z) := by
        simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply,
          Finsupp.mapRange_single, LinearMap.mulLeft_apply, hs]
        change _ = Ideal.Quotient.mk I ((r - C z) * (C b * monomial α.1 1))
        rw [← map_mul, ← map_sub, C_mul]
        congr 1
        ring
      rw [e]
      exact h
  have h0 := LinearMap.congr_fun (rTensor_eq_zero D hD N hN) m
  rw [LinearMap.zero_apply, LinearMap.rTensor_sub, LinearMap.sub_apply, sub_eq_zero,
    LinearMap.rTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
    LinearMap.comp_apply] at h0
  exact h0

/-- Let `B` be an `A`-algebra flat modulo powers of an ideal `J`, and let `z₁, z₂ ∈ B` have only
trivial relations on `B ⊗ N` for every `N` killed by `J`. Let `r₁, r₂` be polynomials over `B`
congruent to `z₁, z₂` modulo `J`, and let `t v`, one for each variable, be polynomials that modulo
`J` are the images of the variables under an automorphism followed by `θ ↦ θ ^ p`. Then the
quotient of the polynomial ring by all these elements is flat modulo powers of `J`. It is faithful
modulo powers of `J` if `B ⧸ (z₁, z₂)` is so modulo `J`. -/
private theorem flat_and_faithful_quotient (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    (J : Ideal A) (hB : FlatModIdeal A J B) (z₁ z₂ : B)
    (hsyz : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      ∀ a b : B ⊗[A] N, (LinearMap.mulLeft A z₁).rTensor N a +
        (LinearMap.mulLeft A z₂).rTensor N b = 0 →
          ∃ c, a = (LinearMap.mulLeft A z₂).rTensor N c ∧
            b = -(LinearMap.mulLeft A z₁).rTensor N c)
    (hfaith : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      (∀ x : B ⊗[A] N, ∃ a b, x = (LinearMap.mulLeft A z₁).rTensor N a +
        (LinearMap.mulLeft A z₂).rTensor N b) → Subsingleton N)
    (S : Type) {p : ℕ} (hp : 0 < p) (t : S → MvPolynomial S B)
    (τ : MvPolynomial S (B ⧸ J.map (algebraMap A B)) ≃ₐ[B ⧸ J.map (algebraMap A B)]
      MvPolynomial S (B ⧸ J.map (algebraMap A B)))
    (ht : ∀ v, map (Ideal.Quotient.mk (J.map (algebraMap A B))) (t v) = expand p (τ (X v)))
    (r₁ r₂ : MvPolynomial S B)
    (hr₁ : r₁ - C z₁ ∈ J • (⊤ : Submodule A (MvPolynomial S B)))
    (hr₂ : r₂ - C z₂ ∈ J • (⊤ : Submodule A (MvPolynomial S B)))
    (K : Ideal (MvPolynomial S B))
    (hK : K = Ideal.span {r₁, r₂} ⊔ Ideal.span (Set.range t)) :
    FlatModIdeal A J (MvPolynomial S B ⧸ K) ∧ FaithfulModIdeal A J (MvPolynomial S B ⧸ K) := by
  set I := Ideal.span (Set.range t) with hI
  have hIK : I ≤ K := hK ▸ le_sup_right
  let ρ : MvPolynomial S B → ((MvPolynomial S B ⧸ I) →ₗ[A] (MvPolynomial S B ⧸ I)) :=
    fun r => LinearMap.mulLeft A (Ideal.Quotient.mk I r)
  have hΦ := fun (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] =>
    toQuot_tensor_bijective (J := J) hB hp t τ ht n N
  have hE : FlatModIdeal A J (MvPolynomial S B ⧸ I) :=
    flatModIdeal_of_bijective (flatModIdeal_finsupp hB (Red S p)) (toQuot A p t) hΦ
  have hΦ₁ : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Function.Bijective ((toQuot A p t).rTensor N) := fun N _ _ hN =>
    hΦ 1 N (by rw [pow_one]; exact hN)
  have hcomm : ρ r₁ ∘ₗ ρ r₂ = ρ r₂ ∘ₗ ρ r₁ := LinearMap.ext fun x => by
    simp only [ρ, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    ring
  have hs₁ : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Syz ((ρ r₁).rTensor N) ((ρ r₂).rTensor N) := by
    intro N _ _ hN a b hab
    obtain ⟨m₁, rfl⟩ := (hΦ₁ N hN).2 a
    obtain ⟨m₂, rfl⟩ := (hΦ₁ N hN).2 b
    rw [mulLeft_toQuot p t z₁ r₁ hr₁ N hN, mulLeft_toQuot p t z₂ r₂ hr₂ N hN, ← map_add] at hab
    obtain ⟨c, hc₁, hc₂⟩ := syz_finsupp_tensor (Red S p) (LinearMap.mulLeft A z₁)
      (LinearMap.mulLeft A z₂) N (hsyz N hN) m₁ m₂ ((hΦ₁ N hN).1 (hab.trans (map_zero _).symm))
    refine ⟨(toQuot A p t).rTensor N c, ?_, ?_⟩
    · rw [mulLeft_toQuot p t z₂ r₂ hr₂ N hN, hc₁]
    · rw [mulLeft_toQuot p t z₁ r₁ hr₁ N hN, hc₂, map_neg]
  let π : (MvPolynomial S B ⧸ I) →ₗ[A] (MvPolynomial S B ⧸ K) :=
    (Ideal.Quotient.factorₐ A hIK).toLinearMap
  have hπm : ∀ f, π (Ideal.Quotient.mk I f) = Ideal.Quotient.mk K f := fun f => rfl
  have hπs : Function.Surjective π := fun y => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I f, rfl⟩
  have hπ : ∀ m, π m = 0 ↔ ∃ a b, m = ρ r₁ a + ρ r₂ b := by
    intro m
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective m
    rw [hπm, Ideal.Quotient.eq_zero_iff_mem, hK]
    constructor
    · intro hf
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hf
      obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hu
      refine ⟨Ideal.Quotient.mk I a, Ideal.Quotient.mk I b, ?_⟩
      simp only [ρ, LinearMap.mulLeft_apply]
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hv, add_zero, map_add, map_mul, map_mul,
        mul_comm (Ideal.Quotient.mk I a), mul_comm (Ideal.Quotient.mk I b)]
    · rintro ⟨a, b, hab⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [ρ, LinearMap.mulLeft_apply] at hab
      rw [← map_mul, ← map_mul, ← map_add, Ideal.Quotient.eq] at hab
      have e : f = (a * r₁ + b * r₂) + (f - (r₁ * a + r₂ * b)) := by ring
      rw [e]
      exact Submodule.add_mem_sup (Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩) hab
  refine ⟨flatModIdeal_of_syz hE (ρ r₁) (ρ r₂) hcomm
    (fun n N _ _ hN => syz_devissage hE _ _ hcomm hs₁ n N hN) π hπs hπ, ?_⟩
  intro n N _ _ hN hsub
  have hNq : ∀ r ∈ J, ∀ y : N ⧸ (J • (⊤ : Submodule A N)), r • y = 0 := by
    intro r hr y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have hsub' : Subsingleton ((MvPolynomial S B ⧸ K) ⊗[A] (N ⧸ (J • (⊤ : Submodule A N)))) :=
    (LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)).subsingleton
  have hq : Subsingleton (N ⧸ (J • (⊤ : Submodule A N))) := by
    refine hfaith _ hNq fun x => ?_
    let α₀ : Red S p := ⟨0, fun _ => hp⟩
    obtain ⟨a, b, hab⟩ := (ker_rTensor_cokernel (ρ r₁) (ρ r₂) π hπs hπ _
      ((toQuot A p t).rTensor _ ((Finsupp.lsingle α₀).rTensor _ x))).mp (Subsingleton.elim _ _)
    obtain ⟨m₁, rfl⟩ := (hΦ₁ _ hNq).2 a
    obtain ⟨m₂, rfl⟩ := (hΦ₁ _ hNq).2 b
    rw [mulLeft_toQuot p t z₁ r₁ hr₁ _ hNq, mulLeft_toQuot p t z₂ r₂ hr₂ _ hNq, ← map_add] at hab
    have h := congrArg ((Finsupp.lapply α₀ : (Red S p →₀ B) →ₗ[A] B).rTensor _)
      ((hΦ₁ _ hNq).1 hab)
    refine ⟨(Finsupp.lapply α₀).rTensor _ m₁, (Finsupp.lapply α₀).rTensor _ m₂, ?_⟩
    have e₀ : (Finsupp.lapply α₀ : (Red S p →₀ B) →ₗ[A] B) ∘ₗ Finsupp.lsingle α₀ =
        LinearMap.id := LinearMap.ext fun b => Finsupp.single_eq_same
    have e₁ : ∀ z : B, (Finsupp.lapply α₀ : (Red S p →₀ B) →ₗ[A] B) ∘ₗ
        Finsupp.mapRange.linearMap (LinearMap.mulLeft A z) =
          LinearMap.mulLeft A z ∘ₗ Finsupp.lapply α₀ := fun z => LinearMap.ext fun b => rfl
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, ← LinearMap.rTensor_comp, e₀, e₁, e₁,
      LinearMap.rTensor_id, LinearMap.id_apply, LinearMap.rTensor_comp, LinearMap.rTensor_comp] at h
    exact h
  have htop : J • (⊤ : Submodule A N) = ⊤ :=
    eq_top_iff.mpr fun y _ => (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
  have hpow : ∀ k, J ^ k • (⊤ : Submodule A N) = ⊤ := by
    intro k
    induction k with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    | succ k ih => rw [pow_succ, Submodule.mul_smul, htop, ih]
  have hbot : J ^ n • (⊤ : Submodule A N) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]
    intro r hr y _
    rw [hN r hr y]
    exact Submodule.zero_mem _
  rw [hpow n] at hbot
  exact (Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top hbot.symm)

end Assembly

section Cokernel

variable {A B T : Type u} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup T] [Module A T]
  {J : Ideal A}

private theorem tmul_eq_zero_of_mem {X : Type u} [AddCommGroup X] [Module A X] {N : Type u}
    [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) {x : X}
    (hx : x ∈ J • (⊤ : Submodule A X)) (y : N) : x ⊗ₜ[A] y = 0 := by
  refine Submodule.smul_induction_on hx (fun s hs m _ => ?_) (fun a b ha hb => ?_)
  · rw [TensorProduct.smul_tmul, hN s hs, TensorProduct.tmul_zero]
  · rw [TensorProduct.add_tmul, ha, hb, add_zero]

/-- If `T` is the quotient of `B` by `(z₁, z₂)` and some elements of `J B`, then `T ⊗ N` is the
quotient of `B ⊗ N` by `(z₁, z₂)` for every `N` killed by `J`. -/
private theorem ker_cokernel_tensor (z₁ z₂ : B) (π : B →ₗ[A] T) (hπs : Function.Surjective π)
    (hπ : ∀ b, π b = 0 → ∃ b₁ b₂, b - (z₁ * b₁ + z₂ * b₂) ∈ J • (⊤ : Submodule A B))
    (hz₁ : ∀ b, π (z₁ * b) = 0) (hz₂ : ∀ b, π (z₂ * b) = 0) (N : Type u) [AddCommGroup N]
    [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) (x : B ⊗[A] N) :
    π.rTensor N x = 0 ↔ ∃ a b, x = (LinearMap.mulLeft A z₁).rTensor N a +
      (LinearMap.mulLeft A z₂).rTensor N b := by
  constructor
  · intro hx
    have hex : Function.Exact (LinearMap.ker π).subtype π := fun b =>
      ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
    obtain ⟨y, rfl⟩ := (rTensor_exact N hex hπs x).mp hx
    clear hx
    induction y using TensorProduct.inductionOn with
    | tmul k n =>
      obtain ⟨b₁, b₂, hb⟩ := hπ k k.2
      refine ⟨b₁ ⊗ₜ n, b₂ ⊗ₜ n, ?_⟩
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        ← TensorProduct.add_tmul, ← sub_eq_zero, ← TensorProduct.sub_tmul]
      exact tmul_eq_zero_of_mem hN hb n
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨a₁, b₁, h₁⟩ := h₁
      obtain ⟨a₂, b₂, h₂⟩ := h₂
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
      rw [map_add, h₁, h₂, map_add, map_add]
      abel
  · rintro ⟨a, b, rfl⟩
    have h₁ : π ∘ₗ LinearMap.mulLeft A z₁ = 0 := LinearMap.ext hz₁
    have h₂ : π ∘ₗ LinearMap.mulLeft A z₂ = 0 := LinearMap.ext hz₂
    rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      ← LinearMap.rTensor_comp, h₁, h₂, LinearMap.rTensor_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]

private theorem syz_quotient (z₁ z₂ : B)
    (h : ∀ a b : B, z₁ * a + z₂ * b ∈ J • (⊤ : Submodule A B) →
      ∃ c, a - z₂ * c ∈ J • (⊤ : Submodule A B) ∧ b + z₁ * c ∈ J • (⊤ : Submodule A B)) :
    Syz ((LinearMap.mulLeft A z₁).rTensor (A ⧸ J)) ((LinearMap.mulLeft A z₂).rTensor (A ⧸ J)) := by
  have hsurj : ∀ x : B ⊗[A] (A ⧸ J), ∃ b, x = b ⊗ₜ 1 := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b q =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      refine ⟨r • b, ?_⟩
      rw [TensorProduct.smul_tmul]
      congr 1
      rw [Algebra.smul_def, mul_one]
      rfl
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩
  have hzero : ∀ b : B, b ⊗ₜ[A] (1 : A ⧸ J) = 0 ↔ b ∈ J • (⊤ : Submodule A B) := by
    intro b
    rw [← (TensorProduct.tensorQuotEquivQuotSMul B J).map_eq_zero_iff,
      show (1 : A ⧸ J) = Ideal.Quotient.mk J 1 from rfl,
      TensorProduct.tensorQuotEquivQuotSMul_tmul_mk, one_smul, Submodule.Quotient.mk_eq_zero]
  intro a b hab
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, ← TensorProduct.add_tmul, hzero] at hab
  obtain ⟨c, hc₁, hc₂⟩ := h a b hab
  refine ⟨c ⊗ₜ 1, ?_, ?_⟩
  · rw [LinearMap.rTensor_tmul, ← sub_eq_zero, ← TensorProduct.sub_tmul, hzero]
    exact hc₁
  · rw [LinearMap.rTensor_tmul, eq_neg_iff_add_eq_zero, ← TensorProduct.add_tmul, hzero]
    exact hc₂

private theorem syz_right_finsupp (κ : Type u) (ρ₁ ρ₂ : B →ₗ[A] B) (N : Type u) [AddCommGroup N]
    [Module A N] (h : Syz (ρ₁.rTensor N) (ρ₂.rTensor N)) :
    Syz (ρ₁.rTensor (κ →₀ N)) (ρ₂.rTensor (κ →₀ N)) := by
  classical
  intro a b hab
  let E := TensorProduct.finsuppRight A A B N κ
  have hE : ∀ (ρ : B →ₗ[A] B) (x : B ⊗[A] (κ →₀ N)) (k : κ),
      E (ρ.rTensor (κ →₀ N) x) k = ρ.rTensor N (E x k) := by
    intro ρ x k
    rw [TensorProduct.finsuppRight_apply, TensorProduct.finsuppRight_apply, ← lTensor_rTensor_comm]
  obtain ⟨c, hc⟩ := h.finsupp κ (E a) (E b) (fun k => by
    rw [← hE, ← hE, ← Finsupp.add_apply, ← map_add, hab, map_zero, Finsupp.zero_apply])
  refine ⟨E.symm c, E.injective (Finsupp.ext fun k => ?_), E.injective (Finsupp.ext fun k => ?_)⟩
  · rw [hE, LinearEquiv.apply_symm_apply]
    exact (hc k).1
  · rw [map_neg, Finsupp.neg_apply, hE, LinearEquiv.apply_symm_apply]
    exact (hc k).2

/-- If the quotient `T` of `B` by `(z₁, z₂)` is flat modulo `J`, then the absence of nontrivial
relations on `B ⊗ G` passes to `B ⊗ N` for every quotient `N` of `G`, when `J` kills `G`. -/
private theorem syz_of_cover (z₁ z₂ : B) (π : B →ₗ[A] T) (hπs : Function.Surjective π)
    (hπ : ∀ b, π b = 0 → ∃ b₁ b₂, b - (z₁ * b₁ + z₂ * b₂) ∈ J • (⊤ : Submodule A B))
    (hz₁ : ∀ b, π (z₁ * b) = 0) (hz₂ : ∀ b, π (z₂ * b) = 0)
    (hT : ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
      (i : N₁ →ₗ[A] N₂), Function.Injective i → (∀ r ∈ J, ∀ y : N₂, r • y = 0) →
        Function.Injective (i.lTensor T))
    {G N : Type u} [AddCommGroup G] [Module A G] [AddCommGroup N] [Module A N] (q : G →ₗ[A] N)
    (hq : Function.Surjective q) (hG : ∀ r ∈ J, ∀ y : G, r • y = 0)
    (hGs : Syz ((LinearMap.mulLeft A z₁).rTensor G) ((LinearMap.mulLeft A z₂).rTensor G)) :
    Syz ((LinearMap.mulLeft A z₁).rTensor N) ((LinearMap.mulLeft A z₂).rTensor N) := by
  have hex : Function.Exact (LinearMap.ker q).subtype q := fun b =>
    ⟨fun hb => ⟨⟨b, hb⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
  have hexB := lTensor_exact B hex hq
  have hR : ∀ r ∈ J, ∀ y : LinearMap.ker q, r • y = 0 := fun r hr y => Subtype.ext (hG r hr y.1)
  intro a b hab
  obtain ⟨a, rfl⟩ := LinearMap.lTensor_surjective B hq a
  obtain ⟨b, rfl⟩ := LinearMap.lTensor_surjective B hq b
  rw [← lTensor_rTensor_comm, ← lTensor_rTensor_comm, ← map_add] at hab
  obtain ⟨e, he⟩ := (hexB _).mp hab
  obtain ⟨e₁, e₂, rfl⟩ := (ker_cokernel_tensor z₁ z₂ π hπs hπ hz₁ hz₂ _ hR e).mp (by
    apply hT _ _ (LinearMap.ker q).subtype (LinearMap.ker q).injective_subtype hG
    rw [map_zero, lTensor_rTensor_comm, he]
    exact (ker_cokernel_tensor z₁ z₂ π hπs hπ hz₁ hz₂ _ hG _).mpr ⟨a, b, rfl⟩)
  obtain ⟨c, hc₁, hc₂⟩ := hGs (a - (LinearMap.ker q).subtype.lTensor B e₁)
    (b - (LinearMap.ker q).subtype.lTensor B e₂) (by
      rw [map_sub, map_sub, ← lTensor_rTensor_comm, ← lTensor_rTensor_comm]
      rw [map_add] at he
      rw [sub_add_sub_comm, ← he, sub_self])
  have hq0 : ∀ e : B ⊗[A] LinearMap.ker q,
      q.lTensor B ((LinearMap.ker q).subtype.lTensor B e) = 0 := fun e => (hexB _).mpr ⟨e, rfl⟩
  refine ⟨q.lTensor B c, ?_, ?_⟩
  · rw [← lTensor_rTensor_comm, ← hc₁, map_sub, hq0, sub_zero]
  · rw [← lTensor_rTensor_comm, ← map_neg, ← hc₂, map_sub, hq0, sub_zero]

/-- If the quotient `T` of `B` by `(z₁, z₂)` is flat modulo `J` and `(z₁, z₂)` has only trivial
relations modulo `J`, then it has only trivial relations on `B ⊗ N` for every `N` killed by `J`. -/
private theorem syz_of_cokernel (z₁ z₂ : B) (π : B →ₗ[A] T) (hπs : Function.Surjective π)
    (hπ : ∀ b, π b = 0 → ∃ b₁ b₂, b - (z₁ * b₁ + z₂ * b₂) ∈ J • (⊤ : Submodule A B))
    (hz₁ : ∀ b, π (z₁ * b) = 0) (hz₂ : ∀ b, π (z₂ * b) = 0)
    (hT : ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
      (i : N₁ →ₗ[A] N₂), Function.Injective i → (∀ r ∈ J, ∀ y : N₂, r • y = 0) →
        Function.Injective (i.lTensor T))
    (h : ∀ a b : B, z₁ * a + z₂ * b ∈ J • (⊤ : Submodule A B) →
      ∃ c, a - z₂ * c ∈ J • (⊤ : Submodule A B) ∧ b + z₁ * c ∈ J • (⊤ : Submodule A B))
    (N : Type u) [AddCommGroup N] [Module A N] (hN : ∀ r ∈ J, ∀ y : N, r • y = 0) :
    Syz ((LinearMap.mulLeft A z₁).rTensor N) ((LinearMap.mulLeft A z₂).rTensor N) := by
  refine syz_of_cover z₁ z₂ π hπs hπ hz₁ hz₂ hT (G := N →₀ (A ⧸ J))
    (Finsupp.lsum ℕ fun n => Submodule.liftQ J (LinearMap.toSpanSingleton A N n) fun r hr => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact hN r hr n)
    (fun n => ⟨Finsupp.single n (Ideal.Quotient.mk J 1), by
      rw [Finsupp.lsum_single]
      exact one_smul A n⟩)
    (fun r hr y => Finsupp.ext fun k => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (y k)
      rw [Finsupp.smul_apply, Finsupp.zero_apply, ← hs, Algebra.smul_def]
      change Ideal.Quotient.mk J r * Ideal.Quotient.mk J s = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul])
    (syz_right_finsupp N (LinearMap.mulLeft A z₁) (LinearMap.mulLeft A z₂) (A ⧸ J)
      (syz_quotient z₁ z₂ h))

/-- Let `B` be flat modulo powers of `J`, let `z₁, z₂` have only Koszul relations modulo `J`, and
let the `A`-linear `π : B → T` be onto with `z₁ B + z₂ B ⊆ ker π ⊆ z₁ B + z₂ B + J B` and `T` flat
and faithful for modules killed by `J`. Let `r₁ ≡ z₁` and `r₂ ≡ z₂` modulo `J`, and, for `p > 0` and
an automorphism `τ` of the polynomial ring over `B ⧸ J B`, let `t v ≡ expand p (τ (X v))` modulo
`J`. Then the quotient of the polynomial ring by `r₁`, `r₂` and the `t v` is flat and faithful
modulo powers of `J`. -/
public theorem flat_and_faithful_of_cokernel (A B T : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup T] [Module A T] (J : Ideal A)
    (hB : FlatModIdeal A J B) (z₁ z₂ : B) (π : B →ₗ[A] T) (hπs : Function.Surjective π)
    (hπ : ∀ b, π b = 0 → ∃ b₁ b₂, b - (z₁ * b₁ + z₂ * b₂) ∈ J • (⊤ : Submodule A B))
    (hz₁ : ∀ b, π (z₁ * b) = 0) (hz₂ : ∀ b, π (z₂ * b) = 0)
    (hT : ∀ (N₁ N₂ : Type u) [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
      (i : N₁ →ₗ[A] N₂), Function.Injective i → (∀ r ∈ J, ∀ y : N₂, r • y = 0) →
        Function.Injective (i.lTensor T))
    (hT' : ∀ (N : Type u) [AddCommGroup N] [Module A N], (∀ r ∈ J, ∀ y : N, r • y = 0) →
      Subsingleton (T ⊗[A] N) → Subsingleton N)
    (h : ∀ a b : B, z₁ * a + z₂ * b ∈ J • (⊤ : Submodule A B) →
      ∃ c, a - z₂ * c ∈ J • (⊤ : Submodule A B) ∧ b + z₁ * c ∈ J • (⊤ : Submodule A B))
    (S : Type) {p : ℕ} (hp : 0 < p) (t : S → MvPolynomial S B)
    (τ : MvPolynomial S (B ⧸ J.map (algebraMap A B)) ≃ₐ[B ⧸ J.map (algebraMap A B)]
      MvPolynomial S (B ⧸ J.map (algebraMap A B)))
    (ht : ∀ v, MvPolynomial.map (Ideal.Quotient.mk (J.map (algebraMap A B))) (t v) =
      MvPolynomial.expand p (τ (MvPolynomial.X v)))
    (r₁ r₂ : MvPolynomial S B)
    (hr₁ : r₁ - MvPolynomial.C z₁ ∈ J • (⊤ : Submodule A (MvPolynomial S B)))
    (hr₂ : r₂ - MvPolynomial.C z₂ ∈ J • (⊤ : Submodule A (MvPolynomial S B)))
    (K : Ideal (MvPolynomial S B))
    (hK : K = Ideal.span {r₁, r₂} ⊔ Ideal.span (Set.range t)) :
    FlatModIdeal A J (MvPolynomial S B ⧸ K) ∧ FaithfulModIdeal A J (MvPolynomial S B ⧸ K) :=
  flat_and_faithful_quotient A B J hB z₁ z₂
    (fun N _ _ hN => syz_of_cokernel z₁ z₂ π hπs hπ hz₁ hz₂ hT h N hN)
    (fun N _ _ hN hx => hT' N hN ⟨fun y y' => by
      have h0 : ∀ y : T ⊗[A] N, y = 0 := fun y => by
        obtain ⟨x, rfl⟩ := LinearMap.rTensor_surjective N hπs y
        exact (ker_cokernel_tensor z₁ z₂ π hπs hπ hz₁ hz₂ N hN x).mpr (hx x)
      rw [h0 y, h0 y']⟩) S hp t τ ht r₁ r₂ hr₁ hr₂ K hK

end Cokernel

end EnvelopeFlat

end DirectSummandAux.Internal
