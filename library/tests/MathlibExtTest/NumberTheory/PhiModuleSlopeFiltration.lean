/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.PhiModuleSlopeFiltration

/-!
# Tests for the slope filtration of a `φ`-module over `K₀`

Each conjunct of `phiModule_slopeFiltration` is exercised, on the standard one-dimensional
isocrystal of slope `m` where a concrete instance is available.
-/

open scoped Isocrystal

namespace MathlibExtTest.NumberTheory.PhiModuleSlopeFiltration

open WantedExt.NumberTheory.PhiModuleSlopeFiltration

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- The reference lattice spans `V` over `K(p, k)`. -/
theorem span_lattice0 (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] :
    Submodule.span K(p, k) (lattice0 p k V : Set V) = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← (Module.finBasis K(p, k) V).span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.2 fun i => Submodule.subset_span ⟨i, rfl⟩)

/-- Conjunct (1): for the standard isocrystal of slope `m`, replacing the canonical pair
`(μ.den, μ.num)` by `(2 μ.den, 2 μ.num)` does not change `V^μ`. -/
example (m : ℤ) (μ : ℚ) :
    Submodule.span K(p, k)
        (latHD p k (WittVector.StandardOneDimIsocrystal p k m)
          (lattice0 p k (WittVector.StandardOneDimIsocrystal p k m)) (2 * μ.den) (2 * μ.num)) =
      slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) μ :=
  (phiModule_slopeFiltration.{_, _, 0, 0} p k _).1 μ _ (Submodule.fg_span (Set.finite_range _))
    (span_lattice0 p k _) _ _ (by have := μ.den_pos; omega)
    (by push_cast; rw [mul_div_mul_left _ _ two_ne_zero, Rat.num_div_den])

/-- The vector `1` of the standard one-dimensional isocrystal of slope `m`. -/
noncomputable def one (m : ℤ) : WittVector.StandardOneDimIsocrystal p k m := (1 : K(p, k))

/-- The map `φ_{1,m}` fixes the vector `1` of the standard isocrystal of slope `m`. -/
theorem phiHD_one (m : ℤ) :
    phiHD p k (WittVector.StandardOneDimIsocrystal p k m) 1 m (one p k m) = one p k m := by
  change (p : K(p, k)) ^ (-m) • ((p : K(p, k)) ^ m • φ(p, k) (1 : K(p, k))) = (1 : K(p, k))
  rw [map_one, smul_smul, ← zpow_add₀ (WittVector.FractionRing.p_ne_zero p k), neg_add_cancel,
    zpow_zero, one_smul]

/-- Conjunct (2), first part: for the standard isocrystal of slope `m`, the vector `1` lies in
`V^m`, since `φ_{1,m}` fixes it, so its orbit spans the finitely generated `W`-module `W · 1`. -/
example (m : ℤ) :
    one p k m ∈ slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) (m : ℚ) := by
  have hset : {y : WittVector.StandardOneDimIsocrystal p k m | ∃ n : ℕ,
      (phiHD p k (WittVector.StandardOneDimIsocrystal p k m) 1 m)^[n] (one p k m) = y} =
        {one p k m} := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact Function.iterate_fixed (phiHD_one p k m) n
    · rintro rfl
      exact ⟨0, rfl⟩
  refine ((phiModule_slopeFiltration.{_, _, 0, 0} p k _).2.1.1 (m : ℚ) 1 m le_rfl (by simp)
    _).2 ?_
  rw [Module.Finite.iff_fg, hset]
  exact Submodule.fg_span_singleton _

/-- Conjunct (2), second part: `V^μ` is stable under the Frobenius. -/
example (V : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V] [FiniteDimensional K(p, k) V]
    (μ : ℚ) (x : V) (hx : x ∈ slopeSubmodule p k V μ) :
    (Φ(p, k) : V → V) x ∈ slopeSubmodule p k V μ :=
  ((phiModule_slopeFiltration.{_, _, 0, 0} p k V).2.1.2 μ).φ_mem hx

/-- Conjunct (3): the filtration of the standard isocrystal of slope `m` is decreasing, and it is
everything for small `μ` and zero for large `μ`. -/
example (m : ℤ) :
    slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) 1 ≤
        slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) (1 / 2) ∧
      (∃ μ₀ : ℚ, slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) μ₀ = ⊤) ∧
      ∃ μ₁ : ℚ, slopeSubmodule p k (WittVector.StandardOneDimIsocrystal p k m) μ₁ = ⊥ := by
  obtain ⟨-, -, ⟨hmono, ⟨μ₀, h₀⟩, ⟨μ₁, h₁⟩⟩, -⟩ := phiModule_slopeFiltration.{_, _, 0, 0} p k
    (WittVector.StandardOneDimIsocrystal p k m)
  exact ⟨hmono _ _ (by norm_num), ⟨μ₀, h₀ μ₀ le_rfl⟩, ⟨μ₁, h₁ μ₁ le_rfl⟩⟩

/-- Conjunct (4): for a short exact sequence `0 → D₁ → V → D₂ → 0` of isocrystals, the sequence
`0 → D₁^μ → V^μ → D₂^μ` is exact at `V^μ`. -/
example (V D₁ D₂ : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    [FiniteDimensional K(p, k) D₁] [AddCommGroup D₂] [WittVector.Isocrystal p k D₂]
    [FiniteDimensional K(p, k) D₂] (f : D₁ →ᶠⁱ[p, k] V) (g : V →ᶠⁱ[p, k] D₂)
    (hf : Function.Injective f.toLinearMap) (hg : Function.Surjective g.toLinearMap)
    (hfg : Function.Exact f.toLinearMap g.toLinearMap) (μ : ℚ) (y : V)
    (hy : y ∈ slopeSubmodule p k V μ) :
    g.toLinearMap y ∈ slopeSubmodule p k D₂ μ ∧
      (g.toLinearMap y = 0 →
        ∃ x : D₁, x ∈ slopeSubmodule p k D₁ μ ∧ f.toLinearMap x = y) := by
  obtain ⟨-, h2, -, h4⟩ := (phiModule_slopeFiltration p k V).2.2.2 D₁ D₂ f g hf hg hfg μ
  exact ⟨h2 y hy, h4 y hy⟩

/-- Conjunct (4): the maps of a short exact sequence preserve the slope filtration, and
`D₁^μ → V^μ` is injective. -/
example (V D₁ D₂ : Type*) [AddCommGroup V] [WittVector.Isocrystal p k V]
    [FiniteDimensional K(p, k) V] [AddCommGroup D₁] [WittVector.Isocrystal p k D₁]
    [FiniteDimensional K(p, k) D₁] [AddCommGroup D₂] [WittVector.Isocrystal p k D₂]
    [FiniteDimensional K(p, k) D₂] (f : D₁ →ᶠⁱ[p, k] V) (g : V →ᶠⁱ[p, k] D₂)
    (hf : Function.Injective f.toLinearMap) (hg : Function.Surjective g.toLinearMap)
    (hfg : Function.Exact f.toLinearMap g.toLinearMap) (μ : ℚ) (x : D₁)
    (hx : x ∈ slopeSubmodule p k D₁ μ) :
    f.toLinearMap x ∈ slopeSubmodule p k V μ ∧ (f.toLinearMap x = 0 → x = 0) := by
  obtain ⟨h1, -, h3, -⟩ := (phiModule_slopeFiltration p k V).2.2.2 D₁ D₂ f g hf hg hfg μ
  exact ⟨h1 x hx, h3 x hx⟩

end MathlibExtTest.NumberTheory.PhiModuleSlopeFiltration
