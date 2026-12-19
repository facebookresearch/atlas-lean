/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Strictness and the residual quotient of a filtered linear map

Let `f : M →ₗ[R] N` preserve submodules `F ≤ M` and `G ≤ N`. Strictness
means `f(F) = range(f) ∩ G`. The obstruction is the quotient of `f⁻¹(G)`
by `F + ker(f)`. Its vanishing is equivalent to strictness, without an
injectivity, surjectivity or flatness assumption. The source and target
modules may have different universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)

/-- A linear map is strict at `F,G` when the image of `F` equals the
intersection of its whole image with `G`. -/
def IsStrictAt : Prop := F.map f = f.range ⊓ G

/-- The strictness obstruction is `f⁻¹(G)/(F + ker f)`, with the
denominator restricted to the preimage module. Compatibility is needed
for its projection and exactness criteria, rather than for this type. -/
abbrev StrictnessObstruction :=
  (G.comap f) ⧸ (F ⊔ f.ker).comap (G.comap f).subtype

/-- If `f(F) ⊆ G`, both `F` and `ker f` lie in the preimage of `G`. -/
theorem sup_ker_le_preimage (h : F ≤ G.comap f) :
    F ⊔ f.ker ≤ G.comap f := by
  refine sup_le h ?_
  intro x hx
  change f x ∈ G
  change f x = 0 at hx
  rw [hx]
  exact G.zero_mem

/-- A compatible linear map is strict precisely when its preimage of
`G` is `F + ker f`. This keeps the kernel contribution separate from
the strictness obstruction. -/
theorem isStrictAt_iff_preimage_eq_sup (h : F ≤ G.comap f) :
    f.IsStrictAt F G ↔ G.comap f = F ⊔ f.ker := by
  constructor
  · intro hs
    change F.map f = f.range ⊓ G at hs
    refine le_antisymm ?_ (f.sup_ker_le_preimage F G h)
    intro x hx
    have him : f x ∈ F.map f := by
      rw [hs]
      exact ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨y, hy, hfy⟩ := Submodule.mem_map.mp him
    refine Submodule.mem_sup.mpr ⟨y, hy, x - y, ?_, ?_⟩
    · change f (x - y) = 0
      rw [f.map_sub, hfy, sub_self]
    · simp [add_comm, add_left_comm, add_assoc]
  · intro hs
    unfold IsStrictAt
    apply Submodule.ext
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, hfx⟩ := Submodule.mem_map.mp hy
      refine ⟨⟨x, hfx⟩, ?_⟩
      have hg : f x ∈ G := h hx
      exact hfx ▸ hg
    · rintro ⟨⟨x, hfx⟩, hy⟩
      have hx : x ∈ G.comap f := by
        change f x ∈ G
        exact hfx.symm ▸ hy
      have hx' : x ∈ F ⊔ f.ker := hs ▸ hx
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx'
      refine Submodule.mem_map.mpr ⟨a, ha, ?_⟩
      have hfb : f b = 0 := hb
      calc
        f a = f (a + b) := by simp [hfb]
        _ = f x := congrArg f hab
        _ = y := hfx

/-- A represented obstruction class vanishes precisely when its source
lies in `F + ker f`. -/
theorem strictnessObstruction_mk_eq_zero (x : G.comap f) :
    (Submodule.Quotient.mk x : f.StrictnessObstruction F G) = 0 ↔
      (x : M) ∈ F ⊔ f.ker := by
  exact Submodule.Quotient.mk_eq_zero

/-- Strictness is equivalent to vanishing of every obstruction class.
The only hypothesis is preservation of the two submodules. -/
theorem isStrictAt_iff_obstruction_vanishes (h : F ≤ G.comap f) :
    f.IsStrictAt F G ↔
      ∀ x : G.comap f,
        (Submodule.Quotient.mk x : f.StrictnessObstruction F G) = 0 := by
  rw [f.isStrictAt_iff_preimage_eq_sup F G h]
  constructor
  · intro hs x
    apply (f.strictnessObstruction_mk_eq_zero F G x).mpr
    exact hs ▸ x.property
  · intro hs
    refine le_antisymm ?_ (f.sup_ker_le_preimage F G h)
    intro x hx
    exact (f.strictnessObstruction_mk_eq_zero F G ⟨x, hx⟩).mp (hs ⟨x, hx⟩)

/-- A compatible linear map is strict if and only if its obstruction
module has one element. -/
theorem isStrictAt_iff_subsingleton_obstruction (h : F ≤ G.comap f) :
    f.IsStrictAt F G ↔ Subsingleton (f.StrictnessObstruction F G) := by
  rw [f.isStrictAt_iff_obstruction_vanishes F G h]
  constructor
  · intro hs
    refine ⟨?_⟩
    intro x y
    obtain ⟨a, rfl⟩ :=
      ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective x
    obtain ⟨b, rfl⟩ :=
      ((F ⊔ f.ker).comap (G.comap f).subtype).mkQ_surjective y
    exact (hs a).trans (hs b).symm
  · intro hs x
    letI := hs
    exact Subsingleton.elim _ _

/-- When the source submodule already contains the kernel, strictness
is equivalent to equality with the target preimage. -/
theorem isStrictAt_iff_preimage_eq (h : F ≤ G.comap f) (hk : f.ker ≤ F) :
    f.IsStrictAt F G ↔ G.comap f = F := by
  rw [f.isStrictAt_iff_preimage_eq_sup F G h, sup_eq_left.mpr hk]

/-- A strict map with zero kernel identifies `F` with the preimage of
`G`. Injectivity is stated explicitly and is not inferred from strictness. -/
theorem isStrictAt_iff_preimage_eq_of_injective (h : F ≤ G.comap f)
    (hf : Function.Injective f) : f.IsStrictAt F G ↔ G.comap f = F := by
  apply f.isStrictAt_iff_preimage_eq F G h
  rw [LinearMap.ker_eq_bot.mpr hf]
  exact bot_le

end LinearMap
