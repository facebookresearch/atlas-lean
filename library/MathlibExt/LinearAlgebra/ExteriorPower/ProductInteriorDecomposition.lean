/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductInteriorExtremes

/-!
# Full positive-degree product decomposition

The two exterior endpoint projectors and the interior projector sum to the identity in
every positive exterior degree. The proof uses the product-piece direct sum: extreme
weights are read through their degree-zero scalar factor, and interior weights are read
through the interior retraction.

\(\Lambda^n(\mathrm{inl})\Lambda^n(\mathrm{fst})+
  \Lambda^n(\mathrm{inr})\Lambda^n(\mathrm{snd})+I_nP_n=1\quad(n>0)\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uN

namespace exteriorPower.ProductInterior

open scoped TensorProduct DirectSum

variable (R : Type uR) [CommRing R] (n : ℕ) [NeZero n]
variable (M : Type uM) (N : Type uN)
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem power_fst_inl (x : ⋀[R]^n M) :
    _root_.exteriorPower.map n (LinearMap.fst R M N)
      (_root_.exteriorPower.map n (LinearMap.inl R M N) x) = x := by
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := by ext m; rfl
  rw [h, _root_.exteriorPower.map_id, LinearMap.id_apply]

private theorem power_snd_inr (y : ⋀[R]^n N) :
    _root_.exteriorPower.map n (LinearMap.snd R M N)
      (_root_.exteriorPower.map n (LinearMap.inr R M N) y) = y := by
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.snd R M N).comp (LinearMap.inr R M N) = LinearMap.id := by ext y; rfl
  rw [h, _root_.exteriorPower.map_id, LinearMap.id_apply]

private theorem power_fst_inr (y : ⋀[R]^n N) :
    _root_.exteriorPower.map n (LinearMap.fst R M N)
      (_root_.exteriorPower.map n (LinearMap.inr R M N) y) = 0 := by
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.fst R M N).comp (LinearMap.inr R M N) = 0 := by ext y; rfl
  rw [h, linearMapExteriorPower_map_zero R n N M, LinearMap.zero_apply]

private theorem power_snd_inl (x : ⋀[R]^n M) :
    _root_.exteriorPower.map n (LinearMap.snd R M N)
      (_root_.exteriorPower.map n (LinearMap.inl R M N) x) = 0 := by
  rw [← LinearMap.comp_apply, ← _root_.exteriorPower.map_comp]
  have h : (LinearMap.snd R M N).comp (LinearMap.inl R M N) = 0 := by ext x; rfl
  rw [h, linearMapExteriorPower_map_zero R n M N, LinearMap.zero_apply]

/-- The endpoint projectors and the interior projector form the full positive-degree
decomposition of the exterior product.

\(\Lambda^n(\mathrm{inl})\circ\Lambda^n(\mathrm{fst})+
  \Lambda^n(\mathrm{inr})\circ\Lambda^n(\mathrm{snd})+I_n\circ P_n=1\).

Source: derived here. -/
theorem endpoint_interior_decomposition :
    (_root_.exteriorPower.map n (LinearMap.inl R M N)).comp
        (_root_.exteriorPower.map n (LinearMap.fst R M N)) +
      (_root_.exteriorPower.map n (LinearMap.inr R M N)).comp
        (_root_.exteriorPower.map n (LinearMap.snd R M N)) +
      (exteriorInjection R M N n).comp (exteriorReadout R M N n) = LinearMap.id := by
  let I := exteriorInjection R M N n
  let P := exteriorReadout R M N n
  let φ : (⋀[R]^n (M × N)) →ₗ[R] ⋀[R]^n (M × N) :=
    (_root_.exteriorPower.map n (LinearMap.inl R M N)).comp
        (_root_.exteriorPower.map n (LinearMap.fst R M N)) +
      (_root_.exteriorPower.map n (LinearMap.inr R M N)).comp
        (_root_.exteriorPower.map n (LinearMap.snd R M N)) + I.comp P
  have hleft (x : ⋀[R]^n M) :
      φ (_root_.exteriorPower.map n (LinearMap.inl R M N) x) =
        _root_.exteriorPower.map n (LinearMap.inl R M N) x := by
    have hr := congrArg (fun f => f x) (exteriorReadout_inl R M N n)
    change P (_root_.exteriorPower.map n (LinearMap.inl R M N) x) = 0 at hr
    simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, power_fst_inl,
      power_snd_inl, hr, map_zero, add_zero]
  have hright (y : ⋀[R]^n N) :
      φ (_root_.exteriorPower.map n (LinearMap.inr R M N) y) =
        _root_.exteriorPower.map n (LinearMap.inr R M N) y := by
    have hr := congrArg (fun f => f y) (exteriorReadout_inr R M N n)
    change P (_root_.exteriorPower.map n (LinearMap.inr R M N) y) = 0 at hr
    simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, power_fst_inr,
      power_snd_inr, hr, map_zero, zero_add, add_zero]
  have hmixed (p : ProductFiltration.Index n) (hp : 0 < p.val.1 ∧ 0 < p.val.2)
      (z : ProductFiltration.Piece R M N n p) :
      φ (ProductFiltration.injection R M N n p z) =
        ProductFiltration.injection R M N n p z := by
    let pm : Index n := ⟨p, hp⟩
    let w := DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) pm z
    have hw : ProductFiltration.injection R M N n p z = I w := by
      change (productEquiv R M N n).symm
        (DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n) p z) =
          (productEquiv R M N n).symm (inclusion R M N n w)
      dsimp [w]
      rw [inclusion_lof]
    have hf := congrArg (fun f => f w) (exteriorInjection_fst R M N n)
    have hs := congrArg (fun f => f w) (exteriorInjection_snd R M N n)
    have hr := congrArg (fun f => f w) (exteriorReadout_injection R M N n)
    change _root_.exteriorPower.map n (LinearMap.fst R M N) (I w) = 0 at hf
    change _root_.exteriorPower.map n (LinearMap.snd R M N) (I w) = 0 at hs
    change P (I w) = w at hr
    rw [hw]
    simp only [φ, LinearMap.add_apply, LinearMap.comp_apply, hf, hs, hr,
      map_zero, zero_add]
  have hpiece (p : ProductFiltration.Index n) (z : ProductFiltration.Piece R M N n p) :
      φ (ProductFiltration.injection R M N n p z) =
        ProductFiltration.injection R M N n p z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      by_cases hl : p.val.1 = 0
      · have he : p = ⟨(0, n), by simp⟩ := by
          apply Subtype.ext
          apply Prod.ext
          · exact hl
          · simpa only [hl, zero_add] using p.property
        subst p
        rw [extremeRight_factor]
        exact hright _
      · by_cases hr : p.val.2 = 0
        · have he : p = ⟨(n, 0), by simp⟩ := by
            apply Subtype.ext
            apply Prod.ext
            · simpa only [hr, add_zero] using p.property
            · exact hr
          subst p
          rw [extremeLeft_factor]
          exact hleft _
        · exact hmixed p ⟨Nat.pos_of_ne_zero hl, Nat.pos_of_ne_zero hr⟩ _
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  let e := productEquiv R M N n
  have hfull : φ.comp e.symm.toLinearMap = LinearMap.id.comp e.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro p
    ext z
    exact hpiece p z
  ext z
  obtain ⟨w, hw⟩ := e.symm.surjective z
  have h := congrArg (fun f => f w) hfull
  change φ (e.symm w) = e.symm w at h
  simpa only [hw] using h

end exteriorPower.ProductInterior
