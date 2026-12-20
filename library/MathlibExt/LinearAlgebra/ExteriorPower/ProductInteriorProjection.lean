/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductInterior
public import MathlibExt.LinearAlgebra.ExteriorPower.PositiveFunctor

/-!
# Interior exterior tensors and the two endpoint projections

Every interior weight contains a positive exterior degree on each factor. Projection onto
either endpoint kills the positive degree on the other factor. Thus the interior injection
is annihilated by both exterior endpoint projections.

\(\Lambda^n(\mathrm{fst})I_n=0,\qquad\Lambda^n(\mathrm{snd})I_n=0\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uN

namespace exteriorPower.ProductInterior

open scoped TensorProduct DirectSum

variable (R : Type uR) [CommRing R]
variable (M : Type uM) (N : Type uN)
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private theorem algebra_fst_inl (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map (LinearMap.fst R M N)
      (ExteriorAlgebra.map (LinearMap.inl R M N) x) = x := by
  have h : (LinearMap.fst R M N).comp (LinearMap.inl R M N) = LinearMap.id := by
    ext m
    rfl
  have hm := congrArg (fun f => f x)
    (ExteriorAlgebra.map_comp_map (LinearMap.inl R M N) (LinearMap.fst R M N))
  simpa only [h, ExteriorAlgebra.map_id, AlgHom.comp_apply, AlgHom.id_apply] using hm

private theorem algebra_fst_inr (y : ExteriorAlgebra R N) :
    ExteriorAlgebra.map (LinearMap.fst R M N)
      (ExteriorAlgebra.map (LinearMap.inr R M N) y) =
        ExteriorAlgebra.map (0 : N →ₗ[R] M) y := by
  have h : (LinearMap.fst R M N).comp (LinearMap.inr R M N) = 0 := by
    ext n
    rfl
  have hm := congrArg (fun f => f y)
    (ExteriorAlgebra.map_comp_map (LinearMap.inr R M N) (LinearMap.fst R M N))
  simpa only [h, AlgHom.comp_apply] using hm

private theorem algebra_snd_inl (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.map (LinearMap.snd R M N)
      (ExteriorAlgebra.map (LinearMap.inl R M N) x) =
        ExteriorAlgebra.map (0 : M →ₗ[R] N) x := by
  have h : (LinearMap.snd R M N).comp (LinearMap.inl R M N) = 0 := by
    ext m
    rfl
  have hm := congrArg (fun f => f x)
    (ExteriorAlgebra.map_comp_map (LinearMap.inl R M N) (LinearMap.snd R M N))
  simpa only [h, AlgHom.comp_apply] using hm

private theorem algebra_snd_inr (y : ExteriorAlgebra R N) :
    ExteriorAlgebra.map (LinearMap.snd R M N)
      (ExteriorAlgebra.map (LinearMap.inr R M N) y) = y := by
  have h : (LinearMap.snd R M N).comp (LinearMap.inr R M N) = LinearMap.id := by
    ext n
    rfl
  have hm := congrArg (fun f => f y)
    (ExteriorAlgebra.map_comp_map (LinearMap.inr R M N) (LinearMap.snd R M N))
  simpa only [h, ExteriorAlgebra.map_id, AlgHom.comp_apply, AlgHom.id_apply] using hm

/-- An interior pure tensor is annihilated by the first exterior projection.

\(\Lambda^n(\mathrm{fst})I_n\iota_p(x\otimes y)=0\).

Source: derived here. -/
theorem exteriorInjection_fst_tmul (n : ℕ) (p : Index n)
    (x : ⋀[R]^p.val.val.1 M) (y : ⋀[R]^p.val.val.2 N) :
    _root_.exteriorPower.map n (LinearMap.fst R M N)
      (exteriorInjection R M N n (DirectSum.lof R (Index n)
        (fun p => ProductFiltration.Piece R M N n p.val) p (x ⊗ₜ[R] y))) = 0 := by
  letI : NeZero p.val.val.2 := ⟨Nat.ne_of_gt p.property.2⟩
  apply Subtype.ext
  change (_root_.exteriorPower.map n (LinearMap.fst R M N)
    (exteriorInjection R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p (x ⊗ₜ[R] y))) :
        ExteriorAlgebra R M) = 0
  rw [_root_.exteriorPower.coe_map, exteriorInjection_tmul, map_mul,
    algebra_fst_inl, algebra_fst_inr,
    exteriorAlgebraMap_zero_homogeneous R p.val.val.2 N M y, mul_zero]

/-- An interior pure tensor is annihilated by the second exterior projection.

\(\Lambda^n(\mathrm{snd})I_n\iota_p(x\otimes y)=0\).

Source: derived here. -/
theorem exteriorInjection_snd_tmul (n : ℕ) (p : Index n)
    (x : ⋀[R]^p.val.val.1 M) (y : ⋀[R]^p.val.val.2 N) :
    _root_.exteriorPower.map n (LinearMap.snd R M N)
      (exteriorInjection R M N n (DirectSum.lof R (Index n)
        (fun p => ProductFiltration.Piece R M N n p.val) p (x ⊗ₜ[R] y))) = 0 := by
  letI : NeZero p.val.val.1 := ⟨Nat.ne_of_gt p.property.1⟩
  apply Subtype.ext
  change (_root_.exteriorPower.map n (LinearMap.snd R M N)
    (exteriorInjection R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p (x ⊗ₜ[R] y))) :
        ExteriorAlgebra R N) = 0
  rw [_root_.exteriorPower.coe_map, exteriorInjection_tmul, map_mul,
    algebra_snd_inl, algebra_snd_inr,
    exteriorAlgebraMap_zero_homogeneous R p.val.val.1 M N x, zero_mul]

/-- The entire interior injection is annihilated by the first exterior projection.

\(\Lambda^n(\mathrm{fst})\circ I_n=0\).

Source: derived here. -/
theorem exteriorInjection_fst (n : ℕ) :
    (_root_.exteriorPower.map n (LinearMap.fst R M N)).comp
      (exteriorInjection R M N n) = 0 := by
  apply DirectSum.linearMap_ext
  intro p
  ext z
  change _root_.exteriorPower.map n (LinearMap.fst R M N)
    (exteriorInjection R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p z)) = 0
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact exteriorInjection_fst_tmul R M N n p x y
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, zero_add]

/-- The entire interior injection is annihilated by the second exterior projection.

\(\Lambda^n(\mathrm{snd})\circ I_n=0\).

Source: derived here. -/
theorem exteriorInjection_snd (n : ℕ) :
    (_root_.exteriorPower.map n (LinearMap.snd R M N)).comp
      (exteriorInjection R M N n) = 0 := by
  apply DirectSum.linearMap_ext
  intro p
  ext z
  change _root_.exteriorPower.map n (LinearMap.snd R M N)
    (exteriorInjection R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p z)) = 0
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact exteriorInjection_snd_tmul R M N n p x y
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, zero_add]

end exteriorPower.ProductInterior
