/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDiagonalQuotient

/-!
# The symmetric tensor quotient of the signed image

Quotienting the tensor square by the signed exterior image identifies a
tensor with its flip. Every symmetric bilinear map descends to this
quotient. Its quotient maps are induced by arbitrary module maps. The
diagonal class has a quadratic scalar law and a polarization term equal
to twice an off-diagonal class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- The quotient by the signed image annihilates every signed exterior tensor.

\(q_{\mathrm{sym}}(\delta(a))=0\).

Source: derived here. -/
theorem symmetricQuotient_unshuffle (a : ⋀[R]^2 M) :
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ (twoTensorUnshuffle R M a) = 0 := by
  exact Submodule.Quotient.mk_eq_zero.mpr ⟨a, rfl⟩

/-- Tensor flip becomes the identity in the quotient by the signed image.

\(q_{\mathrm{sym}}(\tau t)=q_{\mathrm{sym}}(t)\).

Source: derived here. -/
theorem symmetricQuotient_flip (t : M ⊗[R] M) :
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ (TensorProduct.comm R M M t) =
      (LinearMap.range (twoTensorUnshuffle R M)).mkQ t := by
  have h := symmetricQuotient_unshuffle R M (twoTensorWedge R M t)
  have hc := LinearMap.congr_fun (twoTensorUnshuffle_comp_wedge R M) t
  change twoTensorUnshuffle R M (twoTensorWedge R M t) =
    t - TensorProduct.comm R M M t at hc
  rw [hc, map_sub] at h
  exact (sub_eq_zero.mp h).symm

/-- The two orders of a pure tensor have the same symmetric quotient class.

\(q_{\mathrm{sym}}(y\otimes x)=q_{\mathrm{sym}}(x\otimes y)\).

Source: derived here. -/
theorem symmetricQuotient_tmul_swap (x y : M) :
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ (y ⊗ₜ[R] x) =
      (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] y) := by
  simpa only [TensorProduct.comm_tmul] using symmetricQuotient_flip R M (x ⊗ₜ[R] y)

/-- A symmetric bilinear map annihilates the signed exterior image.

\(B(x,y)=B(y,x)\Longrightarrow\operatorname{im}\delta\subseteq\ker\widetilde B\).

Source: derived here. -/
theorem range_unshuffle_le_ker_symmetricLift
    {N : Type uN} [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hB : ∀ x y, B x y = B y x) :
    LinearMap.range (twoTensorUnshuffle R M) ≤ LinearMap.ker (TensorProduct.lift B) := by
  rintro t ⟨a, rfl⟩
  change TensorProduct.lift B (twoTensorUnshuffle R M a) = 0
  have h : (TensorProduct.lift B).comp (twoTensorUnshuffle R M) = 0 := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change TensorProduct.lift B (twoTensorUnshuffle R M (ιMulti R 2 v)) = 0
    rw [twoTensorUnshuffle_ιMulti, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hB, sub_self]
  exact LinearMap.congr_fun h a

/-- A symmetric bilinear map descends to the quotient by signed exterior tensors.

\(\overline B:(M\otimes M)/\operatorname{im}\delta\to N\).

Source: derived here. -/
def twoTensorSymmetricLift
    {N : Type uN} [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hB : ∀ x y, B x y = B y x) :
    ((M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) →ₗ[R] N :=
  (LinearMap.range (twoTensorUnshuffle R M)).liftQ (TensorProduct.lift B)
    (range_unshuffle_le_ker_symmetricLift R M B hB)

/-- The descended bilinear map evaluates a pure-tensor class at its two factors.

\(\overline B([x\otimes y])=B(x,y)\).

Source: derived here. -/
theorem twoTensorSymmetricLift_tmul
    {N : Type uN} [AddCommGroup N] [Module R N]
    (B : M →ₗ[R] M →ₗ[R] N) (hB : ∀ x y, B x y = B y x) (x y : M) :
    twoTensorSymmetricLift R M B hB
      ((LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] y)) = B x y := rfl

/-- The diagonal class has its exact polarization formula in the symmetric quotient.

\([ (x+y)\otimes(x+y) ]=[x\otimes x]+[y\otimes y]+2[x\otimes y]\).

Source: derived here. -/
theorem symmetricQuotient_diagonal_add (x y : M) :
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ ((x + y) ⊗ₜ[R] (x + y)) =
      (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] x) +
      (LinearMap.range (twoTensorUnshuffle R M)).mkQ (y ⊗ₜ[R] y) +
      (2 : R) • (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] y) := by
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
    map_add, map_add, map_add, symmetricQuotient_tmul_swap R M x y, two_smul]
  abel

/-- A scalar multiplies a diagonal symmetric class by its square.

\([rx\otimes rx]=r^2[x\otimes x]\).

Source: derived here. -/
theorem symmetricQuotient_diagonal_smul (r : R) (x : M) :
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ ((r • x) ⊗ₜ[R] (r • x)) =
      r ^ 2 • (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] x) := by
  rw [TensorProduct.smul_tmul_smul, map_smul, pow_two]

variable {M}
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

/-- Tensoring a module map with itself preserves the signed exterior image.

\((f\otimes f)(\operatorname{im}\delta_M)\subseteq\operatorname{im}\delta_N\).

Source: derived here. -/
theorem range_unshuffle_le_comap_tensorMap (f : M →ₗ[R] N) :
    LinearMap.range (twoTensorUnshuffle R M) ≤
      (LinearMap.range (twoTensorUnshuffle R N)).comap (TensorProduct.map f f) := by
  rintro t ⟨a, rfl⟩
  exact ⟨map 2 f a, (LinearMap.congr_fun (twoTensorUnshuffle_naturality R M f) a).symm⟩

/-- Every module map induces a map between symmetric tensor quotients.

\(\overline{f\otimes f}:(M\otimes M)/\operatorname{im}\delta_M
\to(N\otimes N)/\operatorname{im}\delta_N\).

Source: derived here. -/
def twoTensorSymmetricMap (f : M →ₗ[R] N) :
    ((M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) →ₗ[R]
      ((N ⊗[R] N) ⧸ LinearMap.range (twoTensorUnshuffle R N)) :=
  (LinearMap.range (twoTensorUnshuffle R M)).mapQ
    (LinearMap.range (twoTensorUnshuffle R N)) (TensorProduct.map f f)
    (range_unshuffle_le_comap_tensorMap R f)

/-- The symmetric quotient map sends a representative to its tensor image.

\(\overline{f\otimes f}([t])=[(f\otimes f)t]\).

Source: derived here. -/
theorem twoTensorSymmetricMap_mkQ (f : M →ₗ[R] N) (t : M ⊗[R] M) :
    twoTensorSymmetricMap R f ((LinearMap.range (twoTensorUnshuffle R M)).mkQ t) =
      (LinearMap.range (twoTensorUnshuffle R N)).mkQ (TensorProduct.map f f t) := rfl

/-- The symmetric quotient map of an identity is the identity.

\(\overline{1\otimes1}=1\).

Source: derived here. -/
theorem twoTensorSymmetricMap_id :
    twoTensorSymmetricMap R (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change (LinearMap.range (twoTensorUnshuffle R M)).mkQ
      (TensorProduct.map (LinearMap.id : M →ₗ[R] M) LinearMap.id t) =
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ t
  rw [TensorProduct.map_id]
  rfl

/-- Symmetric quotient maps preserve the order of composition.

\(\overline{(gf)\otimes(gf)}=\overline{g\otimes g}\,\overline{f\otimes f}\).

Source: derived here. -/
theorem twoTensorSymmetricMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    twoTensorSymmetricMap R (g.comp f) =
      (twoTensorSymmetricMap R g).comp (twoTensorSymmetricMap R f) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change (LinearMap.range (twoTensorUnshuffle R P)).mkQ
      (TensorProduct.map (g.comp f) (g.comp f) t) =
    (LinearMap.range (twoTensorUnshuffle R P)).mkQ
      (TensorProduct.map g g (TensorProduct.map f f t))
  rw [TensorProduct.map_comp]
  rfl

end exteriorPower
