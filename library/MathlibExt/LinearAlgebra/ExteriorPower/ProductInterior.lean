/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration

/-!
# The interior weights of an exterior product

The product decomposition has two extreme weights and its interior weights. Native direct
sum inclusion and projection split off the interior terms. The product equivalence then
gives their exterior injection and readout without a basis or characteristic assumption.

\(G_n(M,N)=\bigoplus_{i+j=n,\ i,j>0}\Lambda^iM\otimes_R\Lambda^jN\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uM uN

namespace exteriorPower.ProductInterior

open scoped TensorProduct DirectSum

variable (R : Type uR) [CommRing R]
variable (M : Type uM) (N : Type uN)
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- An interior index has positive weights on both factors.

\(I_n=\{(i,j):i+j=n,\ i,j>0\}\).

Source: derived here. -/
abbrev Index (n : ℕ) := {p : ProductFiltration.Index n // 0 < p.val.1 ∧ 0 < p.val.2}

/-- The interior module is the direct sum of the positive-weight tensor factors.

\(G_n=\bigoplus_{p\in I_n}\Lambda^{p_1}M\otimes_R\Lambda^{p_2}N\).

Source: derived here. -/
abbrev Pieces (n : ℕ) := ⨁ p : Index n, ProductFiltration.Piece R M N n p.val

/-- The interior direct sum includes in the full product-piece direct sum.

\(J:G_n\to\bigoplus_{i+j=n}\Lambda^iM\otimes_R\Lambda^jN\).

Source: derived here. -/
def inclusion (n : ℕ) : Pieces R M N n →ₗ[R] productPieces R M N n :=
  DirectSum.toModule R (Index n) (productPieces R M N n) (fun p =>
    DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n) p.val)

/-- The full direct sum projects onto its interior terms and kills the two extreme weights.

\(P\) is identity on interior terms and zero on the extreme terms.

Source: derived here. -/
def projection (n : ℕ) : productPieces R M N n →ₗ[R] Pieces R M N n :=
  DirectSum.toModule R (ProductFiltration.Index n) (Pieces R M N n) (fun p =>
    if h : 0 < p.val.1 ∧ 0 < p.val.2 then
      DirectSum.lof R (Index n) (fun p => ProductFiltration.Piece R M N n p.val) ⟨p, h⟩
    else 0)

/-- Inclusion sends an interior component to the component with the same full index.

\(J\iota_p=\iota_{p}\).

Source: derived here. -/
theorem inclusion_lof (n : ℕ) (p : Index n) (z : ProductFiltration.Piece R M N n p.val) :
    inclusion R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p z) =
      DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n) p.val z := by
  exact DirectSum.toModule_lof _ _ _ _ _ _

/-- Projection reads an interior component with its positive-weight index.

\(P\iota_p=\iota_p\) for \(p\in I_n\).

Source: derived here. -/
theorem projection_lof (n : ℕ) (p : Index n) (z : ProductFiltration.Piece R M N n p.val) :
    projection R M N n
      (DirectSum.lof R (ProductFiltration.Index n) (ProductFiltration.Piece R M N n) p.val z) =
      DirectSum.lof R (Index n) (fun p => ProductFiltration.Piece R M N n p.val) p z := by
  simp only [projection, DirectSum.toModule_lof, dif_pos p.property, Subtype.eta]

/-- Projection retracts the interior inclusion.

\(P\circ J=1_{G_n}\).

Source: derived here. -/
theorem projection_inclusion (n : ℕ) :
    (projection R M N n).comp (inclusion R M N n) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro p
  ext z
  simp only [LinearMap.comp_apply, inclusion_lof, projection_lof, LinearMap.id_apply]

/-- The interior inclusion is injective because it has the displayed retraction.

\(J\text{ is injective}\).

Source: derived here. -/
theorem inclusion_injective (n : ℕ) : Function.Injective (inclusion R M N n) := by
  intro x y h
  have hp := congrArg (projection R M N n) h
  have hr (z : Pieces R M N n) : projection R M N n (inclusion R M N n z) = z :=
    congrArg (fun f => f z) (projection_inclusion R M N n)
  rwa [hr, hr] at hp

/-- The product equivalence carries the interior inclusion into exterior degree `n`.

\(I_n:G_n\to\Lambda^n(M\times N)\).

Source: derived here. -/
def exteriorInjection (n : ℕ) : Pieces R M N n →ₗ[R] ⋀[R]^n (M × N) :=
  (productEquiv R M N n).symm.toLinearMap.comp (inclusion R M N n)

/-- The product equivalence followed by the interior projection gives the exterior readout.

\(P_n:\Lambda^n(M\times N)\to G_n\).

Source: derived here. -/
def exteriorReadout (n : ℕ) : ⋀[R]^n (M × N) →ₗ[R] Pieces R M N n :=
  (projection R M N n).comp (productEquiv R M N n).toLinearMap

/-- The exterior readout retracts the exterior interior-weight injection.

\(P_n\circ I_n=1_{G_n}\).

Source: derived here. -/
theorem exteriorReadout_injection (n : ℕ) :
    (exteriorReadout R M N n).comp (exteriorInjection R M N n) = LinearMap.id := by
  ext z
  simp only [exteriorReadout, exteriorInjection, LinearMap.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.id_apply]
  exact congrArg (fun f => f z) (projection_inclusion R M N n)

/-- On an interior pure tensor the exterior injection is the product of the two ordered
factor injections.

\(I_n(x\otimes y)=\Lambda(\mathrm{inl})(x)\Lambda(\mathrm{inr})(y)\).

Source: derived here. -/
theorem exteriorInjection_tmul (n : ℕ) (p : Index n)
    (x : ⋀[R]^p.val.val.1 M) (y : ⋀[R]^p.val.val.2 N) :
    (exteriorInjection R M N n (DirectSum.lof R (Index n)
      (fun p => ProductFiltration.Piece R M N n p.val) p (x ⊗ₜ[R] y)) :
        ExteriorAlgebra R (M × N)) =
      ExteriorAlgebra.map (LinearMap.inl R M N) x *
        ExteriorAlgebra.map (LinearMap.inr R M N) y := by
  change ((productEquiv R M N n).symm (inclusion R M N n
    (DirectSum.lof R (Index n) (fun p => ProductFiltration.Piece R M N n p.val)
      p (x ⊗ₜ[R] y))) : ExteriorAlgebra R (M × N)) = _
  rw [inclusion_lof, DirectSum.lof_eq_of]
  exact productEquiv_symm_mixed R M N n p.val x y

end exteriorPower.ProductInterior
