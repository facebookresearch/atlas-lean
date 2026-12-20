/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Mixed tensors with named slots

Use two index types for the labels, not for the coordinates of a vector. In particular, the
upper labels can be the elements of one finite set and the lower labels those of a disjoint
finite set. The two blocks are multilinear forms on the duals of their respective factors.
`toProducts` puts both blocks into Mathlib's indexed tensor products without ordering them.
-/

@[expose] public noncomputable section

open Module TensorProduct

namespace AbstractIndex

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The mixed tensor space with upper slots `U` and lower slots `D`. An upper block takes
covectors, and a lower block takes elements of the double dual. -/
abbrev Tensor (U D : Type*) :=
  ((U → Dual k V) →ₘₗ[k] k) ⊗[k] ((D → Dual k (Dual k V)) →ₘₗ[k] k)

variable [FiniteDimensional k V]

/-- For a finite family of copies of a finite-dimensional vector space over a field, view
its tensor product as multilinear forms on copies of the dual by evaluation in each slot. -/
def asForm (I : Type*) [Finite I] : (⨂[k] _ : I, V) ≃ₗ[k] (I → Dual k V) →ₘₗ[k] k :=
  (PiTensorProduct.congr fun _ : I ↦ evalEquiv k V).trans <|
    (PiTensorProduct.dualDistribEquiv (M := fun _ : I ↦ Dual k V)).trans
      PiTensorProduct.lift.symm

/-- Convert a mixed tensor on a finite-dimensional vector space over a field, with finite
slot sets, to the tensor product of the indexed vector and covector products. -/
def toProducts (U D : Type*) [Finite U] [Finite D] :
    Tensor k V U D ≃ₗ[k] (⨂[k] _ : U, V) ⊗[k] (⨂[k] _ : D, Dual k V) :=
  TensorProduct.congr (asForm k V U).symm (asForm k (Dual k V) D).symm

variable {U D U' D' : Type*} [Finite U] [Finite D] [Finite U'] [Finite D']

/-- A decomposable mixed tensor over a finite-dimensional vector space, with one vector
per upper slot and one covector per lower slot. Both finite slot families may be empty. -/
def word (x : U → V) (y : D → Dual k V) : Tensor k V U D :=
  (toProducts k V U D).symm (PiTensorProduct.tprod k x ⊗ₜ[k] PiTensorProduct.tprod k y)

/-- Rename each upper and lower slot of a mixed tensor by the corresponding bijection.
The vector space is finite-dimensional over a field and both slot sets are finite. -/
def relabel (u : U ≃ U') (d : D ≃ D') : Tensor k V U D ≃ₗ[k] Tensor k V U' D' :=
  (toProducts k V U D).trans <|
    (TensorProduct.congr (PiTensorProduct.reindex k (fun _ ↦ V) u)
      (PiTensorProduct.reindex k (fun _ ↦ Dual k V) d)).trans (toProducts k V U' D').symm

/-- Ordering the two finite sets of slots of a mixed tensor over a finite-dimensional
vector space identifies it with a tensor product of ordinary tensor powers. -/
def ordered {p q : ℕ} (u : Fin p ≃ U) (d : Fin q ≃ D) :
    Tensor k V U D ≃ₗ[k] TensorPower k p V ⊗[k] TensorPower k q (Dual k V) :=
  (toProducts k V U D).trans (TensorProduct.congr (PiTensorProduct.reindex k (fun _ ↦ V) u.symm)
    (PiTensorProduct.reindex k (fun _ ↦ Dual k V) d.symm))

/-- For a finite-dimensional vector space over a field and two finite slot sets, average
the relabellings of `p` distinct upper (left) or lower (right) slots. Weight each by its sign
if `alternating` is true. The normalising factor is the inverse of `p!` in the field; the
map is zero if that factorial vanishes. -/
def average {p : ℕ} (slots : (Fin p ↪ U) ⊕ (Fin p ↪ D)) (alternating : Bool) :
    Tensor k V U D →ₗ[k] Tensor k V U D :=
  (p.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin p),
    let e := Sum.elim (fun i ↦ relabel k V (σ.viaEmbedding i) (Equiv.refl D))
      (fun i ↦ relabel k V (Equiv.refl U) (σ.viaEmbedding i)) slots
    (if alternating then ((Equiv.Perm.sign σ : ℤ) : k) else 1) • e.toLinearMap

/-- With one upper and one lower slot, a mixed tensor on a finite-dimensional vector space
is an endomorphism: the vector tensored with the covector acts by scaling that vector by the
value of the covector on the argument. -/
def asEnd [Subsingleton U] [Subsingleton D] (a : U) (b : D) :
    Tensor k V U D ≃ₗ[k] (V →ₗ[k] V) :=
  (toProducts k V U D).trans <|
    (TensorProduct.congr (PiTensorProduct.subsingletonEquiv (s := fun _ ↦ V) a)
      (PiTensorProduct.subsingletonEquiv (s := fun _ ↦ Dual k V) b)).trans <|
        (TensorProduct.comm k V (Dual k V)).trans (dualTensorHomEquiv k V V)

/-- The Kronecker tensor with one slot of each variance on a finite-dimensional vector space
is the tensor corresponding to its identity endomorphism. -/
def delta [Subsingleton U] [Subsingleton D] (a : U) (b : D) : Tensor k V U D :=
  (asEnd k V a b).symm LinearMap.id

open Classical in
/-- A component of a mixed tensor on a finite-dimensional vector space over a field.
Index the product basis by one basis index per upper slot and one dual basis index per
lower slot. Both slot sets are finite. -/
def component {ι : Type*} [Finite ι] (B : Basis ι k V) (T : Tensor k V U D)
    (i : U → ι) (j : D → ι) : k :=
  let b := (Basis.piTensorProduct fun _ : U ↦ B).tensorProduct
    (Basis.piTensorProduct fun _ : D ↦ B.dualBasis)
  b.repr (toProducts k V U D T) (i, j)

/-- Relabelling a decomposable tensor over a finite-dimensional vector space permutes the
factors by precomposition with the inverse bijections of the finite slot sets. -/
@[simp]
theorem relabel_word (u : U ≃ U') (d : D ≃ D') (x : U → V) (y : D → Dual k V) :
    relabel k V u d (word k V x y) = word k V (x ∘ u.symm) (y ∘ d.symm) := by
  simp [relabel, word, PiTensorProduct.reindex_tprod, Function.comp_def]

/-- In the ordered realization of a decomposable mixed tensor over a finite-dimensional
vector space, the vector and covector families occur in the two specified orders. -/
@[simp]
theorem ordered_word {p q : ℕ} (u : Fin p ≃ U) (d : Fin q ≃ D) (x : U → V)
    (y : D → Dual k V) :
    ordered k V u d (word k V x y) =
      PiTensorProduct.tprod k (x ∘ u) ⊗ₜ[k] PiTensorProduct.tprod k (y ∘ d) := by
  simp [ordered, word, PiTensorProduct.reindex_tprod, Function.comp_def]

/-- Relabelling before ordering a mixed tensor on a finite-dimensional vector space amounts
to pulling both orders back along the corresponding bijections of finite slot sets. -/
theorem ordered_relabel {p q : ℕ} (u : Fin p ≃ U') (d : Fin q ≃ D') (f : U ≃ U')
    (g : D ≃ D') (T : Tensor k V U D) :
    ordered k V u d (relabel k V f g T) = ordered k V (u.trans f.symm) (d.trans g.symm) T := by
  simp only [ordered, relabel, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  generalize toProducts k V U D T = t
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.congr_tmul]
    exact congrArg₂ (TensorProduct.tmul k)
      (PiTensorProduct.reindex_reindex (s := fun _ ↦ V) f u.symm x)
      (PiTensorProduct.reindex_reindex (s := fun _ ↦ Dual k V) g d.symm y)

/-- In any orders of the finite upper and lower slots of a mixed tensor on a finite-dimensional
vector space, averaging over `p` selected slots permutes just those places in the chosen order.
The average has sign weights exactly when `alternating` is true and is zero when `p!` is zero
in the field. -/
theorem ordered_average {m n p : ℕ} (u : Fin m ≃ U) (d : Fin n ≃ D)
    (slots : (Fin p ↪ U) ⊕ (Fin p ↪ D)) (alternating : Bool) (T : Tensor k V U D) :
    ordered k V u d (average k V slots alternating T) =
      (p.factorial : k)⁻¹ • ∑ σ : Equiv.Perm (Fin p),
        (if alternating then ((Equiv.Perm.sign σ : ℤ) : k) else 1) •
          Sum.elim (fun i ↦ ordered k V (u.trans (σ.viaEmbedding i).symm) d T)
            (fun i ↦ ordered k V u (d.trans (σ.viaEmbedding i).symm) T) slots := by
  cases slots <;> cases alternating <;> simp [average, LinearMap.sum_apply, ordered_relabel]

/-- The Kronecker tensor, viewed as an endomorphism of a finite-dimensional vector space,
acts as the identity on every vector. -/
@[simp]
theorem delta_apply [Subsingleton U] [Subsingleton D] (a : U) (b : D) (v : V) :
    asEnd k V a b (delta k V a b) v = v := by
  simp [delta]

/-- Two mixed tensors over a finite-dimensional vector space with the same finite slot sets
are equal exactly when all their components agree in a given basis. -/
theorem eq_iff_component {ι : Type*} [Finite ι] (B : Basis ι k V) (S T : Tensor k V U D) :
    S = T ↔ ∀ i j, component k V B S i j = component k V B T i j := by
  classical
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  apply (toProducts k V U D).injective
  apply ((Basis.piTensorProduct fun _ : U ↦ B).tensorProduct
    (Basis.piTensorProduct fun _ : D ↦ B.dualBasis)).repr.injective
  exact Finsupp.ext fun ij ↦ h ij.1 ij.2

end AbstractIndex
