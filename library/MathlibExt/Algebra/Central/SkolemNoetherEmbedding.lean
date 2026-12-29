/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Central.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import MathlibExt.Algebra.Central.SkolemNoether

/-!
# Skolem–Noether theorem for embeddings

Two algebra maps from a simple algebra into a finite-dimensional central simple algebra over a
field are conjugate by a unit.

`MathlibExt.Algebra.Central.SkolemNoether.skolem_noether` is the case of the automorphisms of the
central simple algebra.
-/

open TensorProduct

public section

namespace MathlibExt.Algebra.Central.SkolemNoetherEmbedding

variable {K R V : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]

/-- `V` viewed as an `R`-module through an algebra map `Φ : R → End_K V`. -/
private def Via (_Φ : R →ₐ[K] Module.End K V) : Type _ := V

/-- The additive group structure of `Via Φ` is that of `V`. -/
private instance instAddCommGroupVia (Φ : R →ₐ[K] Module.End K V) : AddCommGroup (Via Φ) :=
  inferInstanceAs (AddCommGroup V)

/-- The `K`-module structure of `Via Φ` is that of `V`. -/
private instance instModuleVia (Φ : R →ₐ[K] Module.End K V) : Module K (Via Φ) :=
  inferInstanceAs (Module K V)

/-- `Via Φ` is an `R`-module through `Φ`. -/
private instance instModuleViaAlg (Φ : R →ₐ[K] Module.End K V) : Module R (Via Φ) :=
  Module.compHom V Φ.toRingHom

/-- The action of `R` on `Via Φ`. -/
private theorem via_smul (Φ : R →ₐ[K] Module.End K V) (r : R) (v : Via Φ) :
    r • v = (Φ r (v : V) : Via Φ) := rfl

/-- Scalars from `K` and from `R` act compatibly on `Via Φ`. -/
private instance instIsScalarTowerVia (Φ : R →ₐ[K] Module.End K V) :
    IsScalarTower K R (Via Φ) where
  smul_assoc c r v := by
    rw [via_smul, via_smul, map_smul]
    rfl

/-- Two representations of a finite-dimensional simple algebra on the same finite-dimensional space
are equivalent. -/
private theorem exists_intertwining [FiniteDimensional K R] [IsSimpleRing R] [FiniteDimensional K V]
    (Φ₁ Φ₂ : R →ₐ[K] Module.End K V) :
    ∃ T : V ≃ₗ[K] V, ∀ (r : R) (v : V), T (Φ₁ r v) = Φ₂ r (T v) := by
  have : IsArtinianRing R := IsArtinianRing.of_finite K R
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule R R
  have h1 : IsIsotypicOfType R (Via Φ₁) S :=
    (IsSimpleRing.isIsotypic R R).isIsotypicOfType (Via Φ₁) S
  have h2 : IsIsotypicOfType R (Via Φ₂) S :=
    (IsSimpleRing.isIsotypic R R).isIsotypicOfType (Via Φ₂) S
  have : FiniteDimensional K (Via Φ₁) := inferInstanceAs (FiniteDimensional K V)
  have : FiniteDimensional K (Via Φ₂) := inferInstanceAs (FiniteDimensional K V)
  have : Module.Finite R (Via Φ₁) := Module.Finite.of_restrictScalars_finite K R (Via Φ₁)
  have : Module.Finite R (Via Φ₂) := Module.Finite.of_restrictScalars_finite K R (Via Φ₂)
  obtain ⟨n₁, ⟨e₁⟩⟩ := h1.linearEquiv_fun
  obtain ⟨n₂, ⟨e₂⟩⟩ := h2.linearEquiv_fun
  have hd (n : ℕ) (Φ : R →ₐ[K] Module.End K V) (e : Via Φ ≃ₗ[R] (Fin n → S)) :
      Module.finrank K V = n * Module.finrank K S := by
    have h := (e.restrictScalars K).finrank_eq
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h
    exact h
  have hS0 : 0 < Module.finrank K S := by
    have : Nontrivial S := IsSimpleModule.nontrivial R S
    have : FiniteDimensional K S := FiniteDimensional.finiteDimensional_submodule
      (S.restrictScalars K)
    exact Module.finrank_pos
  have hn : n₁ = n₂ := by
    have h := (hd n₁ Φ₁ e₁).symm.trans (hd n₂ Φ₂ e₂)
    exact Nat.eq_of_mul_eq_mul_right hS0 h
  subst hn
  let T : Via Φ₁ ≃ₗ[R] Via Φ₂ := e₁.trans e₂.symm
  refine ⟨T.restrictScalars K, fun r v => ?_⟩
  exact T.map_smul r v

/-- **Skolem–Noether theorem for embeddings.** Let `K` be a field, `A` a finite-dimensional central
simple `K`-algebra and `B` a simple `K`-algebra. Any two `K`-algebra maps `f, g : B → A` are
conjugate by a unit of `A`: there is `u ∈ Aˣ` with `g b = u * f b * u⁻¹` for all `b ∈ B`. (Such
maps are injective, so `B` is finite-dimensional as soon as one exists.)

This is the general form of the theorem that every automorphism of `A` is inner; formalized here.

Source: T. Skolem, Zur Theorie der assoziativen Zahlensysteme, Skrifter Vidensk. Kristiania I
(1927), no. 12; E. Noether, Nichtkommutative Algebra, Math. Z. 37 (1933), 514-541, DOI
10.1007/BF01474591. -/
theorem exists_unit_conj {A B : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A]
    [Algebra.IsCentral K A] [IsSimpleRing A] [Ring B] [Algebra K B] [IsSimpleRing B]
    (f g : B →ₐ[K] A) :
    ∃ u : Aˣ, ∀ b : B, g b = u * f b * ↑u⁻¹ := by
  have : FiniteDimensional K B :=
    Module.Finite.of_injective f.toLinearMap (RingHom.injective f.toRingHom)
  have : IsSimpleRing (Aᵐᵒᵖ ⊗[K] B) :=
    MathlibExt.Algebra.Central.SkolemNoether.isSimpleRing_tensorProduct
  let ρ : Aᵐᵒᵖ →ₐ[K] Module.End K A := Algebra.lsmul K K A
  have hρ (a x : A) : ρ (MulOpposite.op a) x = x * a := rfl
  let Φ (h : B →ₐ[K] A) : Aᵐᵒᵖ ⊗[K] B →ₐ[K] Module.End K A :=
    Algebra.TensorProduct.lift ρ ((Algebra.lmul K A).comp h) (fun a b => by
      refine LinearMap.ext fun x => ?_
      change ρ a (h b * x) = h b * ρ a x
      induction a using MulOpposite.rec' with
      | _ a => rw [hρ, hρ, mul_assoc])
  have hΦ (h : B →ₐ[K] A) (a : A) (b : B) (x : A) :
      Φ h (MulOpposite.op a ⊗ₜ b) x = h b * x * a := by
    change (ρ (MulOpposite.op a) * (Algebra.lmul K A) (h b)) x = h b * x * a
    rw [mul_apply_eq_comp, hρ]
    rfl
  obtain ⟨T, hT⟩ := exists_intertwining (Φ f) (Φ g)
  have hR (a x : A) : T (x * a) = T x * a := by
    have h := hT (MulOpposite.op a ⊗ₜ 1) x
    rwa [hΦ, hΦ, map_one, map_one, one_mul, one_mul] at h
  have hL (b : B) (x : A) : T (f b * x) = g b * T x := by
    have h := hT (MulOpposite.op 1 ⊗ₜ b) x
    rwa [hΦ, hΦ, mul_one, mul_one] at h
  set u : A := T 1 with hu
  have hTu (x : A) : T x = u * x := by
    have h := hR x 1
    rwa [one_mul] at h
  have hcomm (b : B) : u * f b = g b * u := by
    rw [← hTu, ← mul_one (f b), hL]
  obtain ⟨v, hv⟩ := T.surjective 1
  have huv : u * v = 1 := by rw [← hTu, hv]
  have hvu : v * u = 1 := by
    apply T.injective
    rw [hTu, hTu, ← mul_assoc, huv, one_mul, mul_one]
  refine ⟨⟨u, v, huv, hvu⟩, fun b => ?_⟩
  change g b = u * f b * v
  rw [hcomm, mul_assoc, huv, mul_one]

end MathlibExt.Algebra.Central.SkolemNoetherEmbedding
