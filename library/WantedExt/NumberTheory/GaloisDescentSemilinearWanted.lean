/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.TensorProduct.Basic

@[expose] public section

/-!
# Galois descent for semilinear actions

Galois descent for finite-dimensional vector spaces with a semilinear action of the Galois group
of a Galois extension, finite or infinite, whose vectors have open stabilizers (O. Brinon and
B. Conrad, *CMI summer school notes on p-adic Hodge theory*, (2.4.3)), and Hilbert's Theorem 90
for $\mathrm{GL}_n$ over a finite Galois extension (J.-M. Fontaine and Y. Ouyang, *Theory of
p-adic Galois Representations*, Theorem 1.114 (3)).
-/

namespace WantedExt.NumberTheory.GaloisDescentSemilinearWanted

open scoped TensorProduct

/-- **Galois descent for semilinear actions** (Brinon–Conrad, *CMI summer school notes on p-adic
Hodge theory*, preliminary version, 2009, (2.4.3), p. 20). Let $L/K$ be a Galois extension of
fields, finite or infinite, and $G = \mathrm{Gal}(L/K)$ with its Krull topology. Let $W$ be a
finite-dimensional $L$-vector space, viewed as a $K$-vector space by restriction of scalars, with
an action of $G$ by additive maps that is semilinear, $g(aw) = g(a)\,g(w)$ for $g \in G$, $a \in L$
and $w \in W$, and such that every $w \in W$ has an open stabilizer in $G$. Then the invariants
$W^G = \{w \in W : g(w) = w \text{ for all } g \in G\}$ form a $K$-subspace of $W$, and the natural
$L$-linear map $L \otimes_K W^G \to W$, $a \otimes w \mapsto aw$, is bijective. -/
theorem_wanted galoisDescent_semilinear {K L W : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W]
    [FiniteDimensional L W] [DistribMulAction (L ≃ₐ[K] L) W]
    (hsl : ∀ (g : L ≃ₐ[K] L) (a : L) (w : W), g • a • w = (g • a) • g • w)
    (hopen : ∀ w : W, IsOpen (MulAction.stabilizer (L ≃ₐ[K] L) w : Set (L ≃ₐ[K] L))) :
    ∃ V : Submodule K W, (V : Set W) = {w | ∀ g : L ≃ₐ[K] L, g • w = w} ∧
      Function.Bijective (V.subtype.liftBaseChange L)

/-- **Hilbert's Theorem 90 for $\mathrm{GL}_n$** (Fontaine–Ouyang, *Theory of p-adic Galois
Representations*, Theorem 1.114 (3), p. 45, finite case). Let $L/K$ be a finite Galois extension
of fields, $G = \mathrm{Gal}(L/K)$, and $n$ a natural number (the case $n = 0$, where
$\mathrm{GL}_0(L)$ is trivial, included). Every map $A \colon G \to \mathrm{GL}_n(L)$ with
$A(\sigma\tau) = A(\sigma)\,\sigma(A(\tau))$ for all $\sigma, \tau \in G$, where $\sigma$ acts on a
matrix entrywise, has the form $A(\sigma) = B\,\sigma(B)^{-1}$ for some $B \in \mathrm{GL}_n(L)$;
that is, $H^1(G, \mathrm{GL}_n(L)) = 1$. -/
theorem_wanted hilbert90_generalLinearGroup {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (n : ℕ) (A : (L ≃ₐ[K] L) → GL (Fin n) L)
    (hA : ∀ σ τ : L ≃ₐ[K] L,
      A (σ * τ) = A σ * Matrix.GeneralLinearGroup.map (σ : L →+* L) (A τ)) :
    ∃ B : GL (Fin n) L, ∀ σ : L ≃ₐ[K] L,
      A σ = B * (Matrix.GeneralLinearGroup.map (σ : L →+* L) B)⁻¹

end WantedExt.NumberTheory.GaloisDescentSemilinearWanted
