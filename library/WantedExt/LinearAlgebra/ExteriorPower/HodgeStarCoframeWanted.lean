/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Orientation
public import MathlibExt.LinearAlgebra.ExteriorPower.HodgeStarEuclidean

/-! # The Euclidean Hodge star on covectors -/

@[expose] public section

open Module exteriorPower
open scoped InnerProductSpace

namespace MathlibExt.LinearAlgebra.HodgeStarEuclidean

/-- **Hodge star in a positive orthonormal coframe.** Let $E = \mathbb R^n$ have its standard
metric and orientation. Write $x^\flat = \langle x,-\rangle$ and give $E^*$ the dual metric
$B(\phi,\psi) = \phi(\psi^\sharp)$, where $\sharp$ inverts $\flat$. Let $\theta$ be dual to a
positively oriented orthonormal basis of $E$. Form $\theta^I$ by wedging the coframe elements
indexed by $I$ in increasing order, with empty wedge $1$. Write $\omega$ for the full wedge
and use any volume isomorphism $v$ with $v(\omega)=1$ to define the algebraic star on $E^*$.

The star exchanges $1$ and $\omega$, including for $n=0$. For $k+l=n$ and a $k$-subset $I$
of the coframe indices, it sends $\theta^I$ to $\theta^{I^c}$ times the sign of listing $I$
before $I^c$, each in increasing order. For all $\alpha,\beta\in\bigwedge^k E^*$, the wedge
$\alpha\wedge\star\beta$ is $B_k(\alpha,\beta)\,\omega$, with $B_k$ the induced determinant
pairing. The inverse of the star from degree $l$ to $k$ acts on degree $k$ as $(-1)^{kl}\star$.

For $n=m+1$ and any $m$ vectors $x_i$, there is a vector $z$ with
$\langle z,y\rangle=\det(x_1,\ldots,x_m,y)$ in standard coordinates for every $y$.
On the ordered wedge of the $x_i^\flat$, the forward star gives $z^\flat$ and the inverse
star gives $(-1)^m z^\flat$, identifying degree one with $E^*$.

Source: [R. Sjamaar, *Manifolds and Differential Forms* (§2.4, pp. 24–25 and Exercise 2.17(i),
(iii), p. 29)][sjamaar2017manifolds] (not read; unverified).

Source: [F. Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*
(§1.11, (23) and Exercise E.20 B(3)–(5))][paulin2025agregation] (not read; unverified). -/
public theorem_wanted hodgeStar_coframe (n : ℕ) :
    let E := EuclideanSpace ℝ (Fin n)
    let M := Dual ℝ E
    let std := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let flat : E ≃ₗ[ℝ] M := LinearEquiv.ofBijective (innerₗ E) bijective_innerₗ
    let B : LinearMap.BilinForm ℝ M := flat.symm.dualMap.toLinearMap
    ∀ e : OrthonormalBasis (Fin n) ℝ E, e.toBasis.orientation = std.orientation →
    let θ := e.toBasis.dualBasis
    let ω := θ.topVector
    ∀ v : ⋀[ℝ]^(finrank ℝ M) M ≃ₗ[ℝ] ℝ, v ω = 1 →
    let hd : finrank ℝ M = n := by rw [finrank_eq_card_basis θ, Fintype.card_fin]
    let S {k l : ℕ} (h : k + l = finrank ℝ M) := hodgeStar B flat.symm.dualMap.bijective v h
    S (Nat.zero_add _) 1 = ω ∧ S (Nat.add_zero _) ω = 1 ∧
    (∀ (k l : ℕ) (h : k + l = finrank ℝ M),
      let h' := (Nat.add_comm l k).trans h
      (∀ I : Set.powersetCard (Fin n) k,
        S h (θ.exteriorPower k I) = ((Set.powersetCard.sign I : ℤ) : ℝ) •
          θ.exteriorPower l (Set.powersetCard.compl (h'.trans (finrank_eq_card_basis θ)) I)) ∧
      (∀ α β : ⋀[ℝ]^k M, (wedge ℝ M k l α (S h β) : ExteriorAlgebra ℝ M) =
        B.exteriorPower k α β • (ω : ExteriorAlgebra ℝ M)) ∧
      ∀ α : ⋀[ℝ]^k M, (S h').symm α = (-1 : ℝ) ^ (k * l) • S h α) ∧
    ∀ (m : ℕ) (h : m + 1 = finrank ℝ M) (x : Fin m → E),
      let α := ιMulti ℝ m (flat ∘ x)
      ∃ z : E, (∀ y : E, ⟪z, y⟫_ℝ =
        std.det (Fin.snoc (α := fun _ => E) x y ∘ (finCongr (h.trans hd)).symm)) ∧
        oneEquiv ℝ M (S h α) = flat z ∧
        oneEquiv ℝ M ((S ((Nat.add_comm 1 m).trans h)).symm α) = (-1 : ℝ) ^ m • flat z

end MathlibExt.LinearAlgebra.HodgeStarEuclidean
