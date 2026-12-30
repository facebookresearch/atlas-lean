/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Topology.Sets.Opens
public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam
public import Physlib.Mathematics.Calculus.Wirtinger.Coordinate

/-!
# Wirtinger derivatives on the conjugate diagonal

Taking mixed Wirtinger derivatives of a holomorphic function's trace corresponds to taking
holomorphic partial derivatives in the two independent blocks before restriction.
-/

namespace WantedExt.Analysis.ConjugateDiagonalWirtinger

/-- Let $V \subseteq \mathbb C^n \times \mathbb C^n$ be an open connected set meeting the
conjugate diagonal $\delta(z)=(z,\bar z)$, with coordinatewise conjugation. Let $F$ be
holomorphic on $V$ in the independent variables $(Z,\zeta)$ and put $h=F\circ\delta$ on the
open set $U=\delta^{-1}(V)$. For all multi-indices $\alpha,\beta\in\mathbb N_0^n$ and $z\in U$,

$$\partial_z^\alpha\partial_{\bar z}^\beta h(z)=
  (\partial_Z^\alpha\partial_\zeta^\beta F)(z,\bar z).$$

The Wirtinger operators are $(\partial_{x_j}\mp i\partial_{y_j})/2$ for $z_j=x_j+iy_j$,
with the minus sign for the unbarred operator. In each block the coordinates are taken in
increasing order, each repeated as often as its multi-index entry specifies. The point $z$
witnesses that the diagonal meets $V$; connectedness is part of the domain convention, though
the identity is local.

Source: Jiří Lebl, *Tasty Bits of Several Complex Variables*,
v4.5 (December 9, 2026), §3.1, first-order identities and mixed-derivative induction in the proof
of Lemma 3.1.4, printed pp. 106–107; the barred-derivative formula for a complexification is
restated immediately after Proposition 3.1.5, p. 108. -/
theorem_wanted mixedWirtinger_trace {n : ℕ} {V : Set ((Fin n → ℂ) × (Fin n → ℂ))}
    (hV : IsOpen V) (_hconn : IsConnected V) {F : (Fin n → ℂ) × (Fin n → ℂ) → ℂ}
    (hF : ∀ p ∈ V, HasFDerivAt F (fderiv ℂ F p) p) (α β : Fin n → ℕ) :
    let δ := fun z : Fin n → ℂ => (z, star z)
    have hδ : Continuous δ := continuous_id.prodMk continuous_star
    let U : TopologicalSpace.Opens (Fin n → ℂ) := ⟨δ ⁻¹' V, hV.preimage hδ⟩
    let coords (γ : Fin n → ℕ) := (List.finRange n).flatMap fun j => List.replicate (γ j) j
    let e (j : Fin n) : Fin n → ℂ := Pi.single j 1
    let dBar (g : (Fin n → ℂ) → ℂ) (j : Fin n) := Complex.barDerivAlong g (e j)
    let dZ (G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (j : Fin n) := fun p => fderiv ℂ G p (e j, 0)
    let dζ (G : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) (j : Fin n) := fun p => fderiv ℂ G p (0, e j)
    ∀ z ∈ U, (coords α).foldl Physlib.Wirtinger.dWirtingerCoord
      ((coords β).foldl dBar (F ∘ δ)) z = (coords α).foldl dZ ((coords β).foldl dζ F) (δ z)

end WantedExt.Analysis.ConjugateDiagonalWirtinger
