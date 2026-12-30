/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.PauliGroup
public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section

namespace Cslib.CodingTheory

open scoped Matrix

/-- **Pauli strings and the Pauli group modulo `i`.** For any number `n` of qubits, including
zero, construct the subgroup of `PauliGroup n` with even phase exponent. Here “modulo `i`”
retains the sign: for `s ∈ 𝔽₂` and `a, b ∈ 𝔽₂ⁿ`, the triples `(s, a, b)` parametrise the
subgroup bijectively by `(2s, a, b)`, with matrix `(-1)^s X^a Z^b`. For `z ∈ 𝔽₂ⁿ`, `X^a`
sends the basis vector `|z⟩` to `|z + a⟩` and `Z^b` multiplies it by `(-1)^(b · z)`.
The products `X^a Z^b` are real unitary matrices and `Z^b X^a = (-1)^(a · b) X^a Z^b`.

The triples multiply by adding coordinates and adding the bilinear cocycle `b · a'` to the
sign bit, where `a'` is the second factor's shift. This gives a Heisenberg group of order
`2^(2n+1)`: forgetting the sign is a central extension of the pairs `(a, b)` by the sign
bits `s ↦ (s, 0, 0)`, with the central sign `-1 = (1, 0, 0)` squaring to the identity.

Source: [A. Natarajan and T. Vidick, *A quantum linearity test for robustly verifying entanglement*
(arXiv:1610.03574, Theorems 13 and 14)][natarajanVidick2017linearity] (not read; unverified).
This credit for the braiding relations follows the ATLAS page `pauli-braiding-test.md`;
the signed group law is the displayed product on `pauli-group-modulo-i.md`. -/
public def_wanted pauliGroupModI (n : ℕ) :
    let V := Fin n → ZMod 2
    let ket (z : V) : V → ℂ := Pi.single z 1
    let dot : LinearMap.BilinForm (ZMod 2) V := dotProductBilin (ZMod 2) (ZMod 2)
    Σ H : Subgroup (PauliGroup n), Σ e : (ZMod 2 × V × V) ≃ H,
      { E : GroupExtension (Multiplicative (ZMod 2)) H (Multiplicative (V × V)) //
        (∀ (s : ZMod 2) (a b : V),
          (e (s, a, b)).val = ⟨2 * (s.val : ZMod 4), a, b⟩ ∧
          (e (s, a, b)).val.toMatrix = CSS.sign s • CSS.pauli a b) ∧
        (∀ (s t : ZMod 2) (a b a' b' : V),
          e (s, a, b) * e (t, a', b') = e (s + t + dot b a', a + a', b + b')) ∧
        (∀ s, E.inl (Multiplicative.ofAdd s) = e (s, 0, 0)) ∧
        (∀ s a b, E.rightHom (e (s, a, b)) = Multiplicative.ofAdd (a, b)) ∧
        E.inl.range ≤ Subgroup.center H ∧
        e (1, 0, 0) ^ 2 = 1 ∧ Nat.card H = 2 ^ (2 * n + 1) ∧
        (∀ a z : V, CSS.pauli a 0 *ᵥ ket z = ket (z + a)) ∧
        (∀ b z : V, CSS.pauli 0 b *ᵥ ket z = CSS.sign (dot b z) • ket z) ∧
        ∀ a b : V,
          CSS.pauli a 0 * CSS.pauli 0 b = CSS.pauli a b ∧
          CSS.pauli 0 b * CSS.pauli a 0 = CSS.sign (dot a b) • CSS.pauli a b ∧
          CSS.pauli a b ∈ Matrix.unitaryGroup V ℂ ∧
          ∀ u v, (CSS.pauli a b u v).im = 0 }

end Cslib.CodingTheory
