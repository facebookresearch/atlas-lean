/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Shortened Reed–Muller codes for the fifteen-qubit code

On the fifteen nonzero points of $\mathbb{F}_2^4$, the four coordinate words span $L_1$.
Adjoining the six products of distinct coordinate words gives $L_2$. The target concerns
the duals and weights of these codes, including the weights of coordinatewise products
$uv$ for $u \in L_1$ and $v$ in $L_1$ or $L_2^\perp$.
-/

namespace Cslib.CodingTheory.ReedMuller

/-- **Weights and duals of the shortened Reed–Muller codes of length fifteen.**
Index binary words by the nonzero points of $\mathbb{F}_2^4$. Let $X_i$ be the word giving
coordinate $i$ at each point. Let $L_1$ be the binary span of the four $X_i$, and $L_2$ the
span of those words together with $X_i X_j$ for $i < j$. Products are coordinatewise.
Write $R$ for the span of the all-ones word and take duals for the binary dot product.

Every word of $L_1$ has Hamming weight divisible by $8$, and every word of $L_2$ has even
weight. The duals are the direct sums $L_1^\perp = L_2 \oplus R$ and
$L_2^\perp = L_1 \oplus R$. For every $u \in L_1$, the weight of $uv$ is divisible by $4$
both for every $v \in L_1$ and for every $v \in L_2^\perp$.

Source: ATLAS, *Weights in the shortened Reed–Muller codes of the fifteen-qubit code*,
opening definitions and items 1–5 (article `af_545a109f6fbb1c8c2b9993e3`). -/
public theorem_wanted fifteen_qubit_weights_and_duals :
    let P := {x : Fin 4 → ZMod 2 // x ≠ 0}
    let X : Fin 4 → P → ZMod 2 := fun i x ↦ x.val i
    let L₁ : LinearCode (ZMod 2) P := Submodule.span (ZMod 2) (Set.range X)
    let L₂ : LinearCode (ZMod 2) P := L₁ ⊔ Submodule.span (ZMod 2)
      {w | ∃ i j : Fin 4, i < j ∧ w = X i * X j}
    let R : LinearCode (ZMod 2) P := Submodule.span (ZMod 2) {1}
    (∀ u ∈ L₁, 8 ∣ hammingNorm u) ∧
    (∀ v ∈ L₂, 2 ∣ hammingNorm v) ∧
    (L₁.dual = L₂ ⊔ R ∧ Disjoint L₂ R) ∧
    (L₂.dual = L₁ ⊔ R ∧ Disjoint L₁ R) ∧
    (∀ u ∈ L₁, ∀ v ∈ L₁, 4 ∣ hammingNorm (u * v)) ∧
    (∀ u ∈ L₁, ∀ v ∈ L₂.dual, 4 ∣ hammingNorm (u * v))

end Cslib.CodingTheory.ReedMuller
