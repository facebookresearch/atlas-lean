/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10

/-!
# Soluble groups with a splitting automorphism of prime order, with fixed points allowed

A soluble group, finite or infinite, is nilpotent if it has an automorphism `φ` of prime order `p`
that makes each product `g * φ g * ⋯ * φ^(p-1) g` trivial. Problem 1.10 of the Kourovka Notebook
asks about automorphisms that fix only the identity; this condition is not needed. The proof is that
of `MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10`, whose lemma
`isNilpotent_of_derivedSeries_eq_bot` does not use the condition.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified). UnsolvedMath record UM-00700008 (`KOU-1.10`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted

/--
**Soluble groups with a splitting automorphism of prime order are nilpotent.** Let $G$ be a soluble
group, finite or infinite, and let $\varphi$ be an automorphism of $G$ of prime order $p$ that
satisfies $g\,\varphi(g)\,\varphi^2(g) \cdots \varphi^{p-1}(g) = 1$ for every $g \in G$. Then $G$ is
nilpotent. Nothing is assumed about the elements that $\varphi$ fixes. The case in which $\varphi$
fixes only the identity is Kourovka Problem 1.10.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.10 (Yu. M.
Gorchakov) (not read; unverified); resolution: E. I. Khukhro, Algebra and Logic 17 (1978), 402-406
(not read; unverified); E. I. Khukhro, Algebra and Logic 19 (1980), 77-84 (not read; unverified).
-/
public theorem splittingAutSolubleNilpotent_holds : splittingAutSolubleNilpotent := by
  rintro G _ p φ hp - hφ ⟨n, hn⟩
  refine isNilpotent_of_derivedSeries_eq_bot hp n φ.toMonoidHom (fun g => ?_) hn
  have hpow (i : ℕ) : ⇑(φ ^ i) = φ^[i] := hom_coe_pow _ rfl (fun _ _ => rfl) φ i
  simpa [partialProd, hpow] using hφ g

end MathlibExt.GroupTheory.SplittingAutomorphismSolubleNilpotentKourovka1Problem10Wanted
