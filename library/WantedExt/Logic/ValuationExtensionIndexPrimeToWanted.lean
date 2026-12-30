/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

namespace WantedExt.Logic.ValuationExtensionIndexPrimeToWanted

/-- **A valuation extension of index prime to $q$.** Let $H_2/H_1$ be a finite field
extension, let $v_1$ be a discrete valuation on $H_1$, and let $q$ be a prime such
that $q\nmid[H_2:H_1]$. There is a valuation $v_2$ on $H_2$ extending $v_1$ for
which $q\nmid[v_2H_2:v_1H_1]$. No separability assumption is needed.

The valuations are specified by their valuation rings $\mathcal O_1$ and
$\mathcal O_2$, with $\mathcal O_1$ a discrete valuation ring. For the inclusion
$i:H_1\hookrightarrow H_2$, extension means $i^{-1}(\mathcal O_2)=\mathcal O_1$.
Since $\mathcal O_2^\times$ is the kernel of the valuation on $H_2^\times$, the
value-group index is $[H_2^\times:\mathcal O_2^\times\,i(H_1^\times)]$.

Source: B. Tyrrell, “Finite undecidability in NIP fields,” *The Journal of Symbolic
Logic* 90(2):509–532 (2025), doi:10.1017/jsl.2023.73; locations in
arXiv:2210.12729v4, §3, Lemma 3.2. -/
theorem_wanted exists_extension_not_dvd_valueGroupIndex
    (H₁ : Type*) (H₂ : Type*) [Field H₁] [Field H₂]
    [Algebra H₁ H₂] [_finite : FiniteDimensional H₁ H₂]
    (O₁ : ValuationSubring H₁) [_discrete : IsDiscreteValuationRing O₁]
    (q : ℕ) (_prime : q.Prime) (_degree : ¬ (q ∣ Module.finrank H₁ H₂)) :
    ∃ O₂ : ValuationSubring H₂,
      (∀ x : H₁, algebraMap H₁ H₂ x ∈ O₂ ↔ x ∈ O₁) ∧
      ¬ (q ∣ ((Units.map O₂.toSubring.subtype.toMonoidHom).range ⊔
        (Units.map (algebraMap H₁ H₂).toMonoidHom).range).index)

end WantedExt.Logic.ValuationExtensionIndexPrimeToWanted
