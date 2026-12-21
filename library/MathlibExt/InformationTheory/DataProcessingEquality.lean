/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

namespace InformationTheory

/-- **Equality in data processing.** For a finite Markov chain $X\to Y\to Z$, the loss
$I(X;Y)-I(X;Z)$ equals $I(X;Y\mid Z)$ in bits. The loss is zero exactly when $X\to Z\to Y$
is also a Markov chain, equivalently when the conditional-independence factorization holds
at every atom. This characterization includes conditioning values of probability zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §3.4, Theorem 3.7(b)–(c), pp. 51–52, especially (3.12), specialized
to finite alphabets.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem finiteMutualInformation_dataProcessing_equality {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] (p : PMF (X × Y × Z))
    (h : finiteConditionalMutualInformation (p.map fun t => (t.1,t.2.2,t.2.1)) = 0) :
    let iXY := finiteMutualInformation (p.map fun t => (t.1,t.2.1))
    let iXZ := finiteMutualInformation (p.map fun t => (t.1,t.2.2))
    iXY - iXZ = finiteConditionalMutualInformation p ∧
      (iXY = iXZ ↔ ∀ x y z, p (x,y,z) * (p.map fun t => t.2.2) z =
        (p.map fun t => (t.1,t.2.2)) (x,z) * (p.map fun t => t.2) (y,z)) := by
  let e := (Equiv.refl X).prodCongr (Equiv.prodComm Y Z)
  have hinv : finiteMutualInformation (p.map e) = finiteMutualInformation p := by
    rw [finiteMutualInformation_eq, finiteMutualInformation_eq, PMF.map_comp, PMF.map_comp,
      shannonEntropy_map_equiv]
    change shannonEntropy (p.map Prod.fst) +
      shannonEntropy (p.map ((Equiv.prodComm Y Z) ∘ Prod.snd))
      - shannonEntropy p = _
    rw [shannonEntropy_map_equiv_comp]
  have h1 := finiteMutualInformation_chain_rule (p.map e)
  change finiteConditionalMutualInformation (p.map e) = 0 at h
  rw [hinv, h, add_zero, PMF.map_comp] at h1
  change finiteMutualInformation p = finiteMutualInformation (p.map fun t => (t.1,t.2.1)) at h1
  have h2 := finiteMutualInformation_chain_rule p
  dsimp only
  constructor
  · linarith
  · rw [← finiteConditionalMutualInformation_eq_zero_iff]
    constructor <;> intro he <;> linarith

end InformationTheory
