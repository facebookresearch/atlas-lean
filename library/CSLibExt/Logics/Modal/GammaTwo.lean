/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Modal.DegreeGuardedTransGrid

/-! # The universal frame sentence Γ₂ -/

@[expose] public section

namespace Cslib.Modal

open MathlibExt.Logic.DegreeGuardedTransGridWanted

/-- In the first-order language with equality and one binary relation $R$, $\Gamma_2$ is
the universal closure of $((\deg_{\ge 7}(v) \land vRv) \to G) \land T$, where $T$ and $G$
are the degree-guarded transitivity and grid clauses. The world $v$ is fresh, as are the
witnesses for each degree test. All are universally quantified. If no reflexive world has
seven distinct successors, only $T$ is required; the empty frame satisfies the sentence.

Source: [J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability vs. Finite Satisfiability
in Elementary Modal Logics*, GandALF 2012, EPTCS 96 (§2, p. 144; §5 and §5.1,
p. 150)][michaliszyn2012satisfiability]. -/
def gammaTwo : frameLanguage.Sentence :=
  -- Slots 0–9 belong to T, 10 to v, 11–17 to its witnesses, and 18–29 to G.
  let v : Fin 30 := 10
  let witnesses (i : Fin 7) : Fin 30 := Fin.castAdd 12 (Fin.natAdd 11 i)
  let guard := ramifiedAt v witnesses ⊓ frameRel v v
  let clauses := degreeGuardedClauses.val
  let trans := clauses.1.castLE (show 10 ≤ 30 by decide)
  let grid := clauses.2.liftAt 18 0
  ((guard.imp grid) ⊓ trans).alls

end Cslib.Modal
