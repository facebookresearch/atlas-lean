/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41FiniteQuasigroupVarietyFinitelyBasedRefuted

/-! # A consequence of the finite quasigroup counterexample -/

namespace MathlibExtTest.Algebra
namespace FiniteAlgebraFiniteBasisKourovka2Problem41FiniteQuasigroupVarietyFinitelyBasedRefuted

open MathlibExt.Algebra.FiniteAlgebraFiniteBasisKourovka2Problem41Wanted

/-- Some finite quasigroup has no single identity that implies all its identities. -/
example : ∃ (Q : Type) (_ : Finite Q) (o : QOps Q), o.IsQuasigroup ∧
    ∀ e, o.Satisfies e → ∃ (P : Type) (p : QOps P) (f : QTerm × QTerm),
      p.Satisfies e ∧ o.Satisfies f ∧ ¬ p.Satisfies f := by
  classical
  have hex : ∃ (Q : Type) (_ : Finite Q) (o : QOps Q), o.IsQuasigroup ∧
      ¬ o.FinitelyBased := by
    by_contra h
    apply finiteQuasigroupVarietyFinitelyBased_refuted
    intro Q hQ o ho
    by_contra hB
    exact h ⟨Q, hQ, o, ho, hB⟩
  obtain ⟨Q, hQ, o, ho, hB⟩ := hex
  refine ⟨Q, hQ, o, ho, fun e he => ?_⟩
  by_contra h
  refine hB ⟨{e}, ?_, ?_⟩
  · intro f hf
    rwa [Finset.mem_singleton.mp hf]
  · intro P p hp f hf
    by_contra hpf
    exact h ⟨P, p, f, hp e (Finset.mem_singleton_self e), hf, hpf⟩

end FiniteAlgebraFiniteBasisKourovka2Problem41FiniteQuasigroupVarietyFinitelyBasedRefuted
end MathlibExtTest.Algebra
