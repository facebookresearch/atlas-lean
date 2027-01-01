/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleAutomorphismsLift

/-!
# Tests for lifting automorphisms of free soluble groups

The relation "`ψ` induces `φ`" in the statement is the intended one: it determines `φ`, the identity
induces the identity, and inner automorphisms induce inner automorphisms. So the failure to lift
comes from the automorphism, not from the encoding.
-/

namespace MathlibExtTest.GroupTheory.FreeSolubleAutomorphismsLift

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)
open MathlibExt.GroupTheory.FreeSolubleAutomorphismsKourovka5Problem49Wanted

/-- `ψ` induces `φ`, as in the statement. -/
private def Induces {m n : ℕ} (ψ : MulAut (FreeSolubleGroup m (n + 1)))
    (φ : MulAut (FreeSolubleGroup m n)) : Prop :=
  ∀ u v : FreeGroup (Fin m), ψ (QuotientGroup.mk u) = QuotientGroup.mk v →
    φ (QuotientGroup.mk u) = QuotientGroup.mk v

private theorem mk_eq_mk {m n : ℕ} {u v : FreeGroup (Fin m)}
    (h : (QuotientGroup.mk u : FreeSolubleGroup m (n + 1)) = QuotientGroup.mk v) :
    (QuotientGroup.mk u : FreeSolubleGroup m n) = QuotientGroup.mk v :=
  QuotientGroup.eq.mpr (Subgroup.derivedSeries_antitone _ n.le_succ (QuotientGroup.eq.mp h))

-- An automorphism induces at most one automorphism.
example {m n : ℕ} {ψ : MulAut (FreeSolubleGroup m (n + 1))} {φ φ' : MulAut (FreeSolubleGroup m n)}
    (h : Induces ψ φ) (h' : Induces ψ φ') : φ = φ' := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H u =>
    obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (ψ (QuotientGroup.mk u))
    rw [h u v hv.symm, h' u v hv.symm]

-- The identity induces the identity.
example (m n : ℕ) : Induces (1 : MulAut (FreeSolubleGroup m (n + 1))) 1 := fun _ _ h => mk_eq_mk h

-- Conjugation by a word induces conjugation by the same word, so inner automorphisms lift.
example (m n : ℕ) (w : FreeGroup (Fin m)) :
    Induces (MulAut.conj (QuotientGroup.mk w : FreeSolubleGroup m (n + 1)))
      (MulAut.conj (QuotientGroup.mk w)) :=
  fun u _ h => mk_eq_mk (u := w * u * w⁻¹) h

-- The theorem with its quantifiers unfolded: some automorphism is induced by none.
example : ∃ (m n : ℕ) (φ : MulAut (FreeSolubleGroup m n)),
    ∀ ψ : MulAut (FreeSolubleGroup m (n + 1)), ¬ Induces ψ φ := by
  by_contra! h
  exact freeSolubleAutomorphismsLift_refuted h

end MathlibExtTest.GroupTheory.FreeSolubleAutomorphismsLift
