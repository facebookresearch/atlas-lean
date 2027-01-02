/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.DL.DifferentialDynamicLogicSemantics
public import CSLibExt.Logics.DL.DiscreteFragment

@[expose] public section

namespace WantedExt.Analysis.DiscreteDynamicLogicSoundnessWanted

open Cslib.DL
open MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted

universe u

/-- **Soundness of the discrete dynamic-logic fragment of dL.** In the
relational semantics on real-valued states, each of the following is valid:
$[x:=e]P\leftrightarrow P[e/x]$ for admissible substitution,
$[?Q]P\leftrightarrow(Q\to P)$,
$[\alpha;\beta]P\leftrightarrow[\alpha][\beta]P$,
$[\alpha\cup\beta]P\leftrightarrow([\alpha]P\land[\beta]P)$, and
$[\alpha^*]P\to P$. Moreover, validity of $J\to[\alpha]J$ implies validity
of $J\to[\alpha^*]J$. Validity means truth at every state. Decidable equality
on variables supplies the coordinate updates for assignments and quantifiers.

Source: A. Platzer, *Overview of Logical Foundations of Cyber-Physical Systems*,
arXiv:1910.11232, Figure 2 and Sections 4.1–4.3. -/
theorem_wanted discrete_dynamic_logic_soundness {V : Type u} [_decEq : DecidableEq V] :
    let ev := (differential_dynamic_logic_semantics (V := V)).val
    (∀ (x : V) (e : Term V) (P R : Formula V), AdmissibleSubst x e P R →
      Valid ev (.iff (.box (.assign x e) P) R)) ∧
    (∀ (Q P : Formula V), IsDiscreteFormula Q → IsDiscreteFormula P →
      Valid ev (.iff (.box (.test Q) P) (.imp Q P))) ∧
    (∀ (α β : Program V) (P : Formula V),
      IsDiscreteProgram α → IsDiscreteProgram β → IsDiscreteFormula P →
      Valid ev (.iff (.box (.seq α β) P) (.box α (.box β P)))) ∧
    (∀ (α β : Program V) (P : Formula V),
      IsDiscreteProgram α → IsDiscreteProgram β → IsDiscreteFormula P →
      Valid ev (.iff (.box (.choice α β) P) (.and (.box α P) (.box β P)))) ∧
    (∀ (α : Program V) (P : Formula V), IsDiscreteProgram α → IsDiscreteFormula P →
      Valid ev (.imp (.box (.loop α) P) P)) ∧
    (∀ (α : Program V) (J : Formula V), IsDiscreteProgram α → IsDiscreteFormula J →
      Valid ev (.imp J (.box α J)) → Valid ev (.imp J (.box (.loop α) J)))

end WantedExt.Analysis.DiscreteDynamicLogicSoundnessWanted
