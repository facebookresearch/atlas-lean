/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Epistemic.AnnFormulaConnectives
public import Mathlib.Basic.Finite.Defs

/-!
# Public announcement logic with primitive negation and conjunction

The reduction schemes of PAL distinguish the outermost connective. In `AnnFormula`, negation
and conjunction both expand to implications, so it does not give this case split. Here they
are constructors. `PALFormula.toAnnFormula` interprets the syntax in the existing announcement
language, so the basic fragment can reuse its test for the absence of announcements.

## References

* [A. Baltag and B. Renne, *Dynamic Epistemic Logic* (§2.1 and Appendix A)][baltagRenneDEL]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Epistemic

/-- **Formulas of public announcement logic.** Let $P$ be a nonempty set of letters and $A$ a
finite nonempty set of agents. Starting with $p \in P$, form $\neg F$, $F \land G$, $K_a F$
for $a \in A$, and $[F!]G$ for arbitrary formulas $F,G$. Thus announcements can occur on
either side of another announcement. There is no common knowledge operator. The basic modal
fragment excludes announcements at all depths.

In either language, $F \to G$ stands for $\neg(F \land \neg G)$, $F \leftrightarrow G$ for
$(F \to G) \land (G \to F)$, and $\bot$ for $p_0 \land \neg p_0$ with a chosen $p_0 \in P$.

Source: [A. Baltag and B. Renne, *Dynamic Epistemic Logic* (§2.1, grammars (ML) and (PAL),
and Appendix A, Kripke models for modal logic)][baltagRenneDEL] (not read; unverified). -/
inductive PALFormula (Atom Agent : Type*) [Nonempty Atom] [Finite Agent] [Nonempty Agent] where
  | atom (p : Atom)
  | neg (φ : PALFormula Atom Agent)
  | conj (φ ψ : PALFormula Atom Agent)
  | know (a : Agent) (φ : PALFormula Atom Agent)
  | announce (φ ψ : PALFormula Atom Agent)

namespace PALFormula

variable {Atom Agent : Type*} [Nonempty Atom] [Finite Agent] [Nonempty Agent]

abbrev imp (φ ψ : PALFormula Atom Agent) : PALFormula Atom Agent := .neg (.conj φ (.neg ψ))

abbrev iff (φ ψ : PALFormula Atom Agent) : PALFormula Atom Agent := .conj (φ.imp ψ) (ψ.imp φ)

abbrev bot (p₀ : Atom) : PALFormula Atom Agent := .conj (.atom p₀) (.neg (.atom p₀))

-- Expand only the two connectives that are not primitive in `AnnFormula`.
def toAnnFormula : PALFormula Atom Agent → AnnFormula Atom Agent
  | .atom p => .atom p
  | .neg φ => .neg φ.toAnnFormula
  | .conj φ ψ => .conj φ.toAnnFormula ψ.toAnnFormula
  | .know a φ => .know a φ.toAnnFormula
  | .announce φ ψ => .announce φ.toAnnFormula ψ.toAnnFormula

abbrev IsBasic (φ : PALFormula Atom Agent) : Prop := φ.toAnnFormula.IsBasic

end PALFormula

end Cslib.Epistemic
