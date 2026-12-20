/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NominalAutomata
public import CSLibExt.Computability.Decidability.Basic

/-!
# Nominal automata and residual nominal automata: wanted results

Nominal automata, their languages, the deterministic, residual and non-guessing ones, and the
finite representations (`Cslib.Automata.EncodedNominalAutomaton`) by which automata are given as
inputs to multi-stack machines are defined in `CSLibExt.Computability.Automata.NominalAutomata`.
This file states, over a countably infinite set of atoms:

* `Cslib.Nominal.EncodedOrbitFiniteSet.exists_equiv_carrier` and
  `Cslib.Automata.NominalAutomaton.exists_encodedNominalAutomaton`: orbit-finite nominal sets, and
  nominal automata, have finite representations;
* `Cslib.Automata.NominalAutomaton.exists_languages_isDeterministic_ssubset`: nondeterministic
  nominal automata accept more languages than deterministic ones;
* `Cslib.Automata.EncodedNominalAutomaton.not_tm2Decidable_universal` and
  `Cslib.Automata.EncodedNominalAutomaton.not_tm2Decidable_universal_of_isNonGuessing`:
  universality is undecidable, even for non-guessing automata;
* `Cslib.Automata.EncodedNominalAutomaton.tm2Decidable_universal_of_isResidual`: universality of
  residual automata is decidable.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib

open Nominal Automata Decidability

namespace Nominal.EncodedOrbitFiniteSet

/-- **Orbit-finite sets over the equality atoms are finitely representable.** Let $\mathbb{A}$ be a
countably infinite set of atoms. For every orbit-finite nominal set $X$ there are a list $s$ of
encoded orbits and a bijection $e$ from $X$ onto the set of $s$ that is equivariant:
$e(\pi x) = \pi e(x)$ for every finite permutation $\pi$ and every $x \in X$.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Section 2.1 (nominal
sets). The source states that orbit-finite sets are finitely representable, citing other work; it
does not prove it or fix a representation, and the representation by encoded orbits is chosen
here. -/
public theorem_wanted exists_equiv_carrier :
    ∀ {Atom : Type*} [DecidableEq Atom] [Infinite Atom] [Countable Atom] {X : Type*}
      [MulAction (FinPerm Atom) X] [NominalSet Atom X],
      OrbitFinite (FinPerm Atom) Atom (Set.univ : Set X) →
        ∃ (s : EncodedOrbitFiniteSet) (e : X ≃ s.Carrier Atom),
          ∀ (π : FinPerm Atom) (x : X), e (π • x) = π • e x

end Nominal.EncodedOrbitFiniteSet

namespace Automata.NominalAutomaton

/-- **Nominal automata are given by finite representations.** Let $\mathbb{A}$ be a countably
infinite set of atoms. For every nondeterministic nominal automaton
$\mathcal{A} = (\Sigma, Q, I, F, \delta)$ there are an encoded nominal automaton $c$, denoting the
nominal automaton $(\Sigma_c, Q_c, I_c, F_c, \delta_c)$, and bijections
$e_\Sigma : \Sigma \to \Sigma_c$ and $e_Q : Q \to Q_c$ such that
$e_\Sigma(\pi a) = \pi e_\Sigma(a)$ and $e_Q(\pi q) = \pi e_Q(q)$ for every finite permutation
$\pi$, and for all
$q, q' \in Q$ and $a \in \Sigma$: $e_Q(q) \in I_c \iff q \in I$, $e_Q(q) \in F_c \iff q \in F$, and
$(e_Q(q), e_\Sigma(a), e_Q(q')) \in \delta_c \iff (q, a, q') \in \delta$.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Section 2.1 (nominal
sets), Definition 2.4 (nominal automata). The source states that orbit-finite sets are finitely
representable, citing other work; it does not prove it or fix a representation, and the
encoding is chosen here. -/
public theorem_wanted exists_encodedNominalAutomaton :
    ∀ {Atom : Type*} [DecidableEq Atom] [Infinite Atom] [Countable Atom] {Sym Q : Type*}
      [MulAction (FinPerm Atom) Sym] [NominalSet Atom Sym] [MulAction (FinPerm Atom) Q]
      [NominalSet Atom Q] (𝒜 : NominalAutomaton Atom Sym Q),
      ∃ (c : EncodedNominalAutomaton) (eSym : Sym ≃ c.alphabet.Carrier Atom)
        (eQ : Q ≃ c.states.Carrier Atom),
        (∀ (π : FinPerm Atom) (a : Sym), eSym (π • a) = π • eSym a) ∧
        (∀ (π : FinPerm Atom) (q : Q), eQ (π • q) = π • eQ q) ∧
        (∀ q : Q, eQ q ∈ (c.toNominalAutomaton Atom).initial ↔ q ∈ 𝒜.initial) ∧
        (∀ q : Q, eQ q ∈ (c.toNominalAutomaton Atom).final ↔ q ∈ 𝒜.final) ∧
        ∀ (q : Q) (a : Sym) (q' : Q),
          (eQ q, eSym a, eQ q') ∈ (c.toNominalAutomaton Atom).transitions ↔
            (q, a, q') ∈ 𝒜.transitions

/-- **Nondeterministic nominal automata accept more languages than deterministic ones.** Let
$\mathbb{A}$ be a countably infinite set of atoms. There is an orbit-finite nominal alphabet
$\Sigma$ over which the set of languages accepted by deterministic nominal automata is a strict
subset of the set of languages accepted by nondeterministic nominal automata, the alphabet and the
sets of states ranging over types in the universe of $\mathbb{A}$.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering and pages of the version arXiv:1910.11666v7:
Section 1 (p. 29:2), which states that nondeterministic nominal automata are strictly more
expressive than deterministic ones, and Section 3 (pp. 29:6–29:9), whose separating languages are
over the alphabet of atoms. -/
public theorem_wanted exists_languages_isDeterministic_ssubset :
    ∀ (Atom : Type u) [DecidableEq Atom] [Infinite Atom] [Countable Atom],
      ∃ (Sym : Type u) (_ : MulAction (FinPerm Atom) Sym) (_ : NominalSet Atom Sym),
        OrbitFinite (FinPerm Atom) Atom (Set.univ : Set Sym) ∧
        {L : Language Sym | ∃ (Q : Type u) (_ : MulAction (FinPerm Atom) Q)
            (_ : NominalSet Atom Q) (𝒟 : NominalAutomaton Atom Sym Q),
            𝒟.IsDeterministic ∧ 𝒟.language = L} ⊂
          {L : Language Sym | ∃ (Q : Type u) (_ : MulAction (FinPerm Atom) Q)
            (_ : NominalSet Atom Q) (𝒜 : NominalAutomaton Atom Sym Q), 𝒜.language = L}

end Automata.NominalAutomaton

namespace Automata.EncodedNominalAutomaton

/-- **Universality of nominal automata is undecidable.** Let $\mathbb{A}$ be a countably infinite
set of atoms. The universality problem, whether $\mathcal{L}(\mathcal{A}_c) = \Sigma_c^*$ for the
nondeterministic nominal automaton $\mathcal{A}_c$ with alphabet $\Sigma_c$ denoted by an encoded
nominal automaton $c$, is not decidable by a multi-stack machine.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering and pages of the version arXiv:1910.11666v7: the opening
paragraph of Section 5 (p. 29:15). The source states this, crediting Bojańczyk, and does not
prove it. -/
public theorem_wanted not_tm2Decidable_universal :
    ∀ (Atom : Type*) [DecidableEq Atom] [Infinite Atom] [Countable Atom],
      ¬ TM2Decidable fun c : EncodedNominalAutomaton => (c.toNominalAutomaton Atom).language = ⊤

/-- **Universality is undecidable even for non-guessing nominal automata.** Let $\mathbb{A}$ be a
countably infinite set of atoms. No predicate $P$ on encoded nominal automata that is decidable by
a multi-stack machine satisfies $P(c) \iff \mathcal{L}(\mathcal{A}_c) = \Sigma_c^*$ for every
encoded nominal automaton $c$ whose denoted automaton $\mathcal{A}_c$, with alphabet $\Sigma_c$, is
non-guessing.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering and pages of the version arXiv:1910.11666v7: the opening
paragraph of Section 5 (p. 29:15). The source states this, crediting Bojańczyk, and does not
prove it. -/
public theorem_wanted not_tm2Decidable_universal_of_isNonGuessing :
    ∀ (Atom : Type*) [DecidableEq Atom] [Infinite Atom] [Countable Atom],
      ¬ ∃ P : EncodedNominalAutomaton → Prop, TM2Decidable P ∧
        ∀ c : EncodedNominalAutomaton, (c.toNominalAutomaton Atom).IsNonGuessing →
          (P c ↔ (c.toNominalAutomaton Atom).language = ⊤)

/-- **Universality of residual nominal automata is decidable.** Let $\mathbb{A}$ be a countably
infinite set of atoms. Some predicate $P$ on encoded nominal automata that is decidable by a
multi-stack machine satisfies $P(c) \iff \mathcal{L}(\mathcal{A}_c) = \Sigma_c^*$ for every
encoded nominal automaton $c$ whose denoted automaton $\mathcal{A}_c$, with alphabet $\Sigma_c$, is
residual.

Source: J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal
automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022,
doi:10.46298/lmcs-18(1:29)2022; numbering of the version arXiv:1910.11666v7: Proposition 5.1
(universality of residual automata is decidable). -/
public theorem_wanted tm2Decidable_universal_of_isResidual :
    ∀ (Atom : Type*) [DecidableEq Atom] [Infinite Atom] [Countable Atom],
      ∃ P : EncodedNominalAutomaton → Prop, TM2Decidable P ∧
        ∀ c : EncodedNominalAutomaton, (c.toNominalAutomaton Atom).IsResidual →
          (P c ↔ (c.toNominalAutomaton Atom).language = ⊤)

end Automata.EncodedNominalAutomaton

end Cslib
