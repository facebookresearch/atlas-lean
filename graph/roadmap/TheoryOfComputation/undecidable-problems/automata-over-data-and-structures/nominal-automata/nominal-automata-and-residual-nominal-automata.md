# Nondeterministic nominal automaton

Let $\mathbb{A}$ be a set of atoms (with decidable equality), let $\mathrm{Perm}(\mathbb{A})$ be the [group of finitely supported permutations](../../../../ComputerScience/programming-language-semantics/nominal-sets/fin-perm.md) of $\mathbb{A}$, and let $\Sigma$ and $Q$ be [nominal sets](../../../../ComputerScience/programming-language-semantics/nominal-sets/nominal-set.md) over $\mathbb{A}$. A nondeterministic nominal automaton $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ with alphabet $\Sigma$ and state set $Q$ consists of subsets $I \subseteq Q$ of initial states, $F \subseteq Q$ of final states, and $\delta \subseteq Q \times \Sigma \times Q$ of transitions such that:

- $\Sigma$ and $Q$ are [orbit-finite](../../../../ComputerScience/programming-language-semantics/nominal-sets/orbit-finite.md) as subsets of themselves (equivalently, since the whole set is equivariant, each is the union of the orbits $\{\pi x : \pi \in \mathrm{Perm}(\mathbb{A})\}$ of finitely many elements);
- $I$, $F$, and $\delta$ are [equivariant](../../../../ComputerScience/programming-language-semantics/nominal-sets/is-equivariant.md): $\pi I = I$, $\pi F = F$, and $\pi \delta = \delta$ for every $\pi \in \mathrm{Perm}(\mathbb{A})$, where $\pi$ acts elementwise on subsets and componentwise on $Q \times \Sigma \times Q$.

The definition allows any of $\mathbb{A}$, $\Sigma$, $Q$, $I$, $F$, and $\delta$ to be empty, and requires neither infiniteness nor countability of $\mathbb{A}$ (unlike the source, which fixes a countably infinite set of equality atoms).

## Remarks

The companion pages in this folder state the other notions and results for nominal automata:

- acceptance and languages: [Language accepted from a state](state-language.md), [Language of a nominal automaton](language.md), and [The empty automaton accepts the empty language](language-eq-zero-of-initial-eq-empty.md);
- subclasses of nominal automata: [Deterministic nominal automaton](is-deterministic.md), [Residual nominal automaton](is-residual.md) (with language derivatives $u^{-1} L = \{v : uv \in L\}$), and [Non-guessing nominal automaton](is-non-guessing.md) (using the [least finite support](../../../../ComputerScience/programming-language-semantics/nominal-sets/supp.md));
- finite representations: [Orbit-finite sets over the equality atoms are finitely representable](exists-equiv-carrier.md) and [Nominal automata are given by finite representations](exists-encoded-nominal-automaton.md);
- expressiveness and universality: [Nondeterministic nominal automata accept more languages than deterministic ones](exists-languages-is-deterministic-ssubse.md), [Universality of nominal automata is undecidable](not-tm2-decidable-universal.md), [Universality is undecidable even for non-guessing nominal automata](not-tm2-decidable-universal-of-is-non-gu.md), and [Universality of residual nominal automata is decidable](tm2-decidable-universal-of-is-residual.md).

The source's claims beyond the statement above. Moerman and Sammartino fix pure equality atoms $(\mathbb{A}, =)$ and note in Section 2.3 (pp. 29:4–29:5, after Lemma 2.3) that the minimal-element property for nonempty orbit-finite equivariant posets fails for the ordered atoms $(\mathbb{Q}, \le)$ because $\mathbb{Q}$ has no minimal element. In Section 5 (p. 29:15), they note that algorithms manipulate orbit-finite sets by computation with atoms, a paradigm equivalent to standard computability, citing M. Bojańczyk and S. Toruńczyk (2018) (not read; unverified).

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.1 (pp. 29:3–29:4, nominal sets), Section 2.3 (pp. 29:4–29:5, equality atoms and ordered atoms), Section 2.4, Definition 2.4 (p. 29:5, nominal automata), and Section 5 (p. 29:15, computation with atoms).
- A. M. Pitts, *Nominal Sets: Names and Symmetry in Computer Science*, Cambridge University Press, 2013 (nominal sets and supports) (not read; unverified).
