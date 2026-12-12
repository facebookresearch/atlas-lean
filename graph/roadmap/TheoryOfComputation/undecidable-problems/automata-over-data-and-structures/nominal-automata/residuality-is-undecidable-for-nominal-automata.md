# Residuality of nominal automata is undecidable

No algorithm decides whether a given nondeterministic nominal automaton is residual, that is, whether each of its states accepts a derivative of the language of the automaton.

**Proposition.** Given a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A}$, it is undecidable whether $\mathcal{A}$ is residual. The result also holds within the class of non-guessing automata.

So residuality, a semantic property, cannot be characterised syntactically, which is why the source values learning algorithms whose output is residual by construction. For ordinary nondeterministic finite automata, checking residuality is [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)-complete.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Anchors in nominal automata](anchors-in-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Anchored companions of a nominal automaton](anchored-companions-of-a-nominal-automaton.md)

## Expansion

The proof reduces universality of nondeterministic nominal automata, which the source states is undecidable, even for non-guessing automata, citing Bojańczyk's book; a page for that result is what this breakdown still needs, and the sibling node on equivalence rests on it too.

Given $\mathcal{A}$, the reduction takes the anchored companion of the construction above, extends the alphabet by two further symbols, and adds an initial state $x$ with a transition on the first symbol to a new accepting state $z$ that loops on every original letter, a loop on the second symbol at $x$, an initial state $y$ with a loop on the second symbol, and a transition from $y$ on the first symbol to each initial state of $\mathcal{A}$. Every state other than $y$ then accepts a derivative of the new automaton's language, and $y$ does exactly when its language equals that of $x$, which happens exactly when $\mathcal{A}$ is universal. Emptiness being decidable, the automata with empty language, which are not universal, are settled first. A page for that argument completes the breakdown.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in arXiv:1910.11666v7 ([arXiv](https://arxiv.org/abs/1910.11666v7)), whose numbering is used and whose published numbering and text were not checked: Proposition 5.4 with its proof and the remark after it on non-guessing automata, and Section 5 for the decidability of universality for residual automata.
