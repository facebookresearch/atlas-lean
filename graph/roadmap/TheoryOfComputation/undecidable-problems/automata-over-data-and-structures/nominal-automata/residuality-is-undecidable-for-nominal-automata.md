# Residuality of nominal automata is undecidable

No algorithm decides whether a given nondeterministic nominal automaton is residual, that is, whether each of its states accepts a derivative of the language of the automaton.

**Proposition.** Given a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A}$, it is undecidable whether $\mathcal{A}$ is residual.

So residuality, a semantic property, cannot be characterised syntactically, which is why the source values learning algorithms whose output is residual by construction. For ordinary nondeterministic finite automata, checking residuality is [PSPACE](../../../complexity-classes/time-and-space-complexity-classes/pspace.md)-complete, which the source attributes to Denis, Lemay and Terlutte in its footnote 4.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Anchored companions of a nominal automaton](anchored-companions-of-a-nominal-automaton.md)
- [The anchored companions are residual](anchored-companions-are-residual.md)

## Remarks

The source's claims beyond the statement above. On the non-guessing subclass: "These results also hold for the subclass of non-guessing automata, as the constructions do not introduce any guessing and universality for non-guessing nondeterministic nominal automata is undecidable." The construction of [the anchored companions](anchored-companions-of-a-nominal-automaton.md) makes every new state initial with the support of the state it copies, so as written it is non-guessing only when every state of $\mathcal{A}$ is equivariant; the source does not give the modified construction.

## Expansion

The proof reduces universality of nondeterministic nominal automata, which the source states is undecidable, even for non-guessing automata, citing Bojańczyk's book; a page for that result is what this breakdown still needs, and the sibling node on equivalence rests on it too.

Given $\mathcal{A} = (\Sigma, Q, I, F, \delta)$, the reduction takes its [anchored companion](anchored-companions-of-a-nominal-automaton.md) $\mathcal{A}^{\mathrm{anc}}$ over the alphabet $\Sigma'$, extends that alphabet by two further symbols to $\Sigma'' = \Sigma' \cup \{\$, \#\}$, and builds $\mathcal{A}'$ with states $Q^{\mathrm{anc}} \cup \{x, y, z\}$, initial states $I^{\mathrm{anc}} \cup \{x, y\}$, final states $F^{\mathrm{anc}} \cup \{z\}$, and the transitions of $\mathcal{A}^{\mathrm{anc}}$ together with

$$(x, \$, z), \quad (x, \#, x), \quad (y, \#, y), \quad (z, a, z) \ (a \in \Sigma), \quad (y, \$, q) \ (q \in I).$$

The initial states of $\mathcal{A}^{\mathrm{anc}}$, which include those of $\mathcal{A}$, stay initial. Every state other than $y$ accepts a derivative of $\mathcal{L}(\mathcal{A}')$, and when $\mathcal{A}$ is universal the language of $y$ equals that of $x$, so $\mathcal{A}'$ is residual.

The converse needs $\mathcal{L}(\mathcal{A})$ nonempty, and the source says so: "Provided that $\mathcal{L}(\mathcal{A})$ is not empty, there is some $u \in \mathcal{L}(\mathcal{A})$." Taking such a $u$, the word $\$u$ lies in the language of $y$, which forces any $w$ with $\mathcal{L}(y) = w^{-1}\mathcal{L}(\mathcal{A}')$ to be a power of $\#$, whence $\mathcal{L}(y) = \mathcal{L}(x)$ and $\mathcal{A}$ is universal. Without that hypothesis the equivalence fails: if $\mathcal{L}(\mathcal{A}) = \emptyset$ then $\mathcal{L}(y) = \emptyset$, which is the derivative of $\mathcal{L}(\mathcal{A}')$ by a word that prefixes no accepted word, so $\mathcal{A}'$ is residual while $\mathcal{A}$ is not universal.

So the reduction is from universality restricted to automata of nonempty language, and the breakdown needs that restriction discharged: a page stating that emptiness of nondeterministic nominal automata is decidable would do it, and none of the cited sources states that. A page for the reduction's own argument completes the breakdown.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:[10.46298/lmcs-18(1:29)2022](https://doi.org/10.46298/lmcs-18(1:29)2022); read in arXiv:1910.11666v7, the published LMCS version: Proposition 5.4 with its proof and the remark after it on non-guessing automata, and its footnote 4 for the complexity of the same question for ordinary nondeterministic automata.
- F. Denis, A. Lemay and A. Terlutte, "Residual finite state automata", *Fundamenta Informaticae* 51(4):339–368, 2002, the source's reference [DLT02], for the complexity of the same question over ordinary nondeterministic automata; not read here. The source's footnote 4 says of it: "They prove that checking residuality for NFAs is PSpace-complete via a reduction from universality."
