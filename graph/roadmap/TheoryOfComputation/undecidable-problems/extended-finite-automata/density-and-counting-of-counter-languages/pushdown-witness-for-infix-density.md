# A deterministic pushdown automaton for the infix-density witness

One pushdown is enough to check every block of a word of the witness language in a single left-to-right pass.

**Lemma.** Let $\Sigma_1$ and $L'$ be as in [the pushdown witness language for infix-density](the-pushdown-witness-language.md). Then $L'$ is accepted by a [deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md).

The source's automaton pushes every letter of $r_m \cdots r_1$ as it reads it, so that at the marker $\triangleright$ the pushdown holds $\%^{p_m} e^{q_m} \cdots \%^{p_1} e^{q_1}$ from the bottom up. For $j = 1, \ldots, m$ in turn it then reads $u_{j-1}$, popping one $e$ for each letter, which checks $q_j = |u_{j-1}|$, while a finite-state check confirms that $u_{j-1}$ has no infix in $T$; it pops $\%^{p_j}$ one letter at a time and then uses the pushdown as the counter of [locating a faulty step with one counter](locating-an-error-with-one-counter.md) to check that $y_j$ lies in $L_{na}(p_j)$. It finds the end of $y_j$ without choosing: the final state $q_f$ occurs in a word of $T$ only in its last configuration, so $y_j$ ends at the end of the first configuration after its start whose state is $q_f$. Finally it checks that $u_m$ has no infix in $T$.

## Depends on

- [The pushdown witness language for infix-density](the-pushdown-witness-language.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [Locating a faulty step with one counter](locating-an-error-with-one-counter.md)

## Expansion

The source's automaton pops $\%^{p_j}$ one symbol at a time until zero. When $u_j$ is empty, $q_{j+1} = 0$ and $r_{j+1} r_j = \%^{p_{j+1} + p_j} e^{q_j}$, so neither the input nor the pushdown shows where the block of $j$ ends, and a word $y y'$ with $y, y' \in T$ forces that case. A good expansion settles the claim for this language, or replaces $L'$ by a witness language whose automaton a source or a Lean proof settles, and checks [infixes of the pushdown witness language](infixes-of-the-pushdown-witness.md) against it.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3 and the deterministic pushdown automaton $M'$ built for $L'$ in the first half of its proof.
