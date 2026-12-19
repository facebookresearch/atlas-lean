# A deterministic pushdown automaton for the infix-density witness

One pushdown is enough to check every block of a word of the witness language in a single left-to-right pass.

**Lemma.** Let $\Sigma_1$ and $L'$ be as in [the pushdown witness language for infix-density](the-pushdown-witness-language.md). Then $L'$ is accepted by a [deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md).

The source's automaton pushes every letter of $r_m \cdots r_1$ as it reads it, so that at the marker $\triangleright$ the pushdown holds $\%^{p_m} e^{q_m} \cdots \%^{p_1} e^{q_1}$ from the bottom up. For $j = 1, \ldots, m$ in turn it reads $u_{j-1}$, popping one $e$ for each letter, which checks $q_j = |u_{j-1}|$, while a finite-state check confirms that $u_{j-1}$ has no infix in $T$. It then reads $y_j$, popping one $\%$ for each letter as the down phase of the counter of [locating a faulty step with one counter](locating-an-error-with-one-counter.md), so that the $\%$ letters of $r_j$ run out at the $p_j$-th letter of $y_j$; from there it checks that $y_j$ lies in $L_{na}(p_j)$ as that machine does, using the pushdown as its counter. At the end it checks that $u_m$ has no infix in $T$. Three steps of this are not determined, and the `## Expansion` section below says which and what a good expansion settles.

## Depends on

- [The pushdown witness language for infix-density](the-pushdown-witness-language.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

- [The history language is regular](regularity-of-the-history-language.md)
- [Locating a faulty step with one counter](locating-an-error-with-one-counter.md)

## Expansion

Three steps of the construction are not determined. When $u_j$ is empty, $q_{j+1} = 0$ and $r_{j+1} r_j$ reads $\%^{p_{j+1} + p_j} e^{q_j}$, so neither the input nor the pushdown shows where the $\%$ letters of $r_j$ end, and a word of $T$ followed at once by another forces that case; [issue 43563](https://github.com/facebookresearch/atlas-lean/issues/43563) of this repository records it. Nor does anything mark where $y_j$ ends: a word of $T$ can be a proper prefix of another, since the configurations between the first and the last are arbitrary; [issue 52859](https://github.com/facebookresearch/atlas-lean/issues/52859) records that one. And the check that $y_j$ lies in $L_{na}(p_j)$ is the one of [locating a faulty step with one counter](locating-an-error-with-one-counter.md), whose own `## Expansion` section says that the machine can reach, when $i$ is odd and the two configurations differ in length, a letter of the next configuration that $L_{na}(p)$ does not name. A good expansion settles the claim for this language, or replaces $L'$ by a witness language whose automaton a source or a Lean proof settles, and checks [infixes of the pushdown witness language](infixes-of-the-pushdown-witness.md) against it.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3 and the deterministic pushdown automaton $M'$ built for $L'$ in the first half of its proof.
