# A deterministic pushdown automaton for the infix-density witness

Before a marker, a word of the witness language carries one block for each computation history in the rest of the word, saying where that history's error sits and how far it starts from the end of the previous one.

**Lemma.** Let $\Sigma$, $T$ and $L_{na}(p)$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), let $\%$, $e$ and $\triangleright$ be three letters outside $\Sigma$, and put $\Sigma_1 = \Sigma \cup \{\%, e, \triangleright\}$. Let $L' \subseteq \Sigma_1^*$ consist of the words

$$
r_m r_{m-1} \cdots r_1 \triangleright u_0 y_1 u_1 \cdots y_m u_m , \qquad m \ge 0,
$$

in which

- $u_0, \ldots, u_m$ are words over $\Sigma_1$ with no infix in $T$;
- $y_1, \ldots, y_m$ lie in $T$;
- $r_j = \%^{p_j} e^{q_j}$ with $p_j \ge 1$ and $q_j = |u_{j-1}|$, and $y_j \in L_{na}(p_j)$, for $1 \le j \le m$.

For $m = 0$ this is the word $\triangleright u_0$ with $u_0$ having no infix in $T$. Then $L'$ is accepted by a [deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md).

Such an automaton pushes every letter of $r_m \cdots r_1$ as it reads it, so that at the marker $\triangleright$ the pushdown holds $\%^{p_m} e^{q_m} \cdots \%^{p_1} e^{q_1}$ from the bottom up. For $j = 1, \ldots, m$ in turn it then reads $u_{j-1}$, popping one $e$ for each letter, which checks $q_j = |u_{j-1}|$, while a finite-state check confirms that $u_{j-1}$ has no infix in $T$; it pops $\%^{p_j}$ one letter at a time and then uses the pushdown as the counter of [locating a faulty step with one counter](locating-an-error-with-one-counter.md) to check that $y_j$ lies in $L_{na}(p_j)$. It finds the end of $y_j$ without choosing: the final state $q_f$ occurs in a word of $T$ only in its last configuration, so $y_j$ ends at the end of the first configuration after its start whose state is $q_f$. Finally it checks that $u_m$ has no infix in $T$.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)
- [Deterministic pushdown automaton](../../../automata-and-formal-languages/context-free-grammars-and-parsing/deterministic-context-free-languages/is-deterministic.md)

## Proof depends on

- [Locating a faulty step with one counter](locating-an-error-with-one-counter.md)

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3, the language $L'$ it defines and the deterministic pushdown automaton $M'$ built for it in the first half of its proof.
