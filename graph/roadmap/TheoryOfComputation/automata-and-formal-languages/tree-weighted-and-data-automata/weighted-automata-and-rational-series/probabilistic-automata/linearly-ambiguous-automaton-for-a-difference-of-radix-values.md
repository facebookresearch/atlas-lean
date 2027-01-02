# A linearly ambiguous probabilistic automaton for a difference of radix values

Let $s \ge 1$, $b = s + 2$, and $r(u) = \sum_{i=1}^m u_i b^{-i}$ for a word $u = u_1 \cdots u_m$ over $\{1, \dots, s\}$. From two morphisms
$h, g \colon A^* \to \{1, \dots, s\}^*$, with $A$ a finite alphabet, one can compute a
[probabilistic automaton](../part-01/probabilistic-automata-and-cut-point-languages.md)
$\mathcal{P}$ over $A$ with rational transition probabilities such that $\mathcal{P}(\varepsilon) = 0$ for the empty word $\varepsilon$ and

$$
\mathcal{P}(w) = \frac{1}{2}\bigl(1 + r(h(w)) - r(g(w))\bigr)
$$

for every nonempty word $w$, and such that $\mathcal{P}$ has at most $2|w| + 1$ accepting runs of positive probability on each word $w$.

## Expansion

A good expansion adds a page for the automaton with one absorbing accepting state that computes $r(h(w))$ alone.

## Depends on

- [Probabilistic automata and cut-point languages](../part-01/probabilistic-automata-and-cut-point-languages.md)

## Sources

- The result is derived here. For binary expansions, [a linearly ambiguous automaton of this kind](binary-fraction-automaton.md)
  is in N. Fijalkow, C. Riveros and J. Worrell, "Probabilistic automata of bounded ambiguity", *Information and Computation*
  282:104648, 2022, doi:[10.1016/j.ic.2020.104648](https://doi.org/10.1016/j.ic.2020.104648), Section 3, Figure 1 and the text
  after it, in the numbering of arXiv:2205.08175v2.
