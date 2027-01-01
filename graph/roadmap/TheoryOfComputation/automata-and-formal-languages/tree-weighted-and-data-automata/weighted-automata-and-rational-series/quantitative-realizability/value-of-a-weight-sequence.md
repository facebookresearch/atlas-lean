# Value of a weight sequence

The sum, average and ratio values of a finite sequence of weights, with the value $0$ on the empty sequence.

**Weights.** For a measure $V \in \{\mathrm{Sum}, \mathrm{Avg}, \mathrm{Ratio}\}$, the weights of $V$ are the integers for
$\mathrm{Sum}$ and $\mathrm{Avg}$, and the pairs $(r, c)$ of a natural number $r$ and a natural number $c > 0$ for
$\mathrm{Ratio}$.

**Values.** For a sequence $v = v_0, \dots, v_{m-1}$ of $m$ weights of $V$, its value is the rational number

$$
\mathrm{Sum}(v) = \sum_{i < m} v_i, \qquad \mathrm{Avg}(v) = \frac{\mathrm{Sum}(v)}{m}, \qquad
\mathrm{Ratio}(v) = \frac{\sum_{i < m} r_i}{\sum_{i < m} c_i},
$$

where $v_i = (r_i, c_i)$ for $\mathrm{Ratio}$. These formulas apply when $m \ge 1$; see
[Positive ratio denominators](../part-02/ratio-cost-pos.md). For $m = 0$ the value is $0$ for every measure,
a convention of this definition. The source considers only nonempty sequences.

## Sources

- E. Filiot, R. Gentilini, J.-F. Raskin, "Quantitative languages defined by functional automata", *Logical Methods in Computer Science* 11(3), article 14 (2015), [arXiv:1111.0862v4](https://arxiv.org/abs/1111.0862v4): Section 2, p. 5 (the functions Sum, Avg and Ratio; the source also defines a discounted sum, not covered here).
