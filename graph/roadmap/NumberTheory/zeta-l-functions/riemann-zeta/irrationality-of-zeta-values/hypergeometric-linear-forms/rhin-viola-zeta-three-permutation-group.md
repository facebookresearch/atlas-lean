# Rhin–Viola permutation group for $\zeta(3)$ via Bailey's transformation

For integer parameters $a_1, a_2, a_3, a_4$ and $b_1, b_2, b_3, b_4$ satisfying $\max(b_1, b_2) \le \min_j a_j$, $\max_j a_j < \min(b_3, b_4)$, and $\sum_{j=1}^4 a_j = \sum_{k=1}^4 b_k - 2$, let $\mathbf{c}$ be the admissible $4 \times 4$ matrix with nonnegative integer entries $c_{jk} = a_j - b_k$ ($k \in \{1, 2\}$) and $c_{jk} = b_k - a_j - 1$ ($k \in \{3, 4\}$), and let

$$
\Pi(\mathbf{c}) = c_{21}!\, c_{31}!\, c_{41}!\, c_{12}!\, c_{32}!\, c_{42}!\, c_{33}!\, c_{44}!.
$$

Then the normalized linear form $H(\mathbf{c}) / \Pi(\mathbf{c})$ in $1$ and $2\zeta(3)$ is invariant under the Rhin–Viola permutation group $\mathfrak{G}$ of order $1920$ acting via Bailey's transformation of very-well-poised ${ }_{7}F_{6}(1)$ hypergeometric series (equivalently via birational transformations of the Beukers triple integral).

Modulo the order-$4$ subgroup $\mathfrak{G}_0 = \langle \mathfrak{a}_{12}\mathfrak{b}_{12}, \mathfrak{a}_{34}\mathfrak{b}_{34} \rangle$ acting trivially on $H(\mathbf{c}) = G(\mathbf{a}, \mathbf{b})$, the quotient $\mathfrak{G} / \mathfrak{G}_0$ has $480$ coset representatives (Zudilin 2004, §4), whose factorial ratios $\Pi(\mathbf{c}) / \Pi(\mathbf{c}')$ yield the sharp prime-power cancellation for $\zeta(3)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Generalized hypergeometric series](../../../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-series.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Generalized hypergeometric series](../../../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-series.md)
- [Beukers's triple integral representation for $\zeta(3)$](../apery-and-beukers-methods/beukers-triple-integral-zeta-three.md)
- [Denominator lemma for Beukers's logarithmic double integral](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/beukers-logarithmic-integral-denominator-lemma.md)

## Proof route

Express the generalized Beukers triple integral in terms of Nesterenko's Barnes-type integral and a very-well-poised ${ }_{7}F_{6}(1)$ hypergeometric series via Bailey's identity (Zudilin 2004, Proposition 2). Permutations of the upper parameters $(a_1, a_2, a_3, a_4)$ and the Whipple–Bailey transformation (corresponding to birational involutions on $[0, 1]^3$ in Rhin–Viola 2001) generate a group $\mathfrak{G}$ of order $1920$ leaving $H(\mathbf{c}) / \Pi(\mathbf{c})$ invariant.

## Sources

- G. Rhin and C. Viola, [*The group structure for $\zeta(3)$*](https://doi.org/10.4064/aa97-3-6), *Acta Arithmetica* 97 (2001), no. 3, pp. 269–293, §3–§4.
- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §4, Proposition 2 and Lemma 9.
