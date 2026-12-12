# Polynomial encoding of word equations

A constant-free word equation can be encoded by multivariate polynomials so that solving the equation becomes a homogeneous polynomial identity.

Let $\Xi = \{x_1, \dots, x_n\}$ and let

$$
E = (x_{i_1} \cdots x_{i_r}, x_{j_1} \cdots x_{j_s})
$$

be a word equation. For each unknown $x_k$, define

$$
S_{E,x_k} =
\sum_{a : i_a = k} \prod_{t < a} X_{i_t}
-
\sum_{a : j_a = k} \prod_{t < a} X_{j_t}
\in \mathbb{Z}[X_1, \dots, X_n],
$$

where an empty product is $1$. Encode a word $w = a_0 \cdots a_{q-1}$ over a positive-integer alphabet by $P(w) = \sum_{t < q} a_t X^t$. For a morphism $h : \Xi^* \to \Sigma^*$ with length type $L(h) = (|h(x_1)|, \dots, |h(x_n)|)$, write $S_{E,x_k}(L(h))$ for the univariate polynomial obtained by substituting $X^{|h(x_i)|}$ for $X_i$.

Then $h$ solves $E$ if and only if

$$
\sum_{k=1}^n S_{E,x_k}(L(h))\,P(h(x_k)) = 0.
$$

The use of positive letter codes makes $P$ injective, so the polynomial identity is equivalent to equality of the two word images.

## Depends on

- [Independent systems of constant-free word equations](independent-systems-of-word-equations.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 3, definition of $S_{E,x_j}$ and the solution identity before Lemma 7
- Aleksi Saarela, "Systems of word equations, polynomials and linear algebra: A new approach", *European Journal of Combinatorics* 47 (2015), 1–14, https://doi.org/10.1016/j.ejc.2015.01.005; read as arXiv:1401.7498v1, https://arxiv.org/abs/1401.7498v1, Sections 2 and 3
