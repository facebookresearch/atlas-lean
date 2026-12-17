# Polynomial data of a word equation

A word and a constant-free word equation determine univariate and multivariate polynomials.

Let $\Sigma \subseteq \mathbb{Z}_{>0}$ and encode a word $w=a_0\cdots a_{q-1}\in\Sigma^*$ by

$$
P(w)=\sum_{t<q}a_tX^t\in\mathbb{Z}[X].
$$

Let $\Xi=\{x_1,\dots,x_n\}$ and

$$
E=(x_{i_1}\cdots x_{i_r},x_{j_1}\cdots x_{j_s}).
$$

For each unknown $x_k$, define

$$
S_{E,x_k}=\sum_{a:i_a=k}\prod_{t<a}X_{i_t}-\sum_{a:j_a=k}\prod_{t<a}X_{j_t}
\in\mathbb{Z}[X_1,\dots,X_n],
$$

where an empty product is $1$, and put $S_E=(S_{E,x_1},\dots,S_{E,x_n})$.
For a length type $L=(L_1,\dots,L_n)\in\mathbb{N}_0^n$, $S_{E,x_k}(L)$ is obtained by substituting $X^{L_i}$ for $X_i$.
For a morphism $h:\Xi^*\to\Sigma^*$, put $L(h)=(|h(x_1)|,\dots,|h(x_n)|)$ and $P(h)=(P(h(x_1)),\dots,P(h(x_n)))$.

## Depends on

- [Independent systems of constant-free word equations](../independent-systems-of-word-equations.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 3, definitions before Lemma 7
- Aleksi Saarela, "Systems of word equations, polynomials and linear algebra: A new approach", *European Journal of Combinatorics* 47 (2015), 1–14, https://doi.org/10.1016/j.ejc.2015.01.005; read as arXiv:1401.7498v1, https://arxiv.org/abs/1401.7498v1, Sections 2 and 3
