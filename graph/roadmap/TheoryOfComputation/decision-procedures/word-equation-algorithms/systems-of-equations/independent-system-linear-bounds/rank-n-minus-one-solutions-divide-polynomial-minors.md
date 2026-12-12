# Rank-n-minus-one solutions divide polynomial minors

A common rank-$(n-1)$ solution of two equations supplies an irreducible binomial factor of every minor of their polynomial data.

Let $h$ be a rank-$(n-1)$ solution of equations $E,E'$ in $n$ unknowns. Let $\lambda\in\mathbb{Z}^n$ have coprime coefficients and satisfy

$$
\Gamma_h=\{\gamma\in\mathbb{Q}^n:\lambda\mathbin{\cdot}\gamma=0\}.
$$

For every $j,k$, the binomial $\mathbf{X}^{\lambda_+}-\mathbf{X}^{\lambda_-}$ divides

$$
t_{jk}=S_{E,x_j}S_{E',x_k}-S_{E',x_j}S_{E,x_k}.
$$

Consequently, $S_E(\beta)$ and $S_{E'}(\beta)$ are linearly dependent over $\mathbb{Q}(x)$ for every $\beta\in\Gamma_h\cap\mathbb{N}_0^n$.

## Depends on

- [Linear rank of a word morphism](linear-rank-of-word-morphisms.md)
- [Polynomial data of a word equation](word-equation-polynomial-data.md)

## Proof depends on

- [Hyperplane-binomial divisibility and irreducibility](hyperplane-binomial-divisibility-and-irreducibility.md)
- [Polynomial solution identity for a word equation](word-equation-polynomial-solution-identity.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Lemma 12, with Lemmas 4, 8 and 11
