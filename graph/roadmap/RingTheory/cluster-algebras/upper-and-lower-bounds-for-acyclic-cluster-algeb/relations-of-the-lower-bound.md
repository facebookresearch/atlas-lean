# Exchange equations present an acyclic lower bound

Let $\Sigma$ be an acyclic BFZ seed over $D=\mathbb Z[\mathbb P]$. Use independent indeterminates $T_1,\ldots,T_n,U_1,\ldots,U_n$ to present $L(\Sigma)$ by $T_j\mapsto x_j$ and $U_j\mapsto x'_j$. The kernel of this surjection from the polynomial ring over $D$ is the ideal

$$\bigl(T_jU_j-P_j(\mathbf T):1\leq j\leq n\bigr),$$

where $P_j$ is the exchange polynomial of the chosen seed. Thus these $n$ equations suffice for the defining ideal of the lower bound.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The lower bound from one-step exchange variables](one-step-lower-bound.md)
- [Acyclicity of a seed from its exchange matrix](acyclic-seed.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

- [Standard monomials span the lower bound](straightening.md)
- [Acyclicity characterizes the standard monomial basis](basis-criterion.md)
- [Standard monomial classes span the exchange quotient](exchange-quotient-straightening.md)

## Expansion

First [straighten a polynomial representative modulo the exchange equations](exchange-quotient-straightening.md). If the representative lies in the kernel, the resulting standard monomial combination maps to zero in the lower bound. Acyclicity makes the standard monomials independent there, so all coefficients vanish and the representative belongs to the exchange ideal. The exchange and lower-bound constructions and straightening in the lower bound remain to be developed.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.4, first assertion of Corollary 1.17 following Theorem 1.16, p. 7. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
