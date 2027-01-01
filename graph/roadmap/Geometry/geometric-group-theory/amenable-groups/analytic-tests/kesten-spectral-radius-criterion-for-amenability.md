# Kesten's spectral radius criterion for amenability

A finitely generated group $G$ with finite symmetric generating set $S$ is amenable if and only if the Markov operator $M_S$ of the simple random walk on $\ell^2(G)$ has operator norm (spectral radius) equal to $1$.

**Theorem (Kesten, 1959).** Let $G$ be a finitely generated group with a finite symmetric generating set $S = S^{-1}$ ($|S| \ge 1$), and let $M_S \colon \ell^2(G) \to \ell^2(G)$ be the self-adjoint Markov averaging operator

$$
(M_S f)(x) = \frac{1}{|S|} \sum_{s \in S} f(s^{-1} x) \qquad (f \in \ell^2(G),\; x \in G).
$$

Then $G$ is amenable (admits a left-invariant mean) if and only if the operator norm (equivalently, the spectral radius) of $M_S$ satisfies

$$
\|M_S\|_{\ell^2(G) \to \ell^2(G)} = 1.
$$

Equivalently, $G$ is amenable if and only if the $2n$-step return probability $p^{(2n)}(1, 1) = \langle M_S^{2n} \delta_1, \delta_1 \rangle$ satisfies $\limsup_{n \to \infty} p^{(2n)}(1, 1)^{1/(2n)} = 1$.

## Depends on

- [Left-invariant mean on a group](../left-invariant-mean.md)
- [Amenable group (Følner condition)](../is-amenable.md)
- [Finitely generated group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Reiter's condition P_p characterizing amenability](reiter-condition-for-amenability.md)
- [A finitely generated group admits a left-invariant mean if and only if it satisfies the Følner condition](../invariant-means/invariant-means-and-the-folner-condition.md)
- [Symmetric random walk averaging is a self-adjoint contraction](symmetric-random-walk-self-adjoint-contraction.md)
- [Norm-one Markov averaging has nonnegative approximate fixed vectors](norm-one-markov-averaging-nonnegative-approximate-fixed-vectors.md)
- [Almost fixed vectors for Markov averaging are almost invariant under translations](markov-almost-fixed-vectors-are-almost-invariant.md)
- [Even-step return probabilities determine the Markov operator norm](even-step-return-probabilities-determine-markov-norm.md)

## Expansion


The linked lemmas establish self-adjointness and contractivity of $M_S$, pass from norm one through nonnegative approximate fixed vectors to the almost invariant vectors of Reiter's condition $(P_2)$, and identify the norm with the even-step return rate. The remaining split is the forward averaging estimate from $(P_2)$ to $\|M_S\|=1$.

## Sources

- Harry Kesten, *Full Banach mean values on countable groups*, Math. Scand. 7 (1959), 146–156, [DOI 10.7146/math.scand.a-10568](https://doi.org/10.7146/math.scand.a-10568), Theorem 1.
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs, vol. 11, Cambridge University Press (2008), Appendix G, Theorem G.4.4, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749).
