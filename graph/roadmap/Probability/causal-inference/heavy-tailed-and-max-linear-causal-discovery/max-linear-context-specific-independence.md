# Source separation and max-linear conditional independence at a fixed context

In the conditional law of a recursive max-linear Bayesian network at a possible observation, source separation implies conditional independence. The converse applies to sets of active vertices, whose values the observation does not fix.

Let $X=C^*\odot Z$ be a recursive max-linear Bayesian network on a finite DAG $\mathcal D=(V,E)$ with fixed edge coefficients, unit innovation coefficients, and mutually independent innovations with strictly positive continuous densities on $(0,\infty)$. For $K\subseteq V$ and a possible context $X_K=x_K$, use the density-based conditional law at $x_K$ specified by the compact conditional representation. Let $K^*$ be the set of all vertices whose values this context fixes, which includes $K$, and let $A=V\setminus K^*$.

For pairwise disjoint $I,J,K\subseteq V$,

$$
I\perp_* J\mid K\text{ in }\mathcal C(X_K=x_K)
\quad\Longrightarrow\quad
X_I\perp X_J\mid X_K=x_K.
$$

If $I,J\subseteq A$, the implication also holds in reverse. Here independence means that the joint law of $(X_I,X_J)$ at the specified context factors as the product of its marginals. Source separation tests the source DAG at those actual values, not the critical DAG used when the values are not specified.

## Depends on

- [Source DAG of a possible max-linear context](max-linear-source-dag.md)
- [Star separation in a derived DAG](max-linear-star-separation.md)
- [Compact conditional representation of a max-linear network](max-linear-compact-conditional-representation.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [Compact conditional representation of a max-linear network](max-linear-compact-conditional-representation.md): the active-coordinate formula and the disjoint innovation blocks are used for soundness and for the dependence witnesses on active vertices.

## Sources

- C. Améndola, C. Klüppelberg, S. L. Lauritzen, and N. M. Tran, *Conditional independence in max-linear Bayesian networks*, Annals of Applied Probability 32 (2022), 1–45, [DOI:10.1214/21-AAP1670](https://doi.org/10.1214/21-AAP1670), Lemma 5.11, Theorem 5.12 and the active-vertex argument in the proof of Theorem 6.2.
