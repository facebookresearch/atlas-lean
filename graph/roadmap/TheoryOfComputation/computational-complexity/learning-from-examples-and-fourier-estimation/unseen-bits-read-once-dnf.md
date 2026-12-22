# Error of predicting a read-once DNF from partly seen terms

In term $j$ of a disjoint-term monotone DNF, observe $k_j$ bits and hide $l_j$ bits, all
independent and fair. Given the observed blocks $x$, let $P(x)$ be the product of
$1-2^{-l_j}$ over blocks whose observed bits are all true. This is the conditional
probability of a false output. The smallest prediction error using only $x$ is
$\mathbb E_x\min(P(x),1-P(x))$. Writing $a_j=2^{-k_j}$ and $b_j=2^{-l_j}$, this minimum
is at least $\prod_j(1-a_j b_j)-\prod_j(1-2a_j b_j+a_j b_j^2)$. Empty blocks and an empty
set of terms are allowed; the empty conjunction is true and the empty disjunction false.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Propositions 4.12–4.14, pp. 96–97, discuss tribes; Exercise 4.15, p. 109, asks for an asymptotic junta-distance obstruction and suggests using conditional variance. The finite error calculation for arbitrary observed block sizes is proved here.
