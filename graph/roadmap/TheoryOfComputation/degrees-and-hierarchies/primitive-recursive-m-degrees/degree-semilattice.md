# The upper semilattice of computable primitive recursive many-one degrees

The $\mathrm{pr}$-$m$-degree of a set $A\subseteq\mathbb N$ is its equivalence class $[A]$ under mutual primitive recursive many-one reducibility. The structure $\mathbf C_m^{\mathrm{pr}}$ consists of the degrees of computable sets, **excluding** $[\varnothing]$ and $[\mathbb N]$. Its order is $[A]\leq[B]$ if $A\leq_m^{\mathrm{pr}} B$. Its join, the least upper bound of two degrees, is $[A]\vee[B]=[A\oplus B]$, where

$$
A\oplus B=\{2x:x\in A\}\cup\{2x+1:x\in B\}.
$$

The least degree $0$ is the common degree of the nonempty proper primitive recursive sets: these are sets whose characteristic functions are primitive recursive. In particular, $0$ is not the excluded degree of the empty set.

## Depends on

- [Primitive recursive many-one reducibility](many-one-reducibility.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Quotient set: the set of equivalence classes](../../../SetTheory/sets-functions-relations/quotient-set.md)
- [Partially ordered set](../../../Order/ordered-sets/partial-order.md)
- [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md)

## Proof depends on

None.

## Sources

- B. S. Kalmurzayev, N. A. Bazhenov and A. M. Iskakov, [“Undecidability of the degree structure of primitive recursive $m$-reducibility”](https://doi.org/10.1093/logcom/exae074), *Journal of Logic and Computation* **35**(4), exae074 (2025); numbering in [arXiv:2311.15253v1](https://arxiv.org/abs/2311.15253v1), “A note on the degree structure of primitive recursive $m$-reducibility”, §1 (the two exclusions), §2, equation (1), and the proofs of Proposition 3.6 and Lemma 3.5(i) (join and least degree).
