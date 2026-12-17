# Positive teaching plans

A positive teaching plan for a family $\mathcal L$ of subsets of $\mathbb N$ lists its distinct members $L_0,L_1,\ldots$ once each. At step $i$ the cost $d_i$ is the **minimum** size of a positive sample teaching $L_i$ relative to the remaining family $\mathcal L\setminus\{L_j:j<i\}$, which still contains $L_i$; use $\infty$ if there is no finite sample. The order of the plan is $\sup_i d_i$. The quantity $\mathrm{RTD}^+_1(\mathcal L)$ is the infimum of these orders. The subscript $1$ specifies singleton parts, not a bound of one example.

## Depends on

- [Positive teaching dimension](../positive-examples/positive-teaching-dimension.md)

## Proof depends on

None.

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): Definitions 4 and 21 and the explanation following Definition 21.
