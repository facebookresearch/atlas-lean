# Finite positive teaching dimension for every member is Π⁰₄-complete

Let $I_{\mathrm{TD}^+}^{\forall}$ consist of the indices $e$ of uniformly c.e. families $\mathcal L_e$ in which every distinct member $L$ has a finite subset contained in no other member. No common bound on the sample sizes is required. This set is $\Pi^0_4$-complete under total computable many-one reductions.

## Proof idea

Membership requires a finite positive sample for each column. For hardness the source codes a $\Pi^0_4$ predicate by cofiniteness for every index in a computable list, then builds a tagged family for each index. The test is whether every member of the resulting family is positively teachable.

## Depends on

- [Coding uniformly computably enumerable families](../columns.md)
- [Positive teaching dimension](positive-teaching-dimension.md)
- [The arithmetical class $\Pi^0_n$](../../is-pi.md)

## Proof depends on

- [A bound on one member’s positive teaching dimension is Σ⁰₃](positive-column-bound.md)
- [$\mathrm{COF}$ is $\Sigma^0_3$-complete](../../cofiniteness-index-set-is-sigma03-complete.md)
- [Parametrized s-m-n theorem](../../../../computability/exists-computable-code.md)

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): §3, index set (iv), and Theorem 17 and its proof.
