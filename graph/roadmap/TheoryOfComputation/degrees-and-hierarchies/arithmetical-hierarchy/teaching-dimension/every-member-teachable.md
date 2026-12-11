# Finite teaching dimension for every member is Π⁰₄-complete

For a uniformly c.e. family $\mathcal L_e$ of columns of $W_e$, let $I_{\mathrm{TD}}^{\forall}$ consist of those $e$ for which each distinct member has a finite labelled teaching sample in the entire family. The number of examples may depend on the member. This index set is $\Pi^0_4$-complete under total computable many-one reductions.

## Proof idea

The upper bound tests whether every column has some finite distinguishing set. For hardness, code a $\Pi^0_4$ predicate as the assertion that every set in a computable list of c.e. sets is cofinite. In each tagged family the base set is accompanied by its one-point extensions. A coinfinite base needs infinitely many negative examples, whereas a cofinite base needs only finitely many.

## Depends on

- [Coding uniformly computably enumerable families](columns.md)
- [Teaching sets and teaching dimension](labelled-teaching-dimension.md)
- [The arithmetical class $\Pi^0_n$](../is-pi.md)

## Proof depends on

- [Recognizing a distinguishing set is Π⁰₂-complete](distinguishing-set-completeness.md)
- [$\mathrm{COF}$ is $\Sigma^0_3$-complete](../cofiniteness-index-set-is-sigma03-complete.md)
- [Parametrized s-m-n theorem](../../../computability/exists-computable-code.md)

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): §3, index set (i), and Theorem 13 and its proof.
