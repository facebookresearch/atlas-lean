# Recognizing a distinguishing set is Π⁰₂-complete

Given a code $e$ for a family of c.e. sets, a column $L^e_x$ and a binary-coded finite set $D_u$, the set of triples $\langle e,x,u\rangle$ for which no distinct member agrees with $L^e_x$ on $D_u$ is $\Pi^0_2$-complete under total computable many-one reductions.

## Proof idea

Finite stage approximations give a $\Pi^0_2$ test: two columns are equal, or their traces on the finite set eventually differ. For hardness the target column is $\mathbb N$ and the proposed distinguishing set is empty. The reduction makes every column equal to $\mathbb N$ exactly when the input c.e. set is infinite.

## Depends on

- [Codes for distinguishing sets](distinguishing-set-codes.md)
- [The arithmetical class $\Pi^0_n$](../is-pi.md)

## Proof depends on

- [The infiniteness index set is Π⁰₂-complete](../infiniteness-index-set-is-pi02-complete.md)
- [Parametrized s-m-n theorem](../../../computability/exists-computable-code.md)

## Sources

- A. A. Beros, Z. Gao and S. Zilles, [“Classifying the Arithmetical Complexity of Teaching Models”](https://doi.org/10.1007/978-3-319-46379-7_10), *Algorithmic Learning Theory* (ALT 2016), LNCS 9925, pp. 145–160. Locators refer to [arXiv:1610.08590v1](https://arxiv.org/abs/1610.08590v1): Definition 6 and Theorem 7, including its reduction from INF.
