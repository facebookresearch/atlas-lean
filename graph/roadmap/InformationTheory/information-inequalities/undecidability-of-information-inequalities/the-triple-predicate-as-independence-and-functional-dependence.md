# The three-variable entropy predicate as independence and functional dependence

Let $Y_1,Y_2,Y_3$ be jointly distributed discrete random variables, with values in countable sets, whose entropies $H(Y_1),H(Y_2),H(Y_3)$ are finite. Then the joint entropies of every pair and of the triple are finite too, with $H(Y_j,Y_k)\le H(Y_j)+H(Y_k)$ and $H(Y_1,Y_2,Y_3)\le H(Y_1)+H(Y_2)+H(Y_3)$, and $\operatorname{TRIPLE}(Y_1,Y_2,Y_3)$, as defined on [the three-variable entropy predicate](three-variable-entropy-predicate.md), holds if and only if

1. $Y_1,Y_2,Y_3$ are pairwise independent, and
2. for each $i$, with $\{j,k\}=\{1,2,3\}\setminus\{i\}$, there is a function $f_i$ with $Y_i=f_i(Y_j,Y_k)$ almost surely.

## Depends on

- [The three-variable entropy predicate](three-variable-entropy-predicate.md)
- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Pointwise bound underlying Gibbs' inequality](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/mul-log-div-le-sub.md), in natural logarithms, used in bits as $p\log_2(q/p)\le(q-p)/\ln2$, for the finiteness of the joint entropies and for $H(Y_j)+H(Y_k)-H(Y_j,Y_k)\ge 0$ with equality only for independent variables

## Related results

- [Mutual information vanishes exactly under independence](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information-to-measure-eq.md)

## Expansion

The proof writes the two kinds of differences of entropies as a relative entropy and as a conditional entropy, both nonnegative: the relative entropy by Gibbs' inequality, not term by term, since single terms $p\log(p/q)$ can be negative, and the conditional entropy because each of its terms is nonnegative. A source check compares the statement with the cited article.

## Sources

- Z. Zhang and R. W. Yeung, "A non-Shannon-type conditional inequality of information quantities", IEEE Transactions on Information Theory 43 (1997), no. 6, 1982–1986 (not read; unverified), as background.

The statement in this form and its proof are derived here.
