# The three-variable entropy predicate

Let $Y_1,Y_2,Y_3$ be jointly distributed discrete random variables with finite entropies. For a discrete tuple $T$ with probabilities $p_T(t)$, write $H(T)=-\sum_{t:p_T(t)>0}p_T(t)\log_2 p_T(t)$ for its entropy in bits. Define $\operatorname{TRIPLE}(Y_1,Y_2,Y_3)$ to hold when, for each $1\le j<k\le 3$,

$$
H(Y_1,Y_2,Y_3)=H(Y_j,Y_k)=H(Y_j)+H(Y_k).
$$

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

None.

## Sources

- C. T. Li, "The undecidability of conditional affine information inequalities and conditional independence implication with a binary constraint", IEEE Transactions on Information Theory 68 (2022), 7685–7701, doi:10.1109/TIT.2022.3190800; arXiv:2104.05634v4, Section IV-A, equation (1), p. 5.
