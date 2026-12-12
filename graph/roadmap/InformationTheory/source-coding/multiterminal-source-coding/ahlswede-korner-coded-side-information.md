# Ahlswede–Körner source coding with coded side information

When one source must be reproduced losslessly with help from a rate-limited description of a correlated source, the achievable rate region is characterized by a single auxiliary variable satisfying a Markov condition.

**Theorem (Ahlswede–Körner, 1975).** Let $(X_i, Y_i)$ be i.i.d. with law $P_{XY}$ on finite alphabets. Encoder 1 observes $X^n$ and sends an index $M_1$ at rate $R_1$; encoder 2 (the helper) observes $Y^n$ and sends an index $M_2$ at rate $R_2$; the encoders do not interact, and the decoder must recover $X^n$ from $(M_1, M_2)$ with error probability tending to $0$. Rates are in bits. The closure of the set of achievable $(R_1, R_2)$ is

$$
\{(R_1, R_2) : R_1 \ge H(X \mid U),\ R_2 \ge I(Y;U) \text{ for some } P_{U|Y} \text{ with } |\mathcal{U}| \le |\mathcal{Y}| + 2\},
$$

where the joint law is $P_{XY} P_{U|Y}$, so that $U - Y - X$ is a Markov chain.

## Expansion

Achievability: the helper covers $Y^n$ by a codebook of about $2^{nI(Y;U)}$ sequences $U^n$ and sends the index; encoder 1 sends a Slepian–Wolf bin index of $X^n$ at rate $H(X \mid U)$, and the decoder recovers $X^n$ using $U^n$ as side information. Converse: let $U_i = (M_2, Y^{i-1})$. Since the pairs are i.i.d. and $M_2$ is a function of $Y^n$, the past $X^{i-1}$ depends on $(X_i, Y_i^n, M_2)$ only through $Y^{i-1}$, so $X^{i-1}$ is exactly conditionally independent of $X_i$ given $(M_2, Y^{i-1})$, and $U_i - Y_i - X_i$ is a Markov chain. Fano's inequality then gives

$$
nR_1 \ge H(X^n \mid M_2) - n\varepsilon_n = \sum_i H(X_i \mid M_2, X^{i-1}) - n\varepsilon_n \ge \sum_i H(X_i \mid M_2, X^{i-1}, Y^{i-1}) - n\varepsilon_n = \sum_i H(X_i \mid U_i) - n\varepsilon_n,
$$

and separately $nR_2 \ge H(M_2) \ge I(M_2; Y^n) = \sum_i I(M_2; Y_i \mid Y^{i-1}) = \sum_i I(U_i; Y_i)$, using the independence of $Y_i$ and $Y^{i-1}$. A time-sharing variable makes the bounds single-letter, and the support lemma reduces the alphabet of $U$ to $|\mathcal{Y}| + 2$ while preserving $P_Y$, $H(X \mid U)$ and $I(Y; U)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Lossless source coding with a coded helper and its achievability by covering and binning.
- The exact conditional independence $X^{i-1} \perp X_i \mid (M_2, Y^{i-1})$ and the Markov chain $U_i - Y_i - X_i$.
- The support lemma (Carathéodory) for the cardinality bound.

## Depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Covering lemma](../covering-lemma.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Data-processing inequality](../../information-inequalities/data-processing-inequality/measure-mutual-information-comp-le.md)

## Sources

- R. Ahlswede and J. Körner, "Source coding with side information and a converse for degraded broadcast channels", *IEEE Transactions on Information Theory* 21(6) (1975), 629–637, [doi:10.1109/TIT.1975.1055469](https://doi.org/10.1109/TIT.1975.1055469) (the rate region theorem with its single-letter characterization and cardinality bound).
