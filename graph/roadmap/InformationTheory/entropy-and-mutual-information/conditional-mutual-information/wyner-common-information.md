# Wyner common information

Wyner's common information of two random variables, the minimum of I(XY;W) over W making them conditionally independent, is the least common rate in the Gray–Wyner network at total rate H(X,Y) and the least shared randomness rate for distributed simulation.

**Theorem (Wyner, 1975).** Let $(X, Y)$ have law $P_{XY}$ on finite alphabets and define

$$
C_{\mathrm{W}}(X; Y) = \min\{I(X, Y; W) : X - W - Y \text{ is a Markov chain}\},
$$

the minimum over conditional laws $P_{W \mid XY}$ on finite alphabets (an alphabet of size $|\mathcal{X}||\mathcal{Y}|$ suffices). Then $I(X; Y) \le C_{\mathrm{W}}(X; Y) \le \min\{H(X), H(Y)\}$, and $C_{\mathrm{W}}(X; Y)$ equals:

1. the minimum common rate $R_0$ over achievable rate triples $(R_0, R_1, R_2)$ of the Gray–Wyner network with $R_0 + R_1 + R_2 = H(X, Y)$; and
2. the minimum rate of shared uniform randomness that two separate processors, each with private randomness, need to generate $(\hat X^n, \hat Y^n)$ whose joint law is close to $P_{XY}^{\otimes n}$ in normalized relative entropy, $\frac1n D(P_{\hat X^n \hat Y^n} \| P_{XY}^{\otimes n}) \to 0$.

## Expansion

For 1, the Gray–Wyner region shows that $R_0 + R_1 + R_2 = H(X, Y)$ forces $I(X; Y \mid W) = 0$ for the optimizing $W$, so $R_0 \ge I(X, Y; W)$ with $X - W - Y$. For 2, generate a codebook of $2^{nR}$ sequences $W^n$; each processor applies its channel $P_{X \mid W}$ or $P_{Y \mid W}$ to the shared codeword. A soft-covering (resolvability) lemma shows the output approximates the target when $R > I(X, Y; W)$, and a converse via the chain rule shows $R \ge C_{\mathrm{W}}$.

Key unstated prerequisites needed before this node is ready for formalization:

- The Gray–Wyner network rate region.
- Soft covering (channel resolvability) for approximating product distributions.

## Depends on

- [Conditional mutual information of a finite joint law](finite-conditional-mutual-information.md)
- [Mutual information of a finite joint law](finite-mutual-information.md)

## Proof depends on

- [Conditional mutual information of a finite joint law](finite-conditional-mutual-information.md)
- [Mutual information of a finite joint law](finite-mutual-information.md)
- [Gray–Wyner source coding network](../../source-coding/multiterminal-source-coding/gray-wyner-network.md)
- [Covering lemma](../../source-coding/covering-lemma.md)

## Sources

- A. D. Wyner, "The common information of two dependent random variables", *IEEE Transactions on Information Theory* 21(2) (1975), 163–179, [doi:10.1109/TIT.1975.1055346](https://doi.org/10.1109/TIT.1975.1055346) (main theorems).
