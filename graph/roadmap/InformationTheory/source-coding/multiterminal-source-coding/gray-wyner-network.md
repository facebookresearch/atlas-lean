# Gray–Wyner source coding network

For two sources described through one common link and two private links to two receivers, each recovering one source losslessly, the achievable rate triples are characterized by a single auxiliary common variable.

**Theorem (Gray–Wyner, 1974).** Let $(X_i, Y_i)$ be i.i.d. with law $P_{XY}$ on finite alphabets. An encoder observing $(X^n, Y^n)$ sends a common message at rate $R_0$ to both receivers and private messages at rates $R_1$ and $R_2$ to receivers 1 and 2; receiver 1 must recover $X^n$ from the common and first private message, and receiver 2 must recover $Y^n$ from the common and second private message, both with vanishing error probability. The closure of the achievable region is the set of $(R_0, R_1, R_2)$ with

$$
R_0 \ge I(X, Y; W), \quad R_1 \ge H(X \mid W), \quad R_2 \ge H(Y \mid W)
$$

for some conditional law $P_{W|XY}$ with $|\mathcal{W}| \le |\mathcal{X}||\mathcal{Y}| + 2$.

## Expansion

Achievability: cover $(X^n, Y^n)$ with a codebook of about $2^{nI(XY;W)}$ sequences $W^n$, send the index on the common link, and compress $X^n$ and $Y^n$ conditionally on $W^n$ at rates $H(X \mid W)$ and $H(Y \mid W)$. Converse: identify $W_i = (M_0, X^{i-1}, Y^{i-1})$ and apply Fano's inequality and the chain rule. The region contains the extreme points that define Wyner's common information.

Key unstated prerequisites needed before this node is ready for formalization:

- Covering lemma and conditional lossless compression given a common codeword.
- Fano's inequality and single-letterization by time sharing.

## Depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Covering lemma](../covering-lemma.md)

## Sources

- R. M. Gray and A. D. Wyner, "Source coding for a simple network", *Bell System Technical Journal* 53(9) (1974), 1681–1721, [doi:10.1002/j.1538-7305.1974.tb02812.x](https://doi.org/10.1002/j.1538-7305.1974.tb02812.x) (main rate-region theorem).
