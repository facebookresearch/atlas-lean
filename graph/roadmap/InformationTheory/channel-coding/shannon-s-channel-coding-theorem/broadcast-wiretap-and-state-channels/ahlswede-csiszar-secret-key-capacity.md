# Ahlswede–Csiszár and Maurer secret key capacity

Two terminals observing correlated memoryless sources and talking over a public authenticated channel can agree on a secret key at rate I(X;Y) when the eavesdropper has no side information, and in general at a rate between explicit single-letter bounds.

**Theorem (Ahlswede–Csiszár, 1993; Maurer, 1993).** Let $(X_i, Y_i, Z_i)$ be i.i.d. with law $P_{XYZ}$ on finite alphabets; terminals A and B observe $X^n$ and $Y^n$ respectively, may use private randomness $U_A$, $U_B$ independent of each other and of the sources, and exchange public messages $F$ over a noiseless authenticated public channel; an eavesdropper observes $Z^n$ and $F$. A key rate $R \ge 0$ is achievable if for every $n$ there are a finite key set $\mathcal{K}_n$ and keys $K_A$, $K_B \in \mathcal{K}_n$ computed by A from $(X^n, U_A, F)$ and by B from $(Y^n, U_B, F)$ such that

$$
P[K_A \ne K_B] \to 0, \qquad \frac1n I(K_A; F, Z^n) \to 0, \qquad \frac1n \bigl(\log_2 \lvert \mathcal{K}_n \rvert - H(K_A)\bigr) \to 0, \qquad \frac1n \log_2 \lvert \mathcal{K}_n \rvert \to R .
$$

Let $S$ be the supremum of achievable rates with unrestricted interactive public discussion and $S_{\to}$ the supremum with one-way discussion from A to B. Then, with mutual informations in bits,

$$
\max\{I(X;Y) - I(X;Z),\ I(Y;X) - I(Y;Z)\} \le S \le \min\{I(X;Y),\ I(X;Y \mid Z)\},
$$

and if $Z$ is constant (no eavesdropper side information) then $S_{\to} = S = I(X;Y)$.

## Expansion

Lower bounds: A sends a Slepian–Wolf bin index of $X^n$ at rate $H(X \mid Y)$, B recovers $X^n$, and both apply privacy amplification (a randomly chosen hash) to extract about $n[H(X \mid Z) - H(X \mid Y)] = n[I(X;Y) - I(X;Z)]$ nearly uniform bits secret from $(F, Z^n)$; reversing roles gives the other term. Upper bounds: because the key is nearly uniform on a set of size $2^{nR + o(n)}$ and $K_A = K_B$ with high probability, Fano's inequality bounds $H(K_A \mid K_B) = o(n)$, so $nR \lesssim I(K_A; K_B \mid F, Z^n) + o(n)$, and quantities such as $I(X^n; Y^n \mid F)$ and $I(X^n; Y^n \mid F, Z^n)$ do not increase under public discussion, giving $I(X;Y)$ and $I(X;Y \mid Z)$. The uniformity and cardinality conditions exclude keys whose entropy is concentrated on rare events.

Key unstated prerequisites needed before this node is ready for formalization:

- Slepian–Wolf binning (information reconciliation).
- Privacy amplification by universal hashing.
- Monotonicity of conditional mutual information under public discussion.

## Depends on

- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Slepian–Wolf theorem](../../../source-coding/slepianwolf-theorem.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)

## Sources

- R. Ahlswede and I. Csiszár, "Common randomness in information theory and cryptography I: Secret sharing", *IEEE Transactions on Information Theory* 39(4) (1993), 1121–1132, [doi:10.1109/18.243431](https://doi.org/10.1109/18.243431) (main theorems).
- U. M. Maurer, "Secret key agreement by public discussion from common information", *IEEE Transactions on Information Theory* 39(3) (1993), 733–742.
