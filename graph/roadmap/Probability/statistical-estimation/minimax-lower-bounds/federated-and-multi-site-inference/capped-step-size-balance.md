# Capped step-size balance for a three-term bound

Let $a,\hat t>0$ and $b,c\ge0$ be real numbers. Define $t$ as the minimum of $\hat t$, the threshold $(a/b)^{1/2}$ when $b>0$, and the threshold $(a/c)^{1/3}$ when $c>0$. A threshold with zero denominator is omitted; when $b=c=0$, take $t=\hat t$. Then $0<t\le\hat t$ and

$$
\frac at+bt+ct^2\le\frac a{\hat t}+2\sqrt{ab}+2(a^2c)^{1/3}.
$$

## Proof

Taking reciprocals in the defining minimum shows that $a/t$ is the maximum of $a/\hat t$, $\sqrt{ab}$, and $(a^2c)^{1/3}$, where an omitted threshold contributes zero. The maximum is at most the sum of those three nonnegative numbers. Also $bt\le\sqrt{ab}$ and $ct^2\le(a^2c)^{1/3}$ by the respective thresholds, with equality at zero when the corresponding coefficient vanishes. Adding these bounds proves the claim. The chosen step gives an upper bound; it need not minimize the sum exactly.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, [*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*](https://arxiv.org/pdf/1910.06378), ICML 2020. Open version: Appendix B.2, proof of Lemma 2 (sub-linear convergence rate), PDF p. 15. This is the scalar step in that proof, with $a$ equal to the initial potential divided by the number of averaged terms and with zero penalty coefficients treated explicitly.
