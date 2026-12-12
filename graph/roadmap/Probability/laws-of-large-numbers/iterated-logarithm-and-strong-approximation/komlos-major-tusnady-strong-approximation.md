# Komlós-Major-Tusnády strong approximation of partial sums

Under a finite exponential moment, partial sums of i.i.d. centred unit-variance variables can be coupled with Brownian motion so that the error is O(log n) almost surely, the optimal rate.

**Theorem (Komlós, Major and Tusnády).** Let $F$ be a distribution function with mean $0$, variance $1$ and $\int e^{t|x|}dF(x)<\infty$ for some $t>0$. Then on a suitable probability space there are independent random variables $X_1,X_2,\dots$ with distribution $F$ and a standard Brownian motion $(W(s))_{s\ge0}$ such that, with $S_n=X_1+\dots+X_n$, there are constants $C,K,\lambda>0$ depending only on $F$ with

$$
P\Big(\max_{k\le n}|S_k-W(k)|>C\log n+x\Big)\le Ke^{-\lambda x}\qquad(x>0,\ n\ge1),
$$

and consequently $|S_n-W(n)|=O(\log n)$ almost surely. The rate $\log n$ cannot be improved unless $F$ is normal. If instead $\int|x|^pdF(x)<\infty$ for some $p>2$, the coupling can be chosen with $|S_n-W(n)|=o(n^{1/p})$ almost surely.

## Expansion

The construction is dyadic (the Hungarian construction): one first couples $S_{2^m}$ with $W(2^m)$ by quantile transformation, then recursively couples the conditional laws of left halves given the sums, using sharp conditional quantile (Tusnády-type) inequalities that compare the conditional law of $S_k$ given $S_{2k}$ with the corresponding Gaussian conditional law. Summing errors across $\log n$ dyadic levels gives the logarithmic bound. Pages needed: quantile coupling, the conditional quantile inequality and the dyadic summation lemma.

## Depends on

- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Proof depends on

- [Donsker's invariance principle](../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- J. Komlós, P. Major and G. Tusnády, An approximation of partial sums of independent RV's, and the sample DF. I, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 32 (1975), 111-131, main theorem, <https://doi.org/10.1007/BF00533093>
- J. Komlós, P. Major and G. Tusnády, An approximation of partial sums of independent RV's, and the sample DF. II, Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 34 (1976), 33-58, main theorem, <https://doi.org/10.1007/BF00532688>
