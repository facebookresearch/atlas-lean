# Strong lumpability onto the image of a finite Markov chain

Let $S,S'$ be finite nonempty sets and let $\varphi:S\to S'$ be
**surjective**. Put $V(x,a)=\mathbf1_{\{\varphi(x)=a\}}$.
If $P$ is stochastic and $PV=VP'$ for a real matrix $P'$ on $S'$, then
$P'$ is stochastic and, for every initial law, $\varphi(X_n)$ is a
Markov chain with matrix $P'$. Its Markov property holds both for the
filtration of $X$ relative to which $X$ is Markov and for its own
natural filtration.

If $Q$ is a rate matrix on $S$ and $QV=VQ'$, then $Q'$ is a rate matrix,
and for every $t\ge0$,

$$e^{tQ}V=Ve^{tQ'}.$$

The image of the canonical finite-state continuous-time chain has the
law of a chain with generator $Q'$. Its Markov property holds relative
to the natural filtration of $X$ and therefore its own natural filtration.
Equivalently, for bounded $g:S'\to\mathbb R$ and $0\le s\le t$,

$$\mathbb E[g(\varphi(X_t))\mid\mathcal F_s^X]
 =(e^{(t-s)Q}Vg)(X_s)=(e^{(t-s)Q'}g)(\varphi(X_s)).$$

For an arbitrary nonsurjective map, apply the result to $\varphi(S)$.
One may extend the quotient chain outside that image only by separately
choosing stochastic rows or rate-matrix rows there; the intertwining
equation does not impose them.

## Sources

- The finite matrix, conditional-expectation and unused-row arguments are derived here. The canonical path's finite-dimensional law is the precise continuous-time prerequisite.
