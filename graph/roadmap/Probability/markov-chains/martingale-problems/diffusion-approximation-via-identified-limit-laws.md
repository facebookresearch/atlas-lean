# Tightness, identification and uniqueness give convergence of the rescaled Markov chains

Let $E$ be a compact metric space and $T>0$. For each $N\ge 1$ let $(Y_k^N)_{k\ge 0}$ be a Markov chain in $E_N\subseteq E$ and put

$$
X_t^N=Y_{\lfloor tM_N\rfloor}^N,\qquad 0\le t\le T,
$$

where the positive time scales $M_N$ tend to infinity. Any state scaling is included in the embedding of $E_N$ into $E$. Let $A$ have domain in $C(E)$ and let $\mu$ be a Borel probability measure on $E$. Assume the laws of $X^N$ are tight on $D([0,T],E)$ with its $J_1$ topology, and $X_0^N$ converges in law to $\mu$. Assume every weak subsequential limit is the path law of a solution of the $(A,\mu)$ martingale problem on $[0,T]$, and there is at most one solution law on that path space, for instance by [duality](uniqueness-for-martingale-problems-on-a-metric-space-by-duality.md).

Then a solution law exists, is unique, and the laws of the entire sequence $X^N$ converge weakly to it on $D([0,T],E)$. The assumption identifying subsequential limits is separate from the compactness and uniqueness assumptions. No continuity of the limit paths is asserted here; for C-tight laws see [C-tight diffusion approximation gives a continuous solution law](c-tight-diffusion-approximation-continuous-limit.md).

## Depends on

- [Skorokhod space with the $J_1$ topology](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [The Skorokhod space is Polish](../../convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [A tight sequence with at most one weak subsequential limit converges](tight-laws-with-one-subsequential-limit.md)
- [Finite-dimensional distributions determine path laws](../../convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md), if uniqueness is supplied as equality of finite-dimensional distributions.

## Related topics

The [neutral Wright–Fisher generator normalization](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/diffusion-limit-of-the-wright-fisher-model/tendsto-wf-generator.md) ($M$ gene copies, $M$ generations per unit of time, coefficient $x(1-x)/2$) is an example of a generator approximation, not a statement of path-law convergence. For the time and sampling conventions in that example, see Ethier and Kurtz, Chapter 10, §1, equations (1.12), (1.20), and (1.22)–(1.27), with $M=2N$ gene copies in their notation.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 3, §2 and Theorem 2.2. This is the finite-horizon version of the compactness and uniqueness step at the end of the proof of Chapter 4, Theorem 8.10. Here the identification of the limit points is a hypothesis, not a consequence of the generator assumptions in that theorem.
