# The two-branch net has no deterministic equivalent at any initial counter

Let $\Sigma$ be a finite alphabet and choose three distinct letters outside it, written `#`, `$`, and `%`. Let $G$ be the union of two one-state one-counter nets. Each state is accepting; each letter acts by a self-loop. Both states have effect $0$ on letters of $\Sigma$ and effect $+1$ on `#`. The first state has effects $-1$ on `$` and $0$ on `%`; the second has effects $0$ on `$` and $-1$ on `%`.

For every initial counter $c\in\mathbb N$, there is no deterministic one-counter net $D$ over the same alphabet with $\mathcal L(G,c)=\mathcal L(D,0)$.

## Depends on

- [Determinization notions for one-counter nets](determinization-notions-for-one-counter-nets.md)

## Proof depends on

None.

## Sources

- Shaull Almagor and Asaf Yeshurun, [*Determinization of One-Counter Nets*](https://doi.org/10.4230/LIPIcs.CONCUR.2022.18), CONCUR 2022, §4.2, Figure 3 and the paragraph introducing $G$ in the proof of Theorem 9, p. 18:7.
