# A maximizing truncated phase recovers the original contour model

Where a Blume–Capel truncated pressure is maximal, its cutoff is inactive for every contour, so the truncated and physical contour models coincide.

For $\beta>\beta_0$, the pressure-approximant and large-cluster bounds make the limits

$$
\widehat\psi^q=\lim_{n\to\infty}\widehat\psi_n^q,
\qquad
\widehat\psi=\max_{q\in\{+,0,-\}}\widehat\psi^q
$$

well defined on $U$. Set

$$
U_\beta^q
 =\{(\lambda,h)\in U:
      \widehat\psi^q(\lambda,h)=\widehat\psi(\lambda,h)\}.
$$

These three closed regions cover $U$.

**Theorem (recovery of a stable phase).** For sufficiently large $\beta$, if $(\lambda,h)\in U_\beta^q$, then every type-$q$ contour satisfies

$$
\widehat w^q(\gamma)=w^q(\gamma).
$$

Consequently the original type-$q$ activities are exponentially stable, and the thermodynamic pressure is

$$
\psi(\lambda,h)
 =\lim_{n\to\infty}\frac1{\beta|B(n)|}\log Z^q(B(n))
 =\widehat\psi^q(\lambda,h).
$$

In particular, throughout $U$,

$$
\psi(\lambda,h)=\max_{q\in\{+,0,-\}}\widehat\psi^q(\lambda,h).
$$

## Depends on

- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): convergence of the truncated-pressure approximants and the criterion under which truncation is inactive
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): Theorem 7.29 and Lemma 7.31, giving the limiting cluster series and its tail
- [Truncated Blume–Capel contour weights and pressures](truncated-blume-capel-contour-weights-and-pressures.md): original and truncated activities
- [Blume–Capel model, ground-state energies, and Peierls constant](blume-capel-model-ground-state-energies-and-peierls-constant.md): the thermodynamic pressure

## Proof depends on

- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): the limiting version of the cutoff-inactivity estimate and equation (7.85)
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): equations (7.91)–(7.92)
- [Pirogov–Sinai contour partition function as a polymer model](pirogov-sinai-contour-polymer-representation.md): identification of the recovered polymer partition function with the physical restricted partition function

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Theorem 7.35 and equations (7.91)–(7.94), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
