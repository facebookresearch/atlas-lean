# One- and two-center estimates for perfect Brownian excursion counts

The prescribed count bands have a uniform one-center lower bound, and the probabilities at different centers are comparable up to a fixed factor. For two centers the normalized joint probability is controlled by the first scale at which their disks are disjoint.

Fix $0<a<2$ and use the square $S$, scales $\varepsilon_k$, and $n$-perfect condition from [the occupation transfer for perfect centers](perfect-brownian-excursion-occupation-transfer.md). For $n\ge2$, tile $S$ by squares of side $2\varepsilon_n$, with centers $x_{n,i}$. Let $Y_{n,i}$ indicate that $x_{n,i}$ is $n$-perfect, and write

$$
q_{n,i}=\mathbb E Y_{n,i},\qquad Q_n=\inf_{x\in S}\mathbb P(x\text{ is }n\text{-perfect}).
$$

There are constants $c>0$, $C<\infty$, and a deterministic sequence $\delta_k\ge0$ with $\delta_k\to0$ such that, for every $n\ge2$ and $i$,

$$
q_{n,i}\ge Q_n\ge\varepsilon_n^{a+\delta_n},\qquad Q_n\ge c q_{n,i}.
$$

For $i\ne j$, set $\ell=\min\{k:D(x_{n,i},\varepsilon_k)\cap D(x_{n,j},\varepsilon_k)=\varnothing\}$. Then $2\le\ell\le n$, and

$$
\mathbb E[Y_{n,i}Y_{n,j}]
\le C Q_n^2\varepsilon_\ell^{-a-\delta_\ell}.
$$

In particular the same bound holds with $q_{n,i}q_{n,j}$ in place of $Q_n^2$. These are uniform bounds, not an assertion that different centers have equal probabilities or that the joint probability is asymptotic to the bound.

## Depends on

- [Occupation at centers with prescribed Brownian excursion counts](perfect-brownian-excursion-occupation-transfer.md), for the definition of the count-band event.

## Proof depends on

- [The geometric law of nested Brownian excursions](geometric-law-of-nested-brownian-excursions.md).

## Expansion

Separate the one-center comparison in Lemma 7.1 from the Stirling bounds on the count transitions in Lemma 7.2. For the two-center bound, first develop Lemma 7.3 and the comparison of excursions in Lemma 7.4, including its Poisson kernel and Harnack estimates in Section 9. Then apply Lemma 8.1 at the first scale with disjoint disks. Keep the distinction between the conditional probability of the count bands after reaching the first small circle and the unconditional probability that a center is perfect.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Lemma 3.2, equations (3.11)–(3.13), and Lemmas 7.1 and 8.1.
