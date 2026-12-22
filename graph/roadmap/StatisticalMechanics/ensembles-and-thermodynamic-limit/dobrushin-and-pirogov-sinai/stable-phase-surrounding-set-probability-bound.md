# Failure of a stable-phase surrounding set is exponentially unlikely

Two finite-volume samples of the same stable Blume–Capel phase are exponentially likely to agree on a ground-state boundary surrounding a fixed inner box.

Let $\beta>\beta_0$, let $(\lambda,h)\in U_\beta^q$, and fix the resulting stable label $q\in\{+,0,-\}$. For finite $c$-connected $\Lambda,\Delta\supset B(2n)$, sample

$$
(\omega,\omega')\sim
P^q_{\Lambda,\Delta}=\mu^q_\Lambda\otimes\mu^q_\Delta
$$

from the restricted measures. A set $D$ is *$q$-surrounding* when it is connected,

$$
B(n)\subset D\subset B(2n),
$$

and $\omega_i=\omega'_i=q$ for every $i\in\partial_{\mathrm{ex}}D$. Let $C_{n,q,q}$ be the event that at least one such set exists.

**Lemma (surrounding-set estimate).** At sufficiently low temperature there is $\tau'=\tau'(\beta)>0$ such that, uniformly in $\Lambda$ and $\Delta$,

$$
P^q_{\Lambda,\Delta}(C_{n,q,q}^{\mathrm c})
 \le 2|B(n)|e^{-\tau'n}.
$$

## Depends on

- [External-contour probabilities are bounded by products of contour weights](external-contour-probability-bound.md): probabilities of prescribed external contours
- [A maximizing truncated phase recovers the original contour model](maximizing-truncated-phase-recovers-original-contour-weights.md): stable labels and exponential stability of their original activities

## Proof depends on

- [External-contour probabilities are bounded by products of contour weights](external-contour-probability-bound.md): reduction of a bad crossing to alternating chains of external contours
- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): exponential bounds for truncated activities
- [A maximizing truncated phase recovers the original contour model](maximizing-truncated-phase-recovers-original-contour-weights.md): Theorem 7.35, which identifies those truncated activities with the original stable-phase activities
- [Exponentially stable contour weights give a convergent pressure](tau-stable-contour-weights-give-a-convergent-pressure.md): the contour-counting estimate of Lemma 7.30

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Lemma 7.42 and equations (7.101)–(7.103), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
