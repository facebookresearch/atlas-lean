# Stable Blume–Capel phases give distinct extremal Gibbs measures

Every stable low-temperature Blume–Capel label has a sequence-independent thermodynamic-limit Gibbs measure, and the measures for distinct stable labels are distinct, extremal, and ergodic.

Use the Blume–Capel model, $\breve U$, and stability regions $U_\beta^q$ from the pressure phase diagram. Connectedness uses $\ell^\infty$ adjacency, and a finite region $\Lambda$ is *$c$-connected* when $\Lambda^c$ is connected. Define

$$
\Upsilon(\beta,\lambda,h)
 =\{q\in\{+,0,-\}:(\lambda,h)\in U_\beta^q\}.
$$

For $q\in\Upsilon(\beta,\lambda,h)$, use the restricted configuration space

$$
\Omega^q_\Lambda
 =\{\omega\in\Omega^{\eta^q}_\Lambda:
     d_\infty(\Gamma(\omega),\Lambda^c)>1\}
$$

and the finite-volume measure from equation (7.23),

$$
\mu^q_{\Lambda;\beta,\lambda,h}(\omega)
 =\frac{e^{-\beta H_{\Lambda;\lambda,h}(\omega)}}
        {Z^q_{\lambda,h}(\Lambda)},
\qquad \omega\in\Omega^q_\Lambda.
$$

**Theorem (stable-phase Gibbs measures).** There is $\beta_0<\infty$ such that, for every $\beta\ge\beta_0$, $(\lambda,h)\in\breve U$, $q\in\Upsilon(\beta,\lambda,h)$, local observable $f$, and exhaustion by finite $c$-connected regions $\Lambda_n\uparrow\mathbb Z^d$, the limit

$$
\mu^q_{\beta,\lambda,h}(f)
 =\lim_{n\to\infty}
  \mu^q_{\Lambda_n;\beta,\lambda,h}(f)
$$

exists, is independent of the exhaustion, and defines a translation-invariant, extremal, ergodic DLR Gibbs measure.

There is $\delta(\beta)>0$, with $\delta(\beta)\to0$ as $\beta\to\infty$, such that

$$
\mu^q_{\beta,\lambda,h}(\sigma_0=q)\ge1-\delta(\beta).
$$

Hence the measures of distinct stable labels are distinct: two coexist on each two-phase line, and three coexist at the triple point.

## Depends on

- [Low-temperature pressure phase diagram of the Blume–Capel model](blume-capel-low-temperature-pressure-phase-diagram.md): stable labels and coexistence regions
- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): DLR measures and finite-volume specifications

## Proof depends on

- [External-contour probabilities are bounded by products of contour weights](external-contour-probability-bound.md): Lemma 7.26 and the one-site Peierls bound
- [Truncated Blume–Capel weights are uniformly stable](truncated-blume-capel-weights-are-uniformly-stable.md): Proposition 7.34
- [A maximizing truncated phase recovers the original contour model](maximizing-truncated-phase-recovers-original-contour-weights.md): Theorem 7.35, which transfers stability to the original activities
- [Failure of a stable-phase surrounding set is exponentially unlikely](stable-phase-surrounding-set-probability-bound.md): Lemma 7.42 and the Cauchy estimate for finite-volume expectations
- [Gibbs specifications and the general DLR equation](gibbs-specification-and-dlr-equation.md): DLR consistency of the thermodynamic limit
- [Uniform exterior-event decorrelation characterizes extremal Gibbs measures](extremality-criterion-for-gibbs-measures.md): Theorem 6.58(4), applied to equation (7.105)
- [Translation-invariant extremal Gibbs measures are ergodic](translation-invariant-extremal-gibbs-measures-are-ergodic.md): Lemma 6.67 and Theorem 6.58, items 1–2, combined as in the proof of the Ising-specific Lemma 6.66

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 7, Theorem 7.41 and equations (7.98)–(7.105), [public Chapter 7 PDF](https://www.unige.ch/~velenik/smbook/Pirogov-Sinai_Theory.pdf), [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
