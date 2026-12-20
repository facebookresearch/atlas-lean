# Lévy's lemma concentration for Haar-random pure quantum states

For any $L$-Lipschitz real function $f$ on the unit sphere of $\mathbb{C}^d$ ($d \ge 2$) and a Haar-random pure state $|\psi\rangle$, values concentrate exponentially around the mean: $\Pr[|f(|\psi\rangle) - \mathbb{E} f| \ge \varepsilon] \le 2 \exp(-2d\varepsilon^2 / (9\pi^3 \ln 2\, L^2))$.

Let $\mathcal{H} = \mathbb{C}^d$ ($d \ge 2$), let $\mathbb{S}^{2d-1} = \{|\psi\rangle \in \mathbb{C}^d : \||\psi\rangle\| = 1\}$ be the unit sphere equipped with the Euclidean metric $\||\psi\rangle - |\phi\rangle\|_2$ and the unique $U(d)$-invariant Haar probability measure $\mu_d$. Call $f : \mathbb{S}^{2d-1} \to \mathbb{R}$ *$L$-Lipschitz* ($L > 0$) if $|f(|\psi\rangle) - f(|\phi\rangle)| \le L\,\||\psi\rangle - |\phi\rangle\|_2$ for all $|\psi\rangle, |\phi\rangle \in \mathbb{S}^{2d-1}$.

(Ledoux 2001, Proposition 2.2 and Theorem 2.3; Hayden–Leung–Winter 2006, Lemma III.1) For every $L$-Lipschitz function $f : \mathbb{S}^{2d-1} \to \mathbb{R}$ and every $\varepsilon > 0$,

$$
\Pr_{|\psi\rangle \sim \mu_d}\Bigl[\bigl|f(|\psi\rangle) - \mathbb{E}[f]\bigr| \ge \varepsilon\Bigr] \le 2 \exp\!\left(-\frac{C_1 (k + 1)\,\varepsilon^2}{L^2}\right) = 2 \exp\!\left(-\frac{2d\,\varepsilon^2}{9\pi^3 \ln 2\; L^2}\right), \qquad C_1 = (9\pi^3 \ln 2)^{-1},
$$

where $k + 1 = 2d$ is the real dimension of $\mathbb{C}^d$ (the sphere is $\mathbb{S}^{k}$ in Hayden–Leung–Winter's notation),

and around a median $M_f$ of $f$,

$$
\Pr_{|\psi\rangle \sim \mu_d}\Bigl[\bigl|f(|\psi\rangle) - M_f\bigr| \ge \varepsilon\Bigr] \le 2 \exp\!\left(-\frac{(d - 1)\,\varepsilon^2}{L^2}\right).
$$

## Proof sketch

By the spherical isoperimetric inequality on $\mathbb{S}^{k-1}$ ($k = 2d \ge 4$, Ledoux 2001, Theorem 2.3), among measurable sets $A \subset \mathbb{S}^{k-1}$ of measure $1/2$, a hemisphere minimizes the measure of its geodesic $\delta$-neighborhood $A_\delta$, whose complement has measure at most $\exp(-(k-2)\delta^2/2) = \exp(-(d-1)\delta^2)$ (yielding the median inequality upon noting Euclidean distance $\||\psi\rangle - |\phi\rangle\|_2 = 2\sin(\theta/2) \le \theta$ is bounded by geodesic distance $\theta$). Integrating the tail converts median deviation to mean deviation with the constant $9\pi^3$ (Hayden–Leung–Winter 2006, Lemma III.1).

## Depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/computational-complexity/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)

## Proof depends on

- [Haar-random states and t-copy indistinguishability](../../../TheoryOfComputation/computational-complexity/pseudorandomness-and-one-way-functions/pseudorandom-quantum-states-and-unitaries/haar-random-states.md)

## Sources

- M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89, American Mathematical Society, 2001, Chapter 2, Proposition 2.2 and Theorem 2.3. <https://doi.org/10.1090/surv/089>
- P. Hayden, D. W. Leung and A. Winter, *Aspects of generic entanglement*, Commun. Math. Phys. 265 (2006), 95–117, Lemma III.1 and Theorem III.3. <https://doi.org/10.1007/s00220-006-1535-6>
