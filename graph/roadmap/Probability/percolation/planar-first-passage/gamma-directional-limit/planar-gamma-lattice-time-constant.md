# Planar Gamma time-constant norm on lattice directions

Give each unoriented nearest-neighbor edge of $\mathbb Z^2$ an independent measurable passage time with Gamma law of shape $a>0$ and rate $b>0$. For lattice points $x,y$, write $T(x,y)$ for the infimum of the summed weights over finite nearest-neighbor walks from $x$ to $y$, including the empty walk when $x=y$ and counting a repeated edge each time it is traversed.

There is a deterministic norm $\mu$ on $\mathbb R^2$ such that, for each $z\in\mathbb Z^2$,

$$
\frac{T(0,nz)}{n}\longrightarrow\mu(z)
$$

almost surely and in $L^1$ as $n$ tends to infinity through the positive integers. In particular $\mu(z)>0$ for nonzero $z$; the assertion is not a summability bound for the deviations.

## Depends on

- [Gamma Environment](../gamma-environment.md)
- [Passage Time](../passage-time.md)

## Proof depends on

- [Passage-time triangle inequality](../passage-time-triangle.md)
- [Kingman's subadditive ergodic theorem (nonnegative case)](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/kingman-subadditive.md), for almost-sure convergence of the subadditive passage-time sequence.

- [Positivity of the critical probability (Hammersley's bound)](../../phase-transition/bounds-on-the-critical-probability/pc-pos.md), for $F(0)=0<p_c(\mathbb Z^2)$ in the positivity criterion, since the Gamma law has no atom at zero.

## Expansion

- Add pages, each with its source, for the inputs of the proof that no page states:
  - the subadditive ergodic theorem in the form that gives convergence almost surely and in $L^1$, and a constant limit when the stationary sequences are ergodic (Liggett's version, the survey's Theorem 2.2, p. 8); the linked page gives only almost-everywhere convergence to an invariant integrable limit;
  - ergodicity of each nonzero lattice translation of an independent and identically distributed edge environment, which makes the limit constant;
  - Kesten's positivity criterion $\mu(e_1)>0$ if and only if $F(0)<p_c(d)$ (the survey's Theorem 2.5, which is Theorem 6.1 of Kesten's *Aspects of first-passage percolation*, p. 11), with the passage from $\mu(e_1)>0$ to $\mu(x)>0$ for every nonzero $x$ (Theorem 2.6) and the continuous extension of the limit from rational directions to a norm on $\mathbb R^2$ (properties 1–4, p. 11).

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §2.1, Theorems 2.1–2.2 (pp. 8–9), the extension in (2.4) and Theorems 2.5–2.6 (p. 11). The independent Gamma law has finite mean and no atom at zero, so the moment and positivity hypotheses apply.
