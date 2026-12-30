# A continuous chordal SLE trace is transient

Let $\mathbb H$ be the open upper half-plane, and fix $\kappa\ge 0$. Let $g_t:H_t\to\mathbb H$ be the chordal $\mathrm{SLE}_\kappa$ maps with coefficient $2$ and driver $W_t=\sqrt{\kappa}B_t$, where $B$ is standard real Brownian motion started at zero. Set $f_t=g_t^{-1}$. Suppose that almost surely the limits $\gamma(t)=\lim_{y\downarrow 0} f_t(W_t+iy)$ exist for all $t\ge 0$, form a continuous path in $\overline{\mathbb H}$, and generate the domains in the sense that $H_t$ is the unbounded connected component of $\mathbb H\setminus\gamma([0,t])$ for each $t$.

Then almost surely $\lim_{t\to\infty}|\gamma(t)|=\infty$. The statement is conditional on continuous generation, including at $\kappa=8$.

## Depends on

- [Chordal Schramm–Loewner evolution](../../../Analysis/complex-analysis/geometric-function-theory/loewner-equation/basic-objects-of-the-chordal-loewner-equation/is-chordal-sle.md)
- [Ordinary chordal SLE trace](../../stochastic-calculus/capacity-two-chordal-loewner-trace-and-hausdorff/is-ordinary-chordal-sle.md)

## Proof depends on

- [Continuous radial limits generate chordal Loewner hulls](loewner-radial-limits-generate-hulls.md) — for continuous extension of the inverse maps and identification of boundary tips under restarting the flow.
- Brownian scaling and the domain Markov property for the shifted Loewner flow (Rohde–Schramm, §2.1).
- Simplicity and absence of real boundary visits after time zero for $0<\kappa\le 4$ (Theorem 6.1), and the fixed-real-point nonapproach estimates in the proof of Lemma 7.2.
- The initial half-disk inclusion for $\kappa>4$ (Lemma 7.3 and the §7 update). Its inputs are finite swallowing times, the positive probability of swallowing an interval without a trace visit for $4<\kappa<8$, the absence of swallowing without a trace visit for $\kappa\ge 8$, the zero-area hull boundary estimate, and Blumenthal's zero–one law.

## Proof outline

It suffices to show that $D=\inf_{s\ge 1}|\gamma(s)|$ is positive almost surely. Indeed, Brownian scaling makes the infimum after time $T>0$ equal in law to $\sqrt T D$. For every fixed radius $R>0$, the probability of a visit to the closed disk of radius $R$ after time $T$ is at most $\mathbb P(D\le R/\sqrt T)$, which tends to zero. Taking integer radii gives transience. For $\kappa=0$, the formula $\gamma(t)=2i\sqrt t$ gives $D>0$ directly.

For $0<\kappa\le 4$, the initial simple slit has two boundary accesses over the origin. Under the time-one map their images are two real points distinct from $W_1$. Conditionally on the driving path up to time one, the mapped and recentered future trace is a fresh chordal SLE trace. The real-point estimates give positive separation from each of those two shifted real points, so the original future trace cannot approach the origin.

For $\kappa>4$, the initial half-disk inclusion gives $r>0$ such that $H_1$ is disjoint from $\{z\in\mathbb H:|z|<r\}$. All subsequent tips lie in $\overline{H_1}$ by nesting and the boundary-limit representation, so $D\ge r$. For the half-disk inclusion, the argument for $4<\kappa<8$ uses the positive probability of swallowing an interval of boundary images without visiting it. For $\kappa\ge 8$, if the origin remained accessible in the sense of belonging to the closure of every surviving domain, the Markov property at the finite hitting time of a fixed interior point would force that point to stay on the boundaries of all later hulls. Fubini would then contradict zero area of the boundary at a fixed time. In both regimes, scaling, monotonicity of the surviving domains, and the zero–one law upgrade positive probability of separation from the origin to almost sure separation at every positive time.

## Sources

- S. Rohde and O. Schramm, *Basic properties of SLE*, Ann. of Math. 161 (2005), 883–924, [published text](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n2-p07.pdf), §2.1, Corollary 5.3, Theorem 6.1, Theorem 6.4 and Lemmas 6.5–6.6 (§6), and Theorem 7.1, Lemmas 7.2–7.3, and the update in §7 (pp. 909–911).
