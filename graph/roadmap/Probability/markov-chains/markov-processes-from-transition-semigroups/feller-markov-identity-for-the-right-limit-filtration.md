# The Markov identity for the right-limit natural filtration of a Feller process

Let $X$ be the càdlàg coordinate realization of a Feller semigroup $(T_t)_{t\ge0}$ on a compact metric space $E$, with any fixed Borel initial law. Thus $T_t$ acts on $C(E)$ by a strongly continuous semigroup of positive unital contractions. Write $K_t$ for the representing Markov kernel and $K_tf(x)=\int_E f(y)\,K_t(x,dy)$. Put $\mathcal F_s=\sigma(X_u:0\le u\le s)$ and $\mathcal G_s=\bigcap_{v>s}\mathcal F_v$. For all $s,t\ge0$ and every bounded Borel $f:E\to\mathbb R$,

$$
\mathbb E[f(X_{s+t})\mid\mathcal G_s]=K_tf(X_s)\qquad\text{almost surely}.
$$

## Depends on

- [Càdlàg realization by right limits of a compact Feller process](right-limit-realization-of-a-feller-process.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Dominated convergence](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)

## Proof

Fix $A\in\mathcal G_s$ and first take $f\in C(E)$ and $t>0$. Since $A\in\mathcal F_{s+h}$ for $0<h<t$, the natural-filtration Markov identity gives

$$
\mathbb E[\mathbf 1_A f(X_{s+t})]
=\mathbb E[\mathbf 1_A T_{t-h}f(X_{s+h})].
$$

As $h\downarrow0$, $T_{t-h}f\to T_tf$ uniformly. Right continuity of $X$ and continuity of $T_tf$ give convergence of the evaluations to $T_tf(X_s)$. They are bounded by $\|f\|_\infty$. Thus the two finite measures $B\mapsto\mathbb P(A\cap\{X_{s+t}\in B\})$ and $B\mapsto\mathbb E[\mathbf 1_A K_t(X_s,B)]$ agree on continuous tests. Both have mass $\mathbb P(A)$: if it is positive, normalize and apply determination by continuous functions; otherwise both vanish. Integrating bounded Borel tests now gives the conditional identity, since $K_tf(X_s)$ is $\mathcal G_s$-measurable. At $t=0$ it follows directly from $K_0(x,\cdot)=\delta_x$.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Ch. 4, proof of Theorem 2.7, equation (2.32) with a constant stopping time; equations (1.16)–(1.17) for the Borel-test formulation.
