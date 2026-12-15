# Conditional law after a stopping time for a compact Feller process

Let $E$ be a compact metric space and $(T_t)_{t\ge0}$ a strongly continuous semigroup of positive unital contractions on $C(E)$, with representing transition kernels $K_t$. Fix a Borel probability law $\nu$ on $E$. Under the càdlàg realization with initial law $\nu$, let $X$ be the coordinate process, $\mathcal F_s=\sigma(X_u:0\le u\le s)$, and $\mathcal G_s=\mathcal F_{s+}=\bigcap_{v>s}\mathcal F_v$.

The process is strong Markov for $\mathcal G$. Namely, let $\tau$ be any almost surely finite $[0,\infty]$-valued $\mathcal G$-stopping time and write $\mathcal F^+_\tau=\mathcal G_\tau$ for its stopped σ-algebra. For each $t\ge0$ and bounded Borel $f:E\to\mathbb R$,

$$
\mathbb E_\nu[f(X_{\tau+t})\mid\mathcal F^+_\tau]
=\int_E f(y)\,K_t(X_\tau,dy)\qquad\text{almost surely}.
$$

More generally, fix $k\ge1$ and $0\le t_1\le\cdots\le t_k$. Given $\mathcal F^+_\tau$, a version of the regular conditional distribution of $(X_{\tau+t_1},\ldots,X_{\tau+t_k})$ is the finite-dimensional kernel starting from $X_\tau$:

$$
K_{t_1}(X_\tau,dy_1)\,K_{t_2-t_1}(y_1,dy_2)\cdots K_{t_k-t_{k-1}}(y_{k-1},dy_k).
$$

For $k=1$ only the first kernel appears. A zero time gap uses $K_0(x,\cdot)=\delta_x$, so repeated times give equal coordinates. Use any fixed state at infinity; the conditional laws do not depend on this choice.

## Depends on

- [Càdlàg realization by right limits of a compact Feller process](right-limit-realization-of-a-feller-process.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Regular conditional distribution](../../foundations/regular-conditional-distributions/regular-conditional-distribution.md)
- [Finite-dimensional kernel at ordered times](finite-chain-kernel.md)

## Proof depends on

- [Tower property of conditional expectation](../../foundations/conditional-expectation/tower-property/tower-property.md)
- [Taking a measurable factor outside a conditional expectation](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [The Markov identity for the right-limit natural filtration](feller-markov-identity-for-the-right-limit-filtration.md)
- [The Markov identity at a countably valued stopping time](markov-identity-at-countably-valued-stopping-times.md)
- [Dyadic approximation and measurability of the stopped state](dyadic-stopping-times-and-the-stopped-state.md)
- [Dominated convergence](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Markov kernels are determined by integrals of continuous functions](kernel-ext-of-forall-integral-continuous.md)
- [A stopping time shifted by a constant is a stopping time](../../../Biology/population-genetics/diffusion-theory/strong-markov-property-of-the-wright-fisher-diff/is-stopping-time-add-const.md)

## Proof

The deterministic-time identity holds for $\mathcal G$, and the adapted càdlàg process is progressive. Apply the countably valued identity to the dyadic times $\tau_n\downarrow\tau$. An event $A\in\mathcal G_\tau$ belongs to every $\mathcal G_{\tau_n}$. For continuous $f$, test the identities against $\mathbf 1_A$: right continuity gives $X_{\tau_n+t}\to X_{\tau+t}$ and $X_{\tau_n}\to X_\tau$ on $\{\tau<\infty\}$. Both $f$ and $T_tf$ are continuous and bounded, so the integrals converge, as in the passage from discrete to general stopping times in the proof of Theorem 2.7. The stopped-state lemma ensures the kernel integral on the right is $\mathcal G_\tau$-measurable. Equations (1.16)–(1.17) express the theorem's strong Markov conclusion in terms of events or bounded Borel tests.

For a rectangle in $E^k$, condition first at $\tau+t_{k-1}$, then at the preceding shifted stopping times and finally at $\tau$. At each step the earlier indicators are measurable for the conditioning σ-algebra, so they can be taken outside the conditional expectation. The tower property then gives the displayed iterated kernel on rectangles, which determine the law on the Borel σ-algebra of $E^k$.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Ch. 4, Theorem 2.7 and its proof, equations (2.32)–(2.33) (strong Markov for the right-limit filtration); Proposition 1.5 and its proof on cylinder events (the conditional finite-dimensional law).
