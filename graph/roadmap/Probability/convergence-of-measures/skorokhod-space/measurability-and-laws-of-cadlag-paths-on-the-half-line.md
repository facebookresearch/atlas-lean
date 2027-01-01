# Measurability and laws of càdlàg paths on the half-line

Let $S$ be a compact metric space with its Borel σ-algebra. Write $D$ for the space of
right-continuous functions $x:[0,\infty)\to S$ having a left limit at every positive time.
Use the Skorokhod $J_1$ topology on the half-line: convergence to $x$ means $J_1$ convergence
on $[0,T]$ for every $T>0$ at which $x$ is continuous.

For $t\ge0$ let $e_t(x)=x(t)$. Then

$$
\mathcal B(D)=\sigma(e_t:t\ge0).
$$

In particular, on any probability space $(\Omega,\mathcal F,P)$, a process $(X_t)_{t\ge0}$
of measurable $S$-valued random variables with every path in $D$ gives a measurable map
$\omega\mapsto(t\mapsto X_t(\omega))$ into $D$. Two probability laws on $D$ are equal if
their images under $(e_{t_1},\ldots,e_{t_k})$ agree for every $k\ge1$ and every
$0\le t_1<\cdots<t_k<\infty$.

## Depends on

- [The finite-interval Skorokhod space and its $J_1$ topology](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [The Borel σ-algebra on a finite interval, including the terminal evaluation](borel-sigma-algebra-of-d-equals-the-coordinate-s.md)
- [The finite-interval Skorokhod space is Polish for Polish state spaces](d-0-t-e-is-polish-for-polish-e.md)
- [Borel σ-algebra of a countable product of second-countable spaces](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- J. M. Swart, [*A Course in Interacting Particle Systems*](https://arxiv.org/pdf/1703.10007v1#page=57), lecture notes, arXiv:1703.10007v1 (2017), §4.2, pp. 55–57, especially footnote 3 on p. 57 for the half-line path σ-algebra, measurability and determination of the law.
