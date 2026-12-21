# Conditional expectation of a finite-chain state function

Let $Q$ be a [rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a finite nonempty state set $S$, and let $(X_t)_{t\ge 0}$ be its canonical [path process](ctmc-path.md) with arbitrary initial probability law $\mu$. Set $\mathcal F_s=\sigma(X_u:0\le u\le s)$ and let $P_t=e^{tQ}$ be the [transition matrix](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md), acting on functions by $(P_t f)(x)=\sum_{y\in S}P_t(x,y)f(y)$.

For every $f:S\to\mathbb R$ and deterministic times $0\le s\le t$, the [conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md) satisfies

$$\mathbb E_\mu[f(X_t)\mid\mathcal F_s]=(P_{t-s}f)(X_s)\qquad\text{almost surely}.$$

For $s=t$ this is the conditional expectation of an $\mathcal F_s$-measurable variable. For $s<t$, take any cylinder event in the past, and include $s$ and $t$ in its time grid. The finite-dimensional product law supplies the last transition $P_{t-s}$; integrating over the cylinder gives the same integral for the two sides. Because these bounded integrands define finite signed measures on past events, the class of events with equal integrals is closed under complements and countable disjoint unions. Dynkin's π–λ theorem extends the equality from the past cylinders, including the whole space, to $\mathcal F_s$. The right side is $\mathcal F_s$-measurable and bounded, so uniqueness of the conditional expectation gives the result. This conditions on the whole past, whereas the [restart law at a fixed time](ctmc-input-measure-real-ctmc-path-add.md) only concerns the present and future.

## Depends on

- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Canonical finite-chain path](ctmc-path.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Transition matrix](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Joint measurability of the path](measurable-ctmc-path-uncurry.md), in particular measurability at each fixed time.
- [Finite-dimensional distributions](ctmc-input-measure-real-ctmc-path-fdd.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Uniqueness of the conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.8 (the finite-dimensional Markov-chain law and the Markov property).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4, §1, Proposition 1.7, equation (1.31).
