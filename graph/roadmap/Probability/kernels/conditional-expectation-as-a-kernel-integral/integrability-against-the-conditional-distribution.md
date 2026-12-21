# Integrability against the conditional distribution

Let $\mu$ be a finite measure on a measurable space $\alpha$, let $X : \alpha \to \beta$ be a $\mu$-almost everywhere measurable map into a measurable space $\beta$, and let $Y : \alpha \to \Omega$ be a $\mu$-almost everywhere measurable map into a nonempty standard Borel space $\Omega$. Write $\kappa = \operatorname{condDistrib}(Y \mid X; \mu)$ for the conditional distribution of $Y$ given $X$ under $\mu$: the Markov kernel from $\beta$ to $\Omega$ obtained by disintegrating the joint law of $(X, Y)$ under $\mu$. Let $F$ be a normed additive commutative group and $f : \beta \times \Omega \to F$ integrable with respect to the joint law of $(X, Y)$ under $\mu$. Then for $\mu$-almost every $a \in \alpha$ the function $y \mapsto f(X(a), y)$ is integrable with respect to $\kappa(X(a))$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`MeasureTheory.Integrable.condDistrib_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Kernel/CondDistrib.lean#L257 "MeasureTheory.Integrable.condDistrib_ae").
