# Mean first-passage time under Poisson resetting

Suppose the uninterrupted completion time $T$ is strictly positive, may be infinite, and has
positive probability of being finite from the reset state. Each restart begins a fresh independent
trial, with an exponential deadline of rate $r>0$ independent of the completion time.
Write $f=\mathbb E[e^{-rT};T\lt \infty]$ and let $q$ be the Laplace transform
at $r$ of the uninterrupted survival probability, both from the reset state. Then $0\lt f<1$ and
$q=(1-f)/r$. With identical restarts, the mean elapsed time equals the integral of the restarted
survival probability and is $q/(1-rq)=(1-f)/(rf)\lt \infty$. For an arbitrary initial completion
law with transform $f_0$, followed by the same restarts, the finite mean is $(1-f_0)/(rf)$.

## Sources

- M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic Resetting and Applications*, [§3.1, (3.4)–(3.6), pp. 19–20](https://arxiv.org/pdf/1910.07993#page=19), for the survival transforms with distinct initial and reset positions and the mean under restart.
- A. Pal and S. Reuveni, *First Passage Under Restart*, [p. 2, Eq. (3) and its exponential-clock specialization](https://arxiv.org/pdf/1607.06048#page=2), for the completion-transform formula. Infinite uninterrupted times contribute zero to the transform here.
