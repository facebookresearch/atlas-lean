# Integral of a function against a combination of signed measures and against a measure

Let
$S$ be a measurable space, $\iota$ a finite type, $\mu = (\mu^{(i)})_{i \in \iota}$ signed measures
on $S$, $c \in \mathbb{R}^\iota$, $P$ a finite measure on $S$ and $V : S \to [0, 1]$ a measurable
function, and let $\theta = (\int_S V \, d\mu^{(i)})_{i \in \iota}$, so that
$\langle \theta, c \rangle$ is the integral of $V$ against $\sum_i c_i \, \mu^{(i)}$. Then

$$
\Big\lvert \langle \theta, c \rangle - \int_S V \, dP \Big\rvert
  \le \sup_B \Big\lvert \sum_i c_i \, \mu^{(i)}(B) - P(B) \Big\rvert ,
$$

the supremum over the measurable sets $B \subseteq S$, both sides in $[0, \infty]$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Appendix A.1, the step of the proof of Lemma 1 that bounds, for $V$ with values in $[0, 1]$, the difference of the expectations of $V$ under a model's transition and under the true one by their total variation distance, which the source does not normalize; derived here from `eNorm_integral_le_iSup`.
