# Payoff bound at an arbitrary cutoff

For a finite ordered family of independent,
measurable, integrable prizes on a probability space, accept the first prize in a measurable set
$A$ with $(t,\infty) \subseteq A \subseteq [t,\infty)$, and collect zero if none is accepted.
The expected payoff is at least $tp + (1-p)\beta$, where $p$ is the probability of any acceptance
and $\beta$ is the sum of the expected positive excesses above $t$. The rule reaches each prize
with probability at least $1-p$, independently of that prize. For nonnegative prizes and cutoff,
see the strict-rule tail bound before the union bound in J. Correa et al.,
[Recent Developments in Prophet Inequalities](https://www.sigecom.org/exchanges/volume_17/1/CORREA.pdf),
§2, pp. 63–64, and the non-strict payoff bound in T. Roughgarden,
[CS364A Lecture 6](https://theory.stanford.edu/~tim/f13/l/l6.pdf), equation (4).
