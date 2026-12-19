# Averaged fresh information across a finite-memory Gaussian block

For all sufficiently large natural dimensions $d$, take a unit signal uniform on the sphere and a finite incoming state with any joint law. Draw $1\le m\le\lfloor d/8\rfloor$ independent standard Gaussian rows, independent of that law. Use the incoming state and the rows with their exact labels to sample a finite outgoing state by a Markov kernel. Both state spaces have measurable singletons. For an upper bound $B\ge0$ on the outgoing entropy in nats, the real-valued increase in fresh exposed information averaged over the $J$ integer widths from $\lceil d/4\rceil$ through $\lfloor d/2\rfloor$ is at most

$$
C m+\frac{m}{J}\left(C+\frac{B}{\lfloor d/8\rfloor}\right)+\frac{B}{\lfloor d/32\rfloor}
$$

for a universal constant $C>0$. If $B\le d^2$, the averaged increase is at most a universal constant times $d$.

## Idea

The rows used to update the state and the independent rows used to measure its information have different roles. The rows in the update may be biased after conditioning on the outgoing state. Averaging over a consecutive interval of fresh widths makes it possible to charge this replacement to the entropy of the outgoing state and to just the two endpoints of the interval.

## Statements

- [Entropy-sensitive bound on averaged fresh information](entropy-sensitive-bound.md) — the main bound, with all three cost terms.
- [Linear block bound under a quadratic entropy budget](quadratic-entropy-linear-bound.md) — the specialization used when the available entropy budget is at most $d^2$ nats.
