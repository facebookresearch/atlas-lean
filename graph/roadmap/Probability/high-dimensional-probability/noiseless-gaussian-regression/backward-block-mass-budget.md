# Backward propagation of local mass through a finite-state stream

The following is claimed in the openai/math noiseless Gaussian regression formal development (revision 3344da59).

Let $\mu$ be a finite measure on $\mathbb R^d$, $d\ge1$, and $J$ a nonempty finite state space with measurable singletons. An update $\delta_{t,j}(x,y)\in J$ is measurable for every time and starting state. At any terminal time $t$ and state $j$, the measurable score $w_{t,j}(s)\in[0,1]$ is a function of the signal. Suppose that, for some $0<C<\infty$ and integers $q\ge2$, $2q\le a\le d$, all these scores satisfy

$$
\int_{B(z,r)} w_{t,j}(s)\,d\mu(s)\le Cr^a
\qquad(z\in\mathbb R^d,\ r>0),
$$

where the balls are closed. From a prescribed state $j$ at time $n$, process $k\ge0$ fresh independent standard Gaussian rows one at a time, with labels $\langle x,s\rangle$, and evaluate the score at time $n+k$ and the resulting state. Let $h_{n,k,j}(s)$ be its expectation over the rows. For every $n,k,j,z,r$ as above,

$$
\int_{B(z,r)} h_{n,k,j}(s)\,d\mu(s)
\le C r^a\left(32768^d |J|^{1/q}\right)^{\lfloor k/q\rfloor+1}.
$$

The state is prescribed, not conditioned on the event that the learner reached it. Consequently the measure on the left is weighted by a continuation score, not normalized to a posterior.

## Depends on

- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof depends on

## Sources

- [Polynomial mass on closed balls](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Blocks.lean#L25-L27); [claimed proof of the one-block inequality, `blockValue_mass_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Blocks.lean#L358-L368).
- [Claimed proof of the continuation, block unrolling and the iterated bound `continuation_mass_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianRegression/Stream.lean#L68-L192).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
