# A deterministic orthant walk simulating a two-register program

Let $P$ be a deterministic [two-register Minsky program](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) with start label $s_0$. Let $L$ consist of $s_0$, every instruction label and every jump target, including both targets of a conditional decrement. Write $e_s$ for the vector indexed by $L$ with a one at $s$ and zeros elsewhere. Encode a configuration by

$$
\iota(s,m,n)=(e_s,m,n)\in\mathbb Z_+^{|L|+2}.
$$

There is an algorithm that takes the finite instruction table and $s_0$ and outputs a deterministic constrained homogeneous walk of dimension $|L|+2$ with the following property. For each $s\in L$ and $m,n\in\mathbb N$, let $(t,m',n')$ be the result of one instruction at $(s,m,n)$, using $(s,m,n)$ itself if there is no instruction at $s$. From $\iota(s,m,n)$ the walk goes to $\iota(t,m',n')$ with probability one. In particular, starting at $\iota(s_0,0,0)$ it follows the encoded run, staying at its last configuration after a halt.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Constrained homogeneous random walks in the orthant](constrained-homogeneous-random-walks-in-the-orthant.md)
- [Deterministic constrained walks](deterministic-constrained-walks.md)
- [Markov chain of a constrained walk](constrained-homogeneous-random-walks.md)

## Proof depends on

- [Point-mass rows](../deterministic-iff-point-mass.md): a single increment for each face
- [Mass of a prescribed increment](../transition-apply-of-step.md): signed addition of the control and register increments
- [Countable conjunction commutes with almost everywhere](../../../../Probability/bayesian-statistics/dirichlet-process/ae-forall-mem-icc.md), for agreement at all times on an event of probability one

## Expansion

- Verify the precise simulation with a fixed state after a halt, including the choice of increments on faces outside the encoding, against a source or a formal proof.

## Sources

- David Gamarnik, *On Deciding Stability of Constrained Homogeneous Random Walks and Queueing Systems*, Mathematics of Operations Research **27** (2002), 272–293, doi:10.1287/moor.27.2.272.321, for the counter-machine approach to stability (not read; unverified).
- David Gamarnik, *On the Undecidability of Computing Stationary Distributions and Large Deviation Rates for Constrained Random Walks*, Mathematics of Operations Research **32** (2007), 257–265, doi:10.1287/moor.1060.0247; arXiv:math/0204268v1, §§3–5, for the walk model and the counter-machine construction (not read; unverified).

The statement in this form is derived here. It uses no random stopping or restart.
