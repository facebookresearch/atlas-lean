# Goal QOMDPs and finite-time reachability

A *goal quantum observable Markov decision process* (goal QOMDP) has a positive dimension $d$,
finite nonempty sets of actions $A$ and observations $\Omega$, and two density matrices on
$\mathbb C^d$: the initial state $\rho_0$ and the goal $\rho_g$. Here a density matrix is positive
semidefinite and has trace one. Each action $a$ specifies a measurement with one Kraus matrix
$M^a_o$ of size $d\times d$ for each $o\in\Omega$, with

$$
\sum_{o\in\Omega}(M^a_o)^\dagger M^a_o=I_d,
$$

where $\dagger$ denotes conjugate transpose. A matrix may be zero. In state $\rho$, the probability
of seeing $o$ and the new state conditional on seeing it are, respectively,

$$
p_o=\operatorname{Tr}(M^a_o\rho(M^a_o)^\dagger),\qquad
N(\rho,a,o)=\frac{M^a_o\rho(M^a_o)^\dagger}{p_o}\quad (p_o>0).
$$

There is no update to make on a zero-probability branch. The goal must be *absorbing*: for every
action, each outcome of positive probability at $\rho_g$ has next state $\rho_g$.

The agent knows the initial state and computes its current state from the actions and observations
so far. A stationary policy $\pi$ selects an action $\pi(\rho)$ at each such state. The reachability
question asks whether there are a policy and a finite $n\ge 0$ such that
$\Pr_\pi(\rho_n=\rho_g)=1$, starting from $\rho_0$. The bound $n$ is not given as input: a single
bound must work for every positive-probability branch. The start may already be the goal.

## Depends on

- [Density matrices, pure states and reduced states](../../../../../../QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Positive-operator-valued measurements and the Born rule](../../../../../../QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

None.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum POMDPs*, Physical Review A **90**, 032311 (2014), [arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2), Definition 2 and the policy convention on pp. 2–3, §III.A, Definition 3, equations (8)–(12) and the goal variant on p. 5; Theorem 10, proof on p. 10 (the finite bound).
