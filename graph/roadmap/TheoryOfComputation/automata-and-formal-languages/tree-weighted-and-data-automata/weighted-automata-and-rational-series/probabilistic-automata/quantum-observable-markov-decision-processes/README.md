# Quantum observable Markov decision processes

Can a controller choose measurements so that, by some finite time, every branch of positive
probability has reached the same absorbing state? Barry, Barry and Aaronson show that no algorithm
decides this for goal QOMDPs. The time bound need not be known in advance, but it must be common
to all the branches. The classical comparison uses a goal that announces itself by a distinctive
observation.

## Quantum measurements

The reduction starts with a single measurement performed repeatedly. It turns each possible outcome
label into an action. Only one observation of that action can keep the process outside the goal.
Thus a policy that guarantees success corresponds to an outcome sequence that the original
measurement cannot produce, even from a full-rank state. Eisert, Müller and Gogolin prove that
detecting the existence of such a sequence is undecidable by reducing matrix mortality, the
problem of whether a nonempty product of given integer matrices can be zero.

- [Goal QOMDPs and finite-time reachability](goal-qomdps.md)
- [Turning measurement outcomes into actions of a goal QOMDP](measurement-actions.md)
- [At most one non-goal state is possible at each step](unique-non-goal-state.md)
- [Probability of missing the goal along a policy path](policy-path-probability.md)
- [An impossible outcome sequence characterizes certain goal reachability](qmop-reduction.md)
- [Goal-state reachability is undecidable for quantum observable MDPs](quantum-reachability-undecidable.md)

## Classical comparison

For classical probabilities, keeping just the set of states with positive belief suffices for this
question. The resulting process has finitely many states. The decision procedure examines the
finitely many stationary policies on these sets and checks their positive-probability transitions.

- [The belief-support MDP of a classical goal POMDP](belief-support-mdp.md)
- [Updating a belief support after an observation](support-update.md)
- [Passing to belief supports preserves finite-time goal reachability](support-reachability.md)
- [Goal-state reachability is decidable for classical POMDPs](classical-reachability-decidable.md)

## Reward thresholds

The separation concerns reachability, not the existence of a policy whose expected discounted
reward meets a given threshold. For that question Barry, Barry and Aaronson report the same
complexity for both models: PSPACE-completeness for a polynomial horizon and undecidability
for an infinite horizon. They use the inclusion of classical POMDPs in the quantum model and
credit the classical infinite-horizon result to Madani, Hanks and Condon.

## Sources

- Jennifer Barry, Daniel T. Barry and Scott Aaronson, *Quantum partially observable Markov decision processes*, Physical Review A **90**, 032311 (2014), read as [*Quantum POMDPs*, arXiv:1406.2858v2](https://arxiv.org/abs/1406.2858v2). Numbering here and on the statement pages follows that version: Definitions 1–2, §§II.B and III.A–B and Theorem 1 (the reward question); §IV.A, Definitions 4–6, Figure 2 and Theorems 2, 5 and 10 (the reduction); §IV.B, Definition 7, Lemmas 11–13 and Theorem 14 (the classical comparison).
- J. Eisert, M. P. Müller and C. Gogolin, *Quantum measurement occurrence is undecidable*, Physical Review Letters **108**, 260501 (2012), [arXiv:1111.3965v3](https://arxiv.org/abs/1111.3965v3), pp. 2–3, Theorems 1–2 and the reduction in equations (2)–(9).
