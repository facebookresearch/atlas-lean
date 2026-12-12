# Reachability in succinct Boolean transition systems

This node covers the space bound for the symbolic reachability problem used in Holík et al., §8.1. States are bit vectors of a given width; a Boolean formula selects the initial states, a Boolean formula selects the target states, and the successor test is supplied symbolically on the current and next vectors, with input bits existentially chosen for a step. The question is whether a target is reachable from an initial state in zero or more steps.

## Expansion

Account for polynomial space in the symbolic input, not in a transition graph listing all bit vectors. Separate the space for checking one step from the bound for reachability. This is the transition-system decision problem, not its reduction from automaton nonemptiness.

## Depends on

- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

- [Savitch's theorem: NPSPACE = PSPACE](../../complexity-classes/savitch.md)

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), the paragraph after Lemma 4.3 and §8.1, equation (1) and the paragraph before Lemma 8.1 (citing E. M. Clarke, O. Grumberg and D. A. Peled, *Model Checking*, MIT Press, 1999).
