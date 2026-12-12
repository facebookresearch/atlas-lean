# Existence of an equivalent deterministic two-tape automaton is undecidable

Given a finite-valued nondeterministic finite transducer $T$ with input alphabet $\Sigma$ and output alphabet $\Gamma$, no algorithm decides whether there exists a deterministic two-tape finite automaton $A$ such that, for every $(a,u)\in\Sigma^*\times\Gamma^*$,

$$
A\text{ accepts }(a,u)\quad\Longleftrightarrow\quad
T\text{ has an accepting run on }a\text{ producing }u.
$$

The problem remains undecidable if $T$ is promised to be functional, and even if it is promised to be unambiguous. Only $T$ is supplied: the question is whether **some** verifier recognizes its entire relation, not whether a particular verifier agrees with it on one pair.

By the bounded-trailing characterization, such an automaton exists exactly when $T$ has bounded trailing. The latter property is undecidable even on the unambiguous transducers used in the reduction.

## Depends on

- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md)
- [Deterministic two-tape finite automata](deterministic-two-tape-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Bounded trailing characterizes deterministic two-tape recognition](bounded-trailing-characterizes-two-tape-recognition.md)
- [Bounded trailing is undecidable](bounded-trailing-is-undecidable.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Theorems 14–15 (the characterization), Claims 21–22 and Theorem 23 (undecidability of bounded trailing), and Section VII (the recognition consequence and its restrictions).
