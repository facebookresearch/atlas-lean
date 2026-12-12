# Intersection emptiness for deterministic transducers on finite words is undecidable

There is no algorithm that takes two deterministic two-tape transducers for finite words over common tape alphabets and decides whether their recognized relations have empty intersection.

For each input pair $(u,v)$ the transducer reads $(u\#,v\#)$, with $\#$ fresh for both tape alphabets. It accepts the pair if a finite run from the start state reads both marked words and ends at an accepting state. As in the [Büchi model](deterministic-buchi-transducer.md), the state determines which tape can advance and the transition on an empty label, when defined, excludes letter transitions. The problem remains undecidable in the normal form in which each marked pair leads to a unique accepting or rejecting outcome state after both markers have been read. The two outcome states have no outgoing transitions, can only be entered on a marker, and the initial state has no incoming transitions.

## Depends on

- [Rational relations and transducers](../rational-relations-and-transducers.md)
- [Deterministic Büchi transducer](deterministic-buchi-transducer.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- C. Löding and C. Spinrath, *Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words*, DMTCS 21(3), 2019, Article 4, [doi:10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), [arXiv:1803.06140v5](https://arxiv.org/abs/1803.06140v5), Section 2.1, Proposition 1 (Rabin–Scott and Berstel), and the normal form in the proof of Theorem 2, p. 8.
