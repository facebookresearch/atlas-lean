# Intersection emptiness for deterministic transducers on finite words is undecidable

There is no algorithm that takes two deterministic two-tape transducers for finite words over common tape alphabets and decides whether their recognized relations have empty intersection.

For each input pair $(u,v)$ the transducer reads $(u\#,v\#)$, with $\#$ fresh for both tape alphabets. It accepts the pair if a finite run from the start state reads both marked words and ends at an accepting state. As in the [Büchi model](deterministic-buchi-transducer.md), the state determines which tape can advance and the transition on an empty label, when defined, excludes letter transitions.

The problem remains undecidable for transducers in this normal form. Each transducer has exactly two outcome states $q_a\ne q_r$ and accepting state set $\{q_a\}$. For every pair $(u,v)$ of finite words, the unique run on $(u\#,v\#)$ reaches an outcome state immediately after reading the marker on both tapes, and that outcome is $q_a$ exactly when $(u,v)$ belongs to the relation. The outcome states are entered only by transitions that read $\#$ and have no outgoing transitions, and the initial state has no incoming transitions.

## Depends on

- [Rational relations and transducers](../part-01/rational-relations-and-transducers.md)
- [Deterministic Büchi transducer](deterministic-buchi-transducer.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)

## Sources

- C. Löding and C. Spinrath, *Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words*, DMTCS 21(3), 2019, Article 4, [doi:10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), [arXiv:1803.06140v5](https://arxiv.org/abs/1803.06140v5), Section 2.1, Proposition 1, and the normal form in the proof of Theorem 2, p. 8. The source attributes Proposition 1 to M. O. Rabin and D. Scott, "Finite automata and their decision problems", *IBM Journal of Research and Development* 3(2):114–125, 1959, and to J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979.
- J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979; electronic edition of Chapters I–IV, 2007, <http://www-igm.univ-mlv.fr/~berstel/LivreTransductions/LivreTransductions.pdf>: Chapter III, Section 8, Theorem III.8.4(i) and its proof, which reduces Post's correspondence problem to the emptiness of $U^+ \cap V^+$ for the relations $U = \{(ab^i, u_i)\}$ and $V = \{(ab^i, v_i)\}$ of a correspondence instance.
