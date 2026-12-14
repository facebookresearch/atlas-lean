# Composition of traces in a tower of finite free commutative algebras

Suppose $R,S,T$ are commutative rings with identity, with unital algebra maps $R\to S\to T$ and with the $R$-algebra structure on $T$ induced by their composite. Assume $S$ is finite free as an $R$-module and $T$ is finite free as an $S$-module. Then, for every $a\in T$,

$$
\operatorname{Tr}_{S/R}\bigl(\operatorname{Tr}_{T/S}(a)\bigr)=\operatorname{Tr}_{T/R}(a).
$$

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Fields, Lemma 9.20.5, trace identity for finite field extensions, not arbitrary finite free commutative algebras, <https://stacks.math.columbia.edu/tag/0BIJ>.
- J. S. Milne, *Fields and Galois Theory*, v5.10 (September 2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>, Chapter 5, Proposition 5.48, p. 84, for finite field towers.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [Algebra.trace_trace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Defs.lean#L136 "Algebra.trace_trace").
