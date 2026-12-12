# Self-involuting constants can be eliminated from trace equations

Before constructing the solution automaton, a constrained trace equation can be reduced to one whose only self-involuting constant is a fresh marker; the reduction preserves the original solution tuples after a fixed decoding.

Let $(U,V,\mu)$ be a [trace equation with recognizable constraints](trace-equations-with-constraints.md) over the resource monoid $M(A,\rho)$ with involution. The construction may pass effectively to an enlarged constant alphabet and constraint monoid such that a fresh constant $\#$ satisfies $\bar\#=\#$ and $\rho(\#)=\mathcal R$, no other constant is self-involuting, and

$$
\emptyset \ne \rho(a) \subsetneq \mathcal R
$$

for every other constant $a$. The constraints and resource assignments prevent $\#$ from occurring in the value of a variable. Every solution of the original equation gives a solution of the reduced equation, and every solution of the reduced equation is sent by a fixed morphic decoding to a solution of the original equation; applying that decoding to an endomorphism description of the reduced solutions gives exactly the original solution tuples.

## Depends on

- [Trace equations with recognizable constraints](trace-equations-with-constraints.md)

## Proof depends on

None.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 3 ("Basic concepts"), first two paragraphs; detailed reduction in arXiv:1603.02966v1, https://arxiv.org/abs/1603.02966v1, Appendix A.2--A.4, especially Lemma 12
