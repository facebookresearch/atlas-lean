# Calculability of a nested recurrence relation is undecidable

**Theorem (Celaya and Ruskey).** Fix the recurrence

$$
A(n)=A\bigl(n-4-A(A(n-4))\bigr)+4A\bigl(A(n-2)\bigr)+A\bigl(2A(n-4-A(n-2))+A(n-4)\bigr).
$$

There is no algorithm that takes a finite partial map from $\mathbb N=\{0,1,2,\ldots\}$ to $\mathbb Z$, used as the initial conditions for $A$, and decides whether $A$ is calculable. At a prescribed index the initial value is used instead of the recurrence. At any other index $n$, every invocation of $A$ during evaluation, including a nested invocation, must have its argument in $\{0,\ldots,n-1\}$. The decision problem concerns this evaluation rule, not the existence of an integer sequence satisfying the equations by other means.

## Depends on

- [Calculability of a nested recurrence](calculability-of-a-nested-recurrence.md)
- [Decidability by multi-stack machines](../decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tag systems emulate Turing machines](../../equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)
- [Halting is undecidable](../undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Reverse tag simulation preserves Post 2-tag halting](post-2-tag-steps-by-reverse-tag-systems.md)
- [A parity-dependent recurrence simulates a reverse tag system](parity-recurrence-simulates-reverse-tag-systems.md)
- [Four-term blocks preserve calculability](four-term-blocks-preserve-calculability.md)

## Proof

Start with the undecidable Post 2-tag halting problem in the nonempty-production setting used in the paper: the initial word is nonempty, every production is nonempty, and the system halts on reaching a one-letter word. The halting-preserving simulation gives an effectively constructed reverse tag system with deletion numbers in $\{0,2\}$ that halts exactly when the original system halts. Its finite production and deletion tables and its initial word determine the finite initial conditions for the parity-dependent recurrence $B$. In turn, the shared lookup table and the initial four-term blocks determine the finite initial conditions for $A$.

The simulation by $B$ shows that $B$ is calculable exactly when the reverse tag system does not halt. The four-term block theorem shows that $A$ is calculable exactly when $B$ is. An algorithm deciding calculability of $A$ would therefore decide Post 2-tag halting by negating the answer on these initial conditions.

## Remarks

The recurrence here is equation (6), the one used in the proof. In the abstract of the same version, the middle term instead uses $n-4$, and the last unnested summand inside the outermost $A$ instead uses $n-2$. The reduction above uses equation (6) as written in Section 6.

## Sources

- Marcel Celaya and Frank Ruskey, [*An Undecidable Nested Recurrence Relation*](https://arxiv.org/html/1203.0586v1), CiE 2012, LNCS 7318, pp. 107–117. The abstract defines calculability; Section 2 states undecidability of 2-tag halting and cites references [3] and [9]; Section 4 works with nonempty productions; Section 5 gives the simulation and its halting criterion; Section 6, equations (6)–(7) and Theorem 6.1, gives the fixed recurrence and the calculability equivalence; Section 7 states the conclusion.
