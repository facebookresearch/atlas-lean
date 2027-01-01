# Emptying two counters after reaching halt

Let $M$ be a [deterministic two-counter machine](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)
with natural-number counters numbered $1,2$. Each control has no outgoing instruction, a single
increment, or two branches on the same counter: a zero test that changes neither counter and
a decrement enabled only at a positive value. A halt means reaching a control with no outgoing
instruction, with no restriction on the two counter values. Both counters start at zero.

Construct a [machine with final states](two-counter-machines-with-zero-tests.md) $D(M)$ as follows.
Keep a distinct copy of each control with outgoing instructions and use three fresh controls $d_1,d_2,f$.
Send every halting control to $d_1$ and every other control to its copy. Apply this map to the
initial control and to both ends of every transition, preserving its operation. Make $f$ the
only final control. The only additional transitions are

$$
d_1\xrightarrow{\mathrm{dec}(1)}d_1,\qquad d_1\xrightarrow{0(1)}d_2,
\qquad d_2\xrightarrow{\mathrm{dec}(2)}d_2,\qquad d_2\xrightarrow{0(2)}f.
$$

Here $0(i)$ tests counter $i$ for zero without changing either counter. The map on finite
transition lists is computable. The machine $D(M)$ reaches $(f,0,0)$ from its initial control
with both counters zero if and only if $M$ halts. This includes the case where the initial
control of $M$ is already a halt.

## Depends on

- [Two-counter machines with increment, decrement and zero-test transitions](../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)
- [Two-counter machines with zero tests and their acceptance](two-counter-machines-with-zero-tests.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

Separate correspondence up to the first halting control from the behavior of the four new
transitions for arbitrary counter values on entry.

## Sources

- L. Herrmann and J. Osterholzer, *Non-Global Parikh Tree Automata*, in *Proceedings of the 14th International Workshop on Non-Classical Models of Automata and Applications (NCMA 2024)*, Electronic Proceedings in Theoretical Computer Science 407, 2024, pp. 100–117, doi:[10.4204/EPTCS.407.8](https://doi.org/10.4204/EPTCS.407.8), numbering of arXiv:2409.06973v1, Section 6, p. 113 (not read; unverified), for the target model and its acceptance condition.

The reduction is derived here.
