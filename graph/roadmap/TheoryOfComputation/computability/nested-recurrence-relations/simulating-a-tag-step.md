# Simulation of an ordinary 2-tag step by a reverse tag system

Consider a 2-tag system $T$ with nonempty appendants, and its marked reverse tag system $R$. Let $w_1w_2U\vdash U\Delta(w_1)$ be a step of $T$, where $U$ is the suffix after the two deleted symbols. Write $\Delta(w_1)=z_\ell\cdots z_1$. Start $R$ at any marking of $w_1w_2U$ by symbols of its alphabet whose last subscript is $1$. If $U'$ is the suffix of that marking after its first two symbols, then $R$ reaches

$$
U'\,[z_\ell]_\ell\cdots[z_1]_1.
$$

The displayed run in the source appends the marked letters of the appendant in order: only its last letter has deletion number two. This statement concerns a step that exists, not what happens after $T$ has stopped.

## Depends on

- [Marked reverse tag system of a 2-tag system](marked-reverse-tag-system.md)
- [Tag systems and cyclic tag systems](../../equivalence-of-models/tag-systems/tag-systems-and-cyclic-tag-systems.md)
- [Reverse tag systems](reverse-tag-system.md)

## Proof depends on

- [The deletion-two rule for an ordinary tag step](../../equivalence-of-models/tag-systems/step-of-deletion-eq-two.md)

## Sources

- M. Celaya and F. Ruskey, [*An Undecidable Nested Recurrence Relation*](https://doi.org/10.1007/978-3-642-30870-3_12), CiE 2012, pp. 107–117: [arXiv:1203.0586v1](https://arxiv.org/abs/1203.0586v1), §2 (the ordinary transition) and §4, displayed run in the proof of Theorem 1.
