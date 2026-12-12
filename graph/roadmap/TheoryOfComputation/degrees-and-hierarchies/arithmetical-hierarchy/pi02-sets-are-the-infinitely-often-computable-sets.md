# A set is Π⁰₂ iff it holds at infinitely many witnesses of a computable relation

A set $A \subseteq \mathbb N$ is [$\Pi^0_2$](is-pi.md) if and only if there is a computable relation $P \subseteq \mathbb N \times \mathbb N$ such that, for every $x$,

$$
x \in A \iff \exists^\infty s\ P(s, x),
$$

that is, $P(s, x)$ holds for infinitely many $s$.

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 39, Lemma 39.1 and its proof, where $\exists^\infty s\, P(s, x)$ is $\forall t\, \exists s > t\, P(s, x)$ and the converse codes the witnesses of a $\forall n\, \exists m$ definition by finite sequences.
