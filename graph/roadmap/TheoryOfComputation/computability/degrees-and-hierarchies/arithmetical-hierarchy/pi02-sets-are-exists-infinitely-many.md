# Normal form of Π⁰₂ sets by infinitely many stages

A set is $\Pi^0_2$ exactly when membership means that a computable condition holds for infinitely many stages.

**Lemma.** A set $A\subseteq\mathbb N$ is $\Pi^0_2$ if and only if there is a computable predicate $P$ on $\mathbb N^2$ such that for all $x$,

$$
A(x)\iff\exists^\infty s\ P(s,x),
$$

where $\exists^\infty s$ means "there are infinitely many $s$ such that".

(Lemma 39.1 of the notes.)

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)

## Proof depends on

- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)
- [The hierarchy is closed under computable precomposition](comp-closure.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Lemma 39.1 and its proof (printed pages 101–102); Definition 36.1 for the notation $\exists^\infty$.
