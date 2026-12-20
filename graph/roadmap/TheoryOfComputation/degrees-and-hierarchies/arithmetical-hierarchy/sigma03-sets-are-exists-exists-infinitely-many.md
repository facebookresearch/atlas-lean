# Normal form of Σ⁰₃ sets by a witness and infinitely many stages

For a $\Sigma^0_3$ set, membership of $x$ means that for some witness $n$, a computable condition on $(n,m,x)$ holds for infinitely many $m$.

**Lemma.** For every $\Sigma^0_3$ set $A\subseteq\mathbb N$ there is a computable predicate $P$ on $\mathbb N^3$ such that for all $x$,

$$
A(x)\iff\exists n\ \exists^\infty m\ P(n,m,x),
$$

where $\exists^\infty m$ means "there are infinitely many $m$ such that".

(Stated for a $\Sigma^0_3$ set $A$ in the proof of Proposition 40.3 of the notes.)

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)

## Proof depends on

- [Normal form of Π⁰₂ sets by infinitely many stages](pi02-sets-are-exists-infinitely-many.md)
- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)
- [The hierarchy is closed under computable precomposition](comp-closure.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Definition 38.1 ($\Sigma^0_{n+1}$ as $\exists y$ over a $\Pi^0_n$ predicate), Lemma 39.1 (the $\Pi^0_2$ normal form), and the proof of Proposition 40.3 (printed page 105), which states that for a $\Sigma^0_3$ set $A$ there is a computable $P$ with $A(x)$ iff $\exists n\,\exists^\infty m\,P(n,m,x)$.
