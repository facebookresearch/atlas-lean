# Reduced form of a nonidentity Schreier factor

Let $F$ be free on a basis $X$, and let $H\le F$. A word is a finite list of signed
letters $x^{+1}$ or $x^{-1}$ with $x\in X$. Write $\pi(t)$ for the element represented
by a word $t$, and $w(g)$ for the reduced word of $g\in F$. Inverting a word reverses
its letters and changes every sign.

Let $T$ be a Schreier transversal: its words are reduced, it contains every prefix
of each of its words, including the empty prefix, and each right coset $Hg$ contains
$\pi(t)$ for exactly one $t\in T$. Write $p(g)$ for the longest prefix of $w(g)$ that
belongs to $T$, possibly the empty word.

For $t\in T$ and $x\in X$, take the unique $u\in T$ with $H\pi(u)=H\pi(t)x$.
Suppose the Schreier factor $h=\pi(t)x\pi(u)^{-1}\in H$ is not the identity.
Then

$$
w(h)=t\,x^{+1}\,u^{-1},\qquad p(h)=t,\qquad p(h^{-1})=u.
$$

The first equality is literal concatenation of words: no cancellation occurs at
either side of the positive letter $x^{+1}$. Neither $X$ nor the set of right cosets
is required to be finite.

## Depends on

- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Right cosets](../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md)
- [Reduced-word normal form](../reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Schreier transversal](schreier-bases-and-subgroup-presentations/schreier-transversal.md)
- [Schreier representative](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)
- [Schreier factor](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)

## Proof depends on

- [Schreier decomposition of a product](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor-mul-schreier-rep.md)

## Sources

- The result is derived here using the linked definitions of Schreier transversal and
  Schreier factor. The reduced-word convention is that of Mathlib's
  [`FreeGroup.toWord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L192 "FreeGroup.toWord") (not read; unverified).
