# Recognition and inversion of the Schreier factor map

Let $F$ be free on a basis $X$, and let $H\le F$. Write $w(g)$ for the reduced word
of $g\in F$ in the letters $x^{\pm1}$ for $x\in X$, and $\pi(t)$ for the group element
represented by a word $t$. A word inverse reverses the finite list of letters and
changes each sign.

Let $T$ be a prefix-closed set of reduced words representing every right coset $Hg$
exactly once. Denote the unique word in $T$ representing $Hg$ by $r(g)$. Let $p(g)$
be the longest prefix of $w(g)$ in $T$, allowing the empty prefix.

For $t\in T$ and $x\in X$ define the Schreier factor

$$
a(t,x)=\pi(t)x\,\pi\bigl(r(\pi(t)x)\bigr)^{-1}\in H.
$$

The map $(t,x)\mapsto a(t,x)$ is a bijection from the pairs in $T\times X$ with
$a(t,x)\ne 1$ onto the elements $h\in H\setminus\{1\}$ satisfying

$$
w(h)=p(h)\,x^{+1}\,p(h^{-1})^{-1}\qquad\text{for some }x\in X.
$$

The test requires equality of signed-letter lists without reduction, not just equality
in $F$. The single intervening letter must be positive. The inverse sends $h$ to
$(p(h),x)$ for that unique letter $x^{+1}$.

The basis and the index of $H$ may be infinite. If $X$ is empty, both sets in the
bijection are empty.

## Depends on

- [Free group](../free-group.md)
- [Subgroup](../../group-basics/subgroup.md)
- [Right cosets](../../characters-of-finite-groups/brauer-s-splitting-field-theorem/right-cosets.md)
- [Reduced-word normal form](../reduced-words-and-normal-forms/normal-form-for-free-groups.md)
- [Schreier transversal](schreier-bases-and-subgroup-presentations/schreier-transversal.md)
- [Schreier representative](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-rep.md)
- [Schreier factor](../../extensions-and-cohomology/complements-and-transversals-of-subgroups/schreier-factor.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Reduced form of a nonidentity Schreier factor](reduced-form-of-a-nonidentity-schreier-factor.md)

## Sources

- The recognition test and inverse bijection are derived here using the linked definitions
  of Schreier transversal and Schreier factor. The reduced-word convention is that of Mathlib's
  [`FreeGroup.toWord`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/FreeGroup/Reduce.lean#L192 "FreeGroup.toWord") (not read; unverified).
