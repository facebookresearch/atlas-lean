# Groups whose word problem is solvable on a set of upper Banach density one

Let $\Gamma$ be an infinite group with a finite generating set $X$, and let $|g|$ be the word length of $g\in\Gamma$ with respect to $X$. The word problem of $\Gamma$ is *solvable on* a set $S$ of elements of the free group $\mathbb F_X$ if some partial algorithm halts on every $w\in S$ and, on every input on which it halts, correctly says whether $w=1$ in $\Gamma$. The following are equivalent:

1. the word problem of $\Gamma$ is solvable on some set of [upper Banach density](sets-of-upper-banach-density-one-in-a-free-group.md) $1$;
2. there is an algorithm that computes for each integer $n\ge0$ a word that represents an element $g$ of $\Gamma$ with $|g|>n$;
3. there is a computable sequence of words that represent elements of $\Gamma$ of strictly increasing length.

In particular, if 1 holds, then some infinite computably enumerable set of words represents pairwise distinct elements of $\Gamma$.

## Depends on

- [Subsets of a free group with upper Banach density one](sets-of-upper-banach-density-one-in-a-free-group.md)
- [Solvable word problem](word-problem-solvable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Primitive recursiveness of free-group word reduction](primrec-free-group-reduce.md), to compare words in the free group
- [Selection for r.e. relations](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists-partrec-choose.md), for the search in the proof of 2 from 1

## Expansion

First compare the statement with the cited theorem. The proof searches for a translate of a ball on which the partial algorithm answers everywhere that the word is not trivial.

## Sources

- A. Carnevale and M. Cavaleri, "Partial word and equality problems and Banach densities", Advances in Mathematics 368 (2020), article 107133, https://doi.org/10.1016/j.aim.2020.107133, in the numbering of arXiv:1811.11134v3, Theorem 4.1 (not read; unverified), for the characterization by sequences of words of strictly increasing length.
- The proof given with this page is derived here.
