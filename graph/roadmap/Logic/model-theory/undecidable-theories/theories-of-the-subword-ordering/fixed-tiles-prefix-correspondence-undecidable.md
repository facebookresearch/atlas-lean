# Undecidability of prefix correspondence with fixed tiles

There are a finite alphabet $\Gamma$ and a fixed list $(u_1,v_1),\ldots,(u_n,v_n)$ of pairs of words in $\Gamma^*$ for which the following decision problem is undecidable. The only input is a word $w\in\Gamma^*$. The question is whether there is a nonempty sequence of indices $i_1,\ldots,i_\ell$ from $\{1,\ldots,n\}$, with repetitions allowed, satisfying

$$
w u_{i_1}\cdots u_{i_\ell}=v_{i_1}\cdots v_{i_\ell}.
$$

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Domino (Post correspondence problem)](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/domino.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)
- [A single-tape machine halts iff its start word rewrites to the halting word](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/tm0-halts-on-iff-derives.md)
- [The forward direction of the MPCP reduction](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/exists-cards-of-derives.md)
- [The backward direction of the MPCP reduction](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/derives-of-top-eq.md)

## Expansion

A many-one reduction from reachability of a fixed target word in a fixed finite string rewriting system to prefix correspondence with fixed tiles.

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Definition 4.4 and Lemma 4.5, p. 9 (read 23 December 2026).
