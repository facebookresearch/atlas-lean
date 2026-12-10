# The residual top program at a bottom interpretation

Fix a finite ground normal program $P$, a splitting set $U$, and $X\subseteq U$. Start with rules whose heads lie outside $U$. Discard a rule if a positive body atom in $U$ is absent from $X$, or a negative body atom in $U$ belongs to $X$. In every remaining rule drop all positive and negative occurrences of atoms in $U$. The resulting finite normal program has no head or body atom in $U$.

## Depends on

- [Splitting set of a ground normal program](splitting-set-of-a-ground-normal-program.md)
- [Positive and negative bodies of a normal rule](normal-logic-program.md)

## Proof depends on

None.

## Sources

- V. Lifschitz, "Foundations of logic programming", in G. Brewka (ed.), *Principles of Knowledge Representation*, CSLI Publications, 1996, pp. 69–127, <https://www.cs.utexas.edu/~vl/papers/flp.ps>, Section 3.4 (splitting sets, the base $b_U$ and the partial evaluation $e_U$ for programs with negation as failure) and Proposition 3.10 (the splitting theorem for answer sets; for programs without classical negation every set of atoms is consistent, and answer sets are the stable models of Gelfond and Lifschitz, as the bibliographical notes say); the bibliographical notes credit the splitting discussion to Lifschitz and Turner (1994).
- V. Lifschitz and H. Turner, "Splitting a logic program", in *Logic Programming: Proceedings of the Eleventh International Conference (ICLP 1994)*, MIT Press, 1994, author copy <https://www.cs.utexas.edu/~ai-lab/pubs/splitting.pdf>, Section 3: splitting sets, bottom, $e_U$ and solutions, and the Splitting Set Theorem (p. 5), for disjunctive programs with classical negation. Only an outline of the proof is given (p. 6); the proof above is written for finite ground normal programs.
