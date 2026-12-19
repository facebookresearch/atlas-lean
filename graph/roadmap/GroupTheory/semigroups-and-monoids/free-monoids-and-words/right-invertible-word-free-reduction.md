# Free reduction preserves the value of a right-invertible word

**Lemma (Gray, Corollary 3.2).** Let $M$ be an inverse monoid generated as an inverse monoid by a set $A$. Write $A^{-1}$ for the disjoint alphabet of formal inverses, with the inverse of $a^{-1}$ defined to be $a$. For a word $w$ over $A\cup A^{-1}$, write $[w]_M$ for its value in $M$ and $\operatorname{red}(w)$ for the word obtained by freely reducing $w$, that is, by deleting adjacent inverse letters until no such pair remains. If $[w]_M$ is right invertible, meaning that $[w]_M v=1$ for some $v\in M$, then $[w]_M=[\operatorname{red}(w)]_M$.

To see why a single deletion is valid, suppose $w=xaa^{-1}y$, where $a$ is a letter in $A\cup A^{-1}$ and $x,y$ are words. The prefix $xa$ is right invertible because $w$ is. Put $p=[x]_M$ and $b=[a]_M$. Since $pb$ is right invertible, $pbb^{-1}p^{-1}=1$. Multiplying on the right by $p$ and commuting the idempotents $bb^{-1}$ and $p^{-1}p$ gives $p=pbb^{-1}$, as in Lemma 3.1. Hence $[xaa^{-1}y]_M=[xy]_M$. The shortened word represents the same right-invertible element, so the argument applies at every deletion.

## Depends on

- [Inverse monoid and inverse semigroup presentations](../decision-problems-in-semigroups/inverse-monoid-and-semigroup-presentations.md)

## Sources

- R. D. Gray, “Undecidability of the word problem for one-relator inverse monoids via right-angled Artin subgroups of one-relator groups,” Inventiones Mathematicae 219 (2020), no. 3, 987–1008, https://doi.org/10.1007/s00222-019-00920-2; arXiv:1902.03822v3, §3, formal inverse of a word (p. 9), Lemma 3.1 and Corollary 3.2 (p. 10), https://arxiv.org/pdf/1902.03822v3.
