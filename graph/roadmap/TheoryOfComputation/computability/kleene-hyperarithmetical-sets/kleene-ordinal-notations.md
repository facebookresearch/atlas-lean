# Kleene's system of ordinal notations

Use the standard enumeration $e\mapsto\varphi_e$ of unary partial computable
functions. Define the set $O\subseteq\mathbb N$, its strict notation order
$<_O$, and the denotation $|a|_O$ of each $a\in O$ by induction on the
computable ordinals $\alpha<\omega_1^{\mathrm{CK}}$, where
$\omega_1^{\mathrm{CK}}$ is the least noncomputable ordinal.

1. The notation for zero is $1$, with $|1|_O=0$ and no strict predecessor.
2. At a successor $\alpha=\beta+1$, the notations are $2^b$ for
   $b\in O$ with $|b|_O=\beta$. Set $|2^b|_O=\alpha$, and put
   $c<_O2^b$ exactly when $c=b$ or $c<_O b$.
3. At a nonzero limit $\alpha$, the notations are $3\cdot5^e$ where
   $\varphi_e$ is total, its values are already assigned notations,
   $\varphi_e(n)<_O\varphi_e(n+1)$ for every $n$, and
   $\sup_n|\varphi_e(n)|_O=\alpha$. Set $|3\cdot5^e|_O=\alpha$, and put
   $c<_O3\cdot5^e$ exactly when $c<_O\varphi_e(n)$ for some $n$.

The limit rule requires increase in the notation order, not just increase
of the ordinal denotations.

## Sources

- R. Weisshaar, *Some Results in Computability Theory*, University of Notre Dame doctoral dissertation (2019), [version 1](https://doi.org/10.7274/pr76f19199j), §1.2.2, pp. 4–5.
