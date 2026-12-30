# Conjugacy to a fixed multidimensional SFT is Σ⁰₁-complete

Fix an integer $d\ge 2$. Present each subshift of finite type (SFT) on $\mathbb Z^d$ by a nonempty finite alphabet and a finite list of forbidden patterns, using an effective coding with decidable validity. Empty SFTs are allowed. For a radius $r\ge 0$, write $B_r=[-r,r]^d\cap\mathbb Z^d$. A block code from the full shift on $A$ to the full shift on $C$ is the map $F$ induced by a finite table $f:A^{B_r}\to C$, with $F(x)_z=f((x_{z+u})_{u\in B_r})$ for each $z\in\mathbb Z^d$. Two SFTs $X$ and $Y$ are conjugate if block codes restrict to mutually inverse maps $X\to Y$ and $Y\to X$.

**Theorem.** For every fixed SFT $X$ on $\mathbb Z^d$, the set of presentation codes of SFTs $Y$ conjugate to $X$ is $\Sigma^0_1$-complete under computable many-one reductions. The set of pairs of presentation codes $(X,Y)$ for which $X$ and $Y$ are conjugate is also $\Sigma^0_1$-complete.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [A block-code image is contained in an SFT exactly when a finite test succeeds](sft-block-image-inside-target.md)
- [The tiling problem is undecidable](../the-tiling-problem-is-undecidable.md)

## Expansion

For the upper bound, enumerate block codes $F$ from the alphabet of $X$ to that of $Y$ and $G$ in the other direction. A certificate consists of finite-radius witnesses for $F(X)\subseteq Y$ and $G(Y)\subseteq X$, together with a radius $k$ at least the sum of the two code radii. Check that $G\circ F$ preserves the central symbol of every locally admissible $X$-block on $B_k$, and that $F\circ G$ does so for every locally admissible $Y$-block. Local admissibility means that the block contains no translated forbidden pattern whose support lies within it. If the tests pass, the restrictions are mutual inverses by shift equivariance. Conversely, if the restrictions are mutual inverses but a composition test fails at arbitrarily large radii, take a subsequence of the offending blocks stabilizing on every fixed box. Its limit is a point of the source SFT with the same central failure, since that failure depends on a fixed finite window. Thus genuine inverses have finite witnesses. This gives the two-input upper bound, and hence the fixed-$X$ upper bound.

For hardness, use the Robinson computation SFT $R_M$ from the proof of arXiv Theorem 2.2, constructed effectively from a machine $M$ and empty exactly when $M$ halts. For $d>2$, require the Robinson layer to be constant along each extra coordinate direction; this preserves emptiness and nonemptiness. If $a$ is the size of the alphabet of $X$, let $H$ be the full $d$-dimensional shift on $a+1$ symbols. Form $Y_M$ as the disjoint union of $X$ and $R_M\times H$, using disjoint tagged alphabets and forbidding neighboring sites with different tags. If $M$ halts, only the $X$ branch remains. If $M$ does not halt and $X$ is empty, $Y_M$ is nonempty. If $M$ does not halt and $X$ is nonempty, any point of $R_M$ can be paired with all $(a+1)^{n^d}$ patterns of $H$ on a box of side length $n$. Thus the topological entropy of $Y_M$ is at least $\log(a+1)$, whereas that of $X$ is at most $\log a$. Entropy is invariant under conjugacy. Consequently $M$ halts exactly when $Y_M$ is conjugate to $X$. Pairing the fixed presentation of $X$ with the generated presentation of $Y_M$ gives hardness for the two-input problem as well.

## Remarks

The proof locators below refer to the unrefereed arXiv version; a revised version appeared at STACS 2013.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy and Factorization of multidimensional Subshifts of Finite Type*](https://arxiv.org/html/1204.4988v1) (2012), §1.2 for block codes and entropy, Theorem 0.1 for the fixed-class result, and Theorems 2.1–2.2 and their proofs for the upper bound and hardness.
- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type*](https://doi.org/10.4230/LIPIcs.STACS.2013.490), STACS 2013, pp. 490–501.
