# A block-code image is contained in an SFT exactly when a finite test succeeds

Fix an integer $d\ge 2$ and write $B_t=[-t,t]^d\cap\mathbb Z^d$ for each integer $t\ge 0$. Let $X\subseteq A^{\mathbb Z^d}$ and $Y\subseteq C^{\mathbb Z^d}$ be SFTs given by finite lists of forbidden patterns on nonempty finite alphabets $A$ and $C$. Either shift may be empty. Let $F:A^{\mathbb Z^d}\to C^{\mathbb Z^d}$ be the block code specified by a table $f:A^{B_r}\to C$ with radius $r\ge 0$: $F(x)_z=f((x_{z+u})_{u\in B_r})$. Fix $s\ge 0$ with the support of every forbidden pattern of $Y$ contained in $B_s$. A block on $B_R$ is locally admissible for $X$ if it contains no translated forbidden pattern of $X$ whose support lies wholly in $B_R$.

**Lemma.** The inclusion $F(X)\subseteq Y$ holds if and only if there exists an integer $R\ge r+s$ such that every locally admissible $X$-block on $B_R$, after applying the local rule at the sites of $B_s$, produces a block that matches none of the forbidden patterns of $Y$ on its specified support. The predicate $F(X)\subseteq Y$ is therefore $\Sigma^0_1$, uniformly in the finite presentations and code table.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md), for the finite forbidden-pattern presentation used in the compactness argument.

## Expansion

A successful test rules out a forbidden target occurrence at the origin in every image point. It rules out occurrences at every other site by translation. If no radius succeeds, choose an offending locally admissible block at each radius. By finiteness of $A$, take a diagonal subsequence stabilizing on every fixed box. Its limit belongs to $X$ because each possible forbidden occurrence has finite support and is absent from all sufficiently large blocks in the subsequence. The output on $B_s$ also stabilizes, since it depends only on the input on $B_{r+s}$. Thus the limit still has a forbidden target pattern in its image. Each test at a specified radius is decidable by finite enumeration. In particular, the criterion applies unchanged to empty shifts; a test over no admissible blocks succeeds vacuously.

## Remarks

The lemma number refers to the unrefereed arXiv version; a revised version appeared at STACS 2013.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy and Factorization of multidimensional Subshifts of Finite Type*](https://arxiv.org/html/1204.4988v1) (2012), §§1.1–1.2 and Lemma 3.5 and its proof.
