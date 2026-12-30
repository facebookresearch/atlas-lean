# Containment of an SFT in a block-code image is Π⁰₂

Fix an integer $d\ge 2$ and write $B_t=[-t,t]^d\cap\mathbb Z^d$ for each integer $t\ge 0$. Let $X\subseteq A^{\mathbb Z^d}$ and $Y\subseteq C^{\mathbb Z^d}$ be SFTs given by finite lists of forbidden patterns on nonempty finite alphabets $A$ and $C$. Either shift may be empty. Let $F:A^{\mathbb Z^d}\to C^{\mathbb Z^d}$ be specified by a block-code table $f:A^{B_r}\to C$ with radius $r\ge 0$, so that $F(x)_z=f((x_{z+u})_{u\in B_r})$. A block is locally admissible for a shift if it contains no translated forbidden pattern of that shift. A block $m$ on $B_n$ is extensible to $Y$ if some $y\in Y$ satisfies $y|_{B_n}=m$.

**Lemma.** The inclusion $Y\subseteq F(X)$ holds if and only if for every integer $n\ge 0$ and every block $m\in C^{B_n}$ extensible to $Y$, there exists a locally admissible $X$-block $p$ on $B_{n+r}$ satisfying

$$
f((p_{z+u})_{u\in B_r})=m_z \qquad\text{for every }z\in B_n.
$$

This criterion is $\Pi^0_2$, uniformly in the finite presentations and code table. It does not assume the reverse inclusion $F(X)\subseteq Y$.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md), for the finite forbidden-pattern presentation used in the compactness argument.

## Expansion

If $Y\subseteq F(X)$, take the restriction of a full preimage of a point of $Y$ extending $m$. Conversely, for $y\in Y$ choose a locally admissible preimage of $y|_{B_n}$ for every $n$. The preimage blocks need not be nested. A diagonal subsequence stabilizes on each fixed box and gives a point $x\in X$, since any forbidden occurrence in $x$ would occur in a sufficiently large preimage block. At each site the local rule on the limiting window gives the corresponding symbol of $y$, hence $F(x)=y$. When $Y$ is empty, both the criterion and the inclusion are vacuous.

For the complexity bound, let $P(n,m)$ assert that such a locally admissible preimage on $B_{n+r}$ exists. Let $E(n,m,k)$, for $k\ge n$, assert that $m$ extends to a locally admissible $Y$-block on $B_k$. Both predicates are decidable by finite enumeration. Compactness gives extensibility to $Y$ exactly when $E(n,m,k)$ holds for every $k\ge n$. The criterion can therefore be written as

$$
\forall n\ge 0\ \forall m\in C^{B_n}\ \exists k\ge n\;\bigl(P(n,m)\lor\neg E(n,m,k)\bigr).
$$

## Remarks

The lemma number refers to the unrefereed arXiv version; a revised version appeared at STACS 2013.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy and Factorization of multidimensional Subshifts of Finite Type*](https://arxiv.org/html/1204.4988v1) (2012), §1.1 for admissibility and extensibility, and Lemma 3.4 and its proof.
