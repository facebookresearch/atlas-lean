# Subshifts from allowed rectangular patterns

Let $A$ be a finite alphabet, let $n,m$ be positive integers, and put
$D_{n,m}=\{0,\ldots,n-1\}\times\{0,\ldots,m-1\}\subseteq\mathbb Z^2$. A two-dimensional
configuration is a map $c\colon\mathbb Z^2\to A$. Its set of $D_{n,m}$-patterns is

$$
L_{D_{n,m}}(c)=\bigl\{d\mapsto c(u+d):u\in\mathbb Z^2\bigr\}\subseteq A^{D_{n,m}}.
$$

For a set $P\subseteq A^{D_{n,m}}$ of allowed patterns, define

$$
V(P)=\bigl\{c\in A^{\mathbb Z^2}:L_{D_{n,m}}(c)\subseteq P\bigr\}.
$$

Thus $V(P)$ is the subshift of finite type obtained by forbidding the patterns in $A^{D_{n,m}}\setminus P$; it may be empty. A configuration is *periodic* in the convention of the source when it is invariant under translation by some nonzero vector in $\mathbb Z^2$, and it is *doubly periodic* when it has two linearly independent period vectors.

## Depends on

- [Subshifts of finite type on a finitely generated group](../../../Dynamics/topological-symbolic-dynamics/decision-problems-for-subshifts-of-finite-type/subshifts-of-finite-type-on-groups.md)

## Proof depends on

None.

## Sources

- J. Kari and E. Moutot, "Decidability and periodicity of low complexity tilings", *Theory of Computing Systems* 67(1):125–148, 2023 (online 2021), doi:10.1007/s00224-021-10063-8; read in arXiv:1904.01267v2: Section 2, from the opening definitions through the definition of $V(P)$ in Section 2.2 (rectangles, configurations, patterns, periodicity, subshifts of finite type, and allowed-pattern presentations).
