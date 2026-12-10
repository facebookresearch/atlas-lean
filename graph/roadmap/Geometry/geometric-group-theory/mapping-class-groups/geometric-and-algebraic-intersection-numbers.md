# Geometric and algebraic intersection numbers on a surface

The geometric intersection number $i(\alpha, \beta)$ of two isotopy classes of simple closed curves on a surface $S$ is the minimum cardinality $|a \cap b|$ over transverse representatives $a \in \alpha$, $b \in \beta$, whereas the algebraic intersection number $\hat{\imath}(a, b)$ is the signed homological pairing on $H_1(S; \mathbb{Z})$, satisfying $|\hat{\imath}(a, b)| \le i(\alpha, \beta)$.

Let $S$ be an oriented surface of finite type. A simple closed curve on $S$ is **essential** if it does not bound an embedded disk, a once-punctured disk, or an annulus cobounded by a boundary component of $S$.

**Definition (Geometric and algebraic intersection numbers — Farb–Margalit, §§1.2.3, 6.1).**

1. For two free isotopy classes $\alpha, \beta$ of simple closed curves on $S$, the **geometric intersection number** is

    $$
    i(\alpha, \beta) = \min\bigl\{|a \cap b| : a \in \alpha,\; b \in \beta,\; a \pitchfork b\bigr\} \in \mathbb{N}.
    $$

    Two transverse representatives $a \in \alpha$ and $b \in \beta$ are in **minimal position** if $|a \cap b| = i(\alpha, \beta)$.

2. For two oriented simple closed curves $a, b$ intersecting transversely, the **algebraic intersection number** $\hat{\imath}(a, b) \in \mathbb{Z}$ is the signed sum of $+1$ (positive orientation frame $(T_p a, T_p b)$) and $-1$ (negative orientation frame) over $p \in a \cap b$. It depends only on the homology classes $[a], [b] \in H_1(S; \mathbb{Z})$, defines a skew-symmetric bilinear pairing $\hat{\imath}$ on $H_1(S; \mathbb{Z}) \times H_1(S; \mathbb{Z})$ (nondegenerate/symplectic when $S = S_g$ is closed), and satisfies

    $$
    \bigl|\hat{\imath}(a, b)\bigr| \le i(\alpha, \beta),
    \qquad
    i(\alpha, \beta) \equiv \hat{\imath}(a, b) \pmod{2}.
    $$

Both $i(\cdot, \cdot)$ and $\hat{\imath}(\cdot, \cdot)$ are invariant under the action of $\mathrm{Mod}(S)$ (whereas orientation-reversing mapping classes negate $\hat{\imath}$ while preserving $i$).

## Depends on

- [Mapping class group of an orientable surface](mapping-class-group-of-a-surface.md)
- [Classification of closed surfaces](../../../Topology/manifolds-geometric-topology/classification-of-surfaces/classification-of-surfaces.md)

## Proof depends on

None.

## Sources

- Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, Princeton Mathematical Series 49, Princeton University Press, 2012, [publisher catalog](https://press.princeton.edu/books/hardcover/9780691147949/a-primer-on-mapping-class-groups), Chapter 1 (Section 1.2.3) and Chapter 6 (Section 6.1).
