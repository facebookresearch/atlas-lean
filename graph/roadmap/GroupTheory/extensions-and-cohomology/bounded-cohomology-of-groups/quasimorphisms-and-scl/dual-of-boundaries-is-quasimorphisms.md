# Dual of boundaries and quasimorphisms

Let $G$ be a group. Write $\widehat Q(G)$ for the vector space of real-valued [quasimorphisms](quasimorphism-and-defect.md) on $G$, and $H^1(G;\mathbb{R})$ for the first real cohomology of $G$. The bounded linear dual of $B_1(G;\mathbb{R})$, with the [Gersten boundary norm](gersten-boundary-norm.md), is identified by restriction with

$$
\widehat Q(G)/H^1(G;\mathbb{R}).
$$

For a representative $\phi \in \widehat Q(G)$, the operator norm of the corresponding functional is its [defect](quasimorphism-and-defect.md):

$$
\|\phi|_{B_1(G;\mathbb{R})}\|_{\mathrm{op}}
= D(\phi) = \|\delta\phi\|_\infty,
$$

where $\delta\phi$ is the coboundary of $\phi$.

## Depends on

- [Quasimorphism and defect](quasimorphism-and-defect.md)
- [Gersten boundary norm](gersten-boundary-norm.md)

## Proof depends on

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Quasimorphism and defect](quasimorphism-and-defect.md)
- The quotient-norm pullback and coboundary characterization in Calegari, Lemma 2.56.

## Expansion

- Prove that a bounded linear functional $f$ on $B_1(G;\mathbb{R})$ pulls back to $F(A)=f(\partial A)$ on $C_2(G;\mathbb{R})$ with the same operator norm, as in Calegari, Lemma 2.56.
- Prove the coboundary characterization and uniqueness modulo $H^1(G;\mathbb{R})$ used in Calegari, Lemma 2.56.
- Prove the two inequalities identifying the operator norm with $D(\phi)$ in Calegari, Lemma 2.56.

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Lemma 2.56, p. 30.
