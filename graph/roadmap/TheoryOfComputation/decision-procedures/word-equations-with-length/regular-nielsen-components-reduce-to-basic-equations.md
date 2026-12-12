# Regular Nielsen components reduce to basic equations

Let $E$ be a regular word equation $\alpha=\beta$ whose two sides are nonempty. Let $\alpha'$ and $\beta'$ be the shortest nonempty prefixes of $\alpha$ and $\beta$ such that

$$
\operatorname{var}(\alpha')\cap\operatorname{qv}(E)
=
\operatorname{var}(\beta')\cap\operatorname{qv}(E),
$$

and let

$$
E_{\mathrm{basic}}
=
\bigl(\pi_{\operatorname{qv}(E)}(\alpha')
=
\pi_{\operatorname{qv}(E)}(\beta')\bigr).
$$

Then $E_{\mathrm{basic}}$ is basic, and one of the following holds:

1. its length-preserving Nielsen component $G^{\Rightarrow}_{[E_{\mathrm{basic}}]}$ is isomorphic to an isolated path compression of order $|E|$ of $G^{\Rightarrow}_{[E]}$; or
2. $E_{\mathrm{basic}}$ is $x=x$ for one variable $x$, and $G^{\Rightarrow}_{[E]}$ is a directed cycle of length less than $|E|$.

## Depends on

- [Basic quadratic word equations](basic-word-equations.md)
- [Isolated path compressions of directed graphs](isolated-path-compressions.md)
- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Expansion

A complete proof should separate the paper's reduction into its constituent results. Definition 4.1 supplies basic equations; Lemma 4.2 and Corollaries 4.3–4.4 reduce a decomposable component to its shortest balanced prefixes; Definition 4.5 controls isolated path compression; and Lemma 4.7 analyzes the projection of an indecomposable equation. The diameter inequality in Remark 4.6 is also false: expanding both edges of a directed two-cycle with $n$ internal vertices gives diameter $2n+1$, which exceeds the claimed $(n+1)\operatorname{diam}(G_1)=n+1$. The corrected bound $(n+1)(\operatorname{diam}(G_1)+2)$ is sufficient for the same asymptotic argument. The proof of Lemma 4.7 must itself split the cases $|\operatorname{qv}(E)|=0$, $|\operatorname{qv}(E)|=1$ and $|\operatorname{qv}(E)|\ge2$, with the one-variable cycle stated as the second alternative above rather than as an isomorphism. Theorem 4.8 then combines Corollary 4.4 with that corrected lemma.

## Remarks

The source's Lemma 4.7 and Theorem 4.8 claim the isolated-path-compression conclusion in the one-variable cycle case as well. This is false. For $xa=ax$, the projected basic equation is $x=x$, whose component is one vertex with no edges, while $xa=ax\Rightarrow xa=ax$ gives a loop. The paper itself identifies the original component as a directed cycle of length less than $|E|$, but then incorrectly says that the claimed isomorphism follows. The second alternative above corrects that error and retains the linear diameter bound needed later. If $\operatorname{qv}(E)$ is empty, both relevant length-preserving graphs are single vertices. If one side of $E$ is empty, the prefixes in Theorem 4.8 are not defined and no length-preserving Nielsen step applies, so the component of $E$ is a single vertex.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Corollary 4.4, Definition 4.5, Remark 4.6, Lemma 4.7 and Theorem 4.8.
