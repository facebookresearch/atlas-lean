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

Then $E_{\mathrm{basic}}$ is basic, and its length-preserving Nielsen component $G^{\Rightarrow}_{[E_{\mathrm{basic}}]}$ is isomorphic to an isolated path compression of order $|E|$ of $G^{\Rightarrow}_{[E]}$.

## Depends on

- [Basic quadratic word equations](basic-word-equations.md)
- [Isolated path compressions of directed graphs](isolated-path-compressions.md)
- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Remarks

The source's Lemma 4.7 handles the degenerate projections separately. If $\operatorname{qv}(E)$ is empty, both relevant length-preserving graphs are single vertices. If $\operatorname{qv}(E)$ has one variable, the projection can be the one-vertex component of $x=x$ while the original component is an isolated directed cycle of length less than $|E|$; its diameter therefore uses that linear bound rather than a multiple of zero. If one side of $E$ is empty, the prefixes in Theorem 4.8 are not defined and no length-preserving Nielsen step applies, so the component of $E$ is a single vertex.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Corollary 4.4, Definition 4.5, Remark 4.6, Lemma 4.7 and Theorem 4.8.
