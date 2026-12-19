# A contractible space has trivial reduced singular homology

Let $X$ be a contractible topological space, that is, a space homotopy equivalent to a one-point space (in particular $X$ is nonempty). Then its reduced singular homology groups with integer coefficients vanish: $\tilde H_n(X) = 0$ for every integer $n$.

## Proof sketch

For $n > 0$ the reduced group $\tilde H_n(X)$ equals $H_n(X)$. A homotopy equivalence induces isomorphisms on singular homology, so $H_n(X) \cong H_n(\mathrm{pt})$, and this is $0$ by the singular homology of a point. For $n = 0$, a contractible space is path-connected. For a path-connected space the augmentation induces an isomorphism $H_0(X) \to \mathbb{Z}$, so its kernel $\tilde H_0(X)$ is $0$. In degree $-1$ the augmented chain complex is $\mathbb{Z}$, and the augmentation $C_0(X) \to \mathbb{Z}$ is surjective because $X$ is nonempty, so $\tilde H_{-1}(X) = 0$. Below degree $-1$ the augmented chain complex is zero.

## Depends on

- [Contractible space](../../homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)
- [Reduced homology groups H̃_n(X) of a nonempty space, from the augmented singular chain complex](reduced-homology.md)

## Proof depends on

- [A contractible space is path-connected](../../homotopy-theory/contractibility-and-local-contractibility/contractible-space-path-connected.md)
- [For a nonempty path-connected space $X$, the zeroth singular homology $H_0(X)$ is isomorphic to $\mathbb{Z}$](h0-path-connected.md)
- [Singular homology of a one-point space: $H_0 \cong \mathbb{Z}$ and $H_n = 0$ for $n \neq 0$](homology-of-point.md)
- [A homotopy equivalence between topological spaces induces isomorphisms on all singular homology groups](homotopy-equivalence-homology-isomorphism.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002, Section 2.1, the remark after Corollary 2.11.
