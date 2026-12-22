# Real type and realization over the real numbers

Let $V$ be a finite-dimensional irreducible complex representation of a finite group $G$. It is of real type if and only if there is a real representation $U$ of $G$ and an isomorphism of complex $G$-representations $\mathbb C\otimes_{\mathbb R}U\cong V$. Here $G$ acts on the $U$ factor.

## Depends on

- [Frobenius–Schur indicator](../frobenius-schur-indicator.md)
- [Isomorphism classes of simple representations](../../burnside-s-p-a-q-b-theorem/irr.md)
- [Base change of a representation](../../../../RepresentationTheory/representations-of-groups/absolutely-irreducible-representations/base-change.md)
- [Base change acts on the module factor](../../../../RepresentationTheory/representations-of-groups/absolutely-irreducible-representations/base-change-tmul.md)

## Proof depends on

- [The square of the antilinear operator of a self-dual irreducible](antilinear-operator-of-a-self-dual-irreducible.md)

## Expansion

- Define a *real structure* on a complex vector space $V$ as a conjugate-linear map $S\colon V\to V$ with $S^2=\mathrm{id}_V$, and call it $G$-equivariant when $S(gv)=gS(v)$ for all $g\in G$ and $v\in V$ (Robbin, Theorem 3(2), p. 2).
- Prove that if $U$ is a real representation of $G$, then $z\otimes u\mapsto\bar z\otimes u$ is a $G$-equivariant real structure on $\mathbb C\otimes_{\mathbb R}U$ (Robbin, proof of Theorem 3, p. 2).
- Prove that if $S$ is a $G$-equivariant real structure on a complex representation $V$, then $U=\{v\in V: S(v)=v\}$ is a real representation of $G$ and $z\otimes u\mapsto zu$ is an isomorphism $\mathbb C\otimes_{\mathbb R}U\to V$ of complex $G$-representations (Robbin, proof of Theorem 3, p. 2).
- Prove that if a complex representation $V$ of $G$ has a $G$-equivariant real structure, then $V$ carries a nondegenerate $G$-invariant symmetric bilinear form (Robbin, proof of Theorem 3, p. 3).
- Prove that if a complex representation $V$ of $G$ carries a nondegenerate $G$-invariant symmetric bilinear form, then $V$ has a $G$-equivariant real structure (Robbin, proof of Theorem 3, p. 3).

## Sources

Source: J. W. Robbin, [*Real, Complex, and Quarternionic Representations*](https://people.math.wisc.edu/~jwrobbin/angelic/RCH-G.pdf), 10 March 2006, §1, Theorem 3(1–3) and its proof, pp. 2–3, and §2, Definition 4 and Corollary 8(I), p. 4; applied to a finite group.

Source: B. Conrad, [*Frobenius-Schur indicator*](https://math.stanford.edu/~conrad/210BPage/handouts/realrep.pdf), Math 210B, §§1–2, p. 1 (realization by scalar extension) and Theorem 2.1(ii), p. 2 (real type).
