# The square of the antilinear operator of a self-dual irreducible

Let $V$ be a finite-dimensional irreducible complex representation of a finite group $G$, of real or quaternionic type. Choose a nonzero $G$-invariant complex bilinear form $B$ and a $G$-invariant positive definite Hermitian form $h$, conjugate-linear in its first argument. Define $J:V\to V$ by $B(v,w)=h(Jv,w)$. Then $J$ is conjugate-linear and $J^2=\lambda\,\mathrm{id}_V$ for a real scalar $\lambda$. The scalar is positive in real type and negative in quaternionic type. Rescaling $h$ by a positive factor allows $J^2$ to be normalized to $\mathrm{id}_V$ and $-\mathrm{id}_V$, respectively.

## Depends on

- [Frobenius–Schur indicator](../frobenius-schur-indicator.md)
- [Isomorphism classes of simple representations](../../burnside-s-p-a-q-b-theorem/irr.md)

## Proof depends on

- [Schur's lemma, dimension form](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/finrank-intertwining-map-eq-one-or-zero.md)
- [Is Intertwining Map dual iff invariant](../is-intertwining-map-dual-iff-invariant.md)

## Expansion

- Prove that for each $v\in V$ there is a unique $Jv\in V$ with $B(v,w)=h(Jv,w)$ for all $w\in V$ (Ganev, §3, p. 5).
- Prove that $J(gv)=gJ(v)$ for all $g\in G$ and $v\in V$ (Ganev, §3, p. 5).
- Prove that $J^2$ is a complex-linear $G$-equivariant endomorphism of $V$ (Ganev, §3, p. 5).
- Prove that if $B(w,v)=\varepsilon B(v,w)$ for all $v,w$ with $\varepsilon=\pm1$, then $h(Jv,Jv)=\varepsilon\,h(J^2v,v)$ for every $v\in V$ (Ganev, §3, p. 5).
- Prove that replacing $h$ by $c\,h$ for a real $c>0$ replaces $J$ by $c^{-1}J$ (Ganev, §3, p. 5).

## Sources

Source: I. Ganev, [*Real and Quaternionic Representations of Finite Groups*](https://ivganev.github.io/notes/files/RealQuatRepns.pdf), December 2011, §2, p. 3 (Hermitian convention), and §3, pp. 5–6 (construction from a nondegenerate bilinear form and a Hermitian form, sign of the scalar, and normalization).
