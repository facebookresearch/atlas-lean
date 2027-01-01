# Differences and complements of oscillator enhancements

Fix a local field $F$ of characteristic zero, a nontrivial unitary
additive character $\psi$ and the $\epsilon$-Hermitian right $D$-space
$U$ of the [enhanced oscillator construction](enhanced-oscillator-representations.md).
For a nondegenerate $(-\epsilon)$-Hermitian left $D$-space $V$, write

$$
N_V=\mathrm H(U\otimes_D V),\qquad \bar J_U(V)=\bar G(U)\ltimes N_V.
$$

Use the Heisenberg product with central term $\langle w,w'\rangle$
and central character $\psi$. An oscillator representation restricts to
an irreducible representation of $N_V$ with this central character.
Representations are smooth and, over archimedean fields, on Fréchet
spaces with moderate growth. Characters are smooth complex characters
in the same category.

Two oscillator representations of $\bar J_U(V)$ with these Heisenberg
data differ, up to isomorphism, by a unique character of $\bar J_U(V)$
trivial on $N_V$. For enhancements the character factors through $G(U)$:
in the symplectic case the nonidentity covering element $\varepsilon_U$
must act on both representations by $(-1)^{\dim_D V}$.

The classes in $\widehat W_U^+$ with underlying space isometric to $V$
form a torsor for the character group of $G(U)$. That is, this set is
nonempty and exactly one character carries any given class to any other.
The action of $\chi$ is addition of the enhancement of the zero space
on which $(\bar g,(0,t))$ acts by $\chi(g)\psi(t)$, where $g$ is the
image of $\bar g$ in $G(U)$.

If $\sigma_i=(V_i,\omega_i)$ for $i=1,2$ and $V_2$ embeds isometrically
in $V_1$, there is exactly one class $\tau\in\widehat W_U^+$ satisfying

$$
\sigma_2+\tau=\sigma_1.
$$

## Depends on

- [Enhanced oscillator representations](enhanced-oscillator-representations.md)

## Proof depends on

- [Stone–von Neumann theorem for Heisenberg groups over local fields](../stone-von-neumann-theorem.md), for smooth uniqueness and admissibility in the non-archimedean case.
- Smooth Stone–von Neumann in the moderate growth Fréchet category over archimedean fields.
- [Metaplectic group and the local Weil representation](../metaplectic-group-and-local-weil-representation.md), for operators implementing symplectic automorphisms.
- Existence of a genuine oscillator extension for each $V$ and commutation of the lifts of the two isometry groups in the Weil representation.
- Witt cancellation for nondegenerate Hermitian and skew-Hermitian spaces over $D$.

## Expansion

Identify the Heisenberg restrictions before comparing actions on the
extension. Account for transport by isometries of $V$ and for descent
through the covering kernel. Separate the choice of an orthogonal
complement from the choice of its enhancement.

## Sources

The character action and the complement assertion are derived here.
The reference gives context for the oscillator and enhancement conventions.

- B. Sun and C.-B. Zhu, *Conservation relations for local theta correspondence*, [arXiv:1204.2969v3](https://arxiv.org/abs/1204.2969v3) (2014), Lemma 1.4, p. 3 (not read; unverified), §3.3, Lemmas 3.7–3.10, pp. 18–19 (not read; unverified), and §7.1, p. 42 (not read; unverified), for the archimedean case.
