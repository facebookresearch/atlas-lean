# Conjugacy in `SU₂` is determined by the trace

Two elements of `SU₂`
with the same trace are conjugate in `SU₂`.

## Expansion

Derived here, not stated by the cited sources. **Would the trace in a different representation distinguish the two lifts?** Let $R\in\mathrm{SO}(3)$ have real trace $s$. Its lifts $g,-g\in\mathrm{SU}(2)$ have defining traces $u,-u$. If $g$ is [diagonalised](su2-conj-to-diag.md) with eigenvalues $z,z^{-1}$, conjugation on the complexified traceless matrices has eigenvalues $1,z^2,z^{-2}$. Thus $s=1+z^2+z^{-2}=u^2-1$.

For a half-turn, $s=-1$. Both defining traces are zero, so the two distinct lifts are conjugate. For the rotation that cyclically permutes the three coordinate axes, $s=0$. The defining traces are then $1$ and $-1$, so the lifts are not conjugate. Yet the tensor product of [spin one-half](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/spin-half-rotations/spin-half-rotation-operator.md) with spin one has character $us$: spin one is the complexified rotation action, and tensor characters multiply. This character vanishes on both lifts in both examples. It does not descend to a function on rotations: above the identity rotation its values are $6$ and $-6$. It is the **defining** trace, not an arbitrary character value, that distinguishes conjugacy classes here.

## Sources

- Frédéric Paulin, *Introduction aux groupes de Lie pour la physique*, lecture notes, Université Paris-Saclay, 2023–2024. [Proposition 2.4, pp. 55–56](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=55): the Adjoint representation gives a surjective morphism of Lie groups $\phi:\mathrm{SU}(2)\to\mathrm{SO}(3)$ with kernel $\{\pm\mathrm{id}\}$. [Examples (1) and (2), p. 63](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=63): the fundamental representation of $\mathrm{SU}(2)$ on $\mathbb C^2$ is the spin-$\tfrac12$ representation, and its Adjoint representation is the spin-$1$ representation. [Characters, pp. 66–67](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_centrale.pdf#page=66): a character of $\mathrm{SU}(2)$ is determined by its values on the matrices $\operatorname{diag}(e^{it},e^{-it})$, and the character of a tensor product is the product of the characters (Proposition 2.14(2)).
