# The Frobenius element of a representing prime maps to its class

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$, $L$ the [ring class field](ring-class-field.md) of $\mathcal{O}$, and $\Psi \colon \mathrm{Gal}(L/K) \to C(\mathcal{O})$ the [injective homomorphism](galois-group-embeds-in-class-group.md) with $\sigma(j(\mathfrak{b})) = \Psi(\sigma) \cdot j(\mathfrak{b})$. Let $\mathfrak{p}$ be a prime of $K$ satisfying the four conditions of [primes representing each class](primes-representing-each-class.md), and let $\sigma_{\mathfrak{p}} \in \mathrm{Gal}(L/K)$ be its [Frobenius element](../artin-map/frobenius-at-coprime-prime.md). Then

$$\Psi(\sigma_{\mathfrak{p}}) = [\mathfrak{p} \cap \mathcal{O}].$$

## Depends on

- [Ring class field of an imaginary quadratic order](ring-class-field.md)
- [The Galois group of a ring class field embeds in the class group](galois-group-embeds-in-class-group.md)
- [Primes of the ring class field representing each class](primes-representing-each-class.md)
- [Chosen Frobenius element at a coprime prime](../artin-map/frobenius-at-coprime-prime.md)

## Proof depends on

- [The class group acts on the j-invariants of proper ideals](class-group-action-on-cm-j-invariants.md), for the isogeny $E \to \mathfrak{p}E$ of degree $p$
- [Isogeny of elliptic curves](../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for the factorization of the reduced isogeny through Frobenius
- [Existence and uniqueness of the dual isogeny](../../../../AlgebraicGeometry/elliptic-curves/isogenies-of-elliptic-curves/dual-isogeny.md), for passing between $\mathfrak{p}$ and its conjugate

## Proof sketch

Write $\mathfrak{p}$ also for the $\mathcal{O}$-ideal $\mathfrak{p} \cap \mathcal{O}$, of norm $p$. Fix a prime $\mathfrak{q}$ of $L$ above $\mathfrak{p}$ and a curve $E$ over $L$ with complex multiplication by $\mathcal{O}$ and good reduction at $\mathfrak{q}$, and write $\bar E$ for reductions modulo $\mathfrak{q}$.

- The Frobenius element induces the $p$-power Frobenius automorphism of $\mathcal{O}_L/\mathfrak{q}$, so $\overline{E^{\sigma_{\mathfrak{p}}}}$ is the target of the purely inseparable Frobenius isogeny $\pi \colon \bar E \to \bar E^{(p)}$ of degree $p$.
- The ideal $\mathfrak{p}$ acts by an isogeny $\varphi_{\mathfrak{p}} \colon E \to \mathfrak{p}E$ of degree $p$, whose reduction $\varphi$ still has degree $p$. Since $\hat\varphi \circ \varphi$ is multiplication by $p$, which is inseparable in characteristic $p$, one of $\varphi$ and $\hat\varphi$ is inseparable; replacing $E$ by $\mathfrak{p}E$ and $\mathfrak{p}$ by its conjugate if needed, $\varphi$ is.
- By the factorization through Frobenius, $\varphi = \varphi_{\mathrm{sep}} \circ \pi$ with $\varphi_{\mathrm{sep}}$ of degree $1$, an isomorphism. So $\overline{\mathfrak{p}E} \cong \overline{E^{\sigma_{\mathfrak{p}}}}$, and $j(\mathfrak{p}E) \equiv j(E^{\sigma_{\mathfrak{p}}}) \pmod{\mathfrak{q}}$.
- By condition 4 the values $j(\mathfrak{b})$ stay distinct modulo $\mathfrak{q}$, so $j(E)^{\sigma_{\mathfrak{p}}} = j(\mathfrak{p}E) = [\mathfrak{p}] \cdot j(E)$. A class is determined by its action on one value, since the action is free, so $\Psi(\sigma_{\mathfrak{p}}) = [\mathfrak{p}]$.

## Remarks

For $\mathcal{O} = \mathcal{O}_K$ this is the prime-ideal case of the [Artin action on CM $j$-invariants](../hilbert-class-field/artin-action-on-cm-j-invariants.md), whose proof reduces the same isogeny modulo primes.

For such a prime, the reduction modulo a prime $\mathfrak{q}$ of $L$ above $\mathfrak{p}$, which shows that $\Psi(\sigma_{\mathfrak{p}}) = [\mathfrak{p} \cap \mathcal{O}] = \alpha$, so $\Psi$ is surjective (Lecture 21, proof of Theorem 21.1).

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 21](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec21.pdf), proof of Theorem 21.1 (pp. 3–4), which uses Lecture 5, Corollary 5.4 (factorization of an inseparable isogeny through Frobenius).
