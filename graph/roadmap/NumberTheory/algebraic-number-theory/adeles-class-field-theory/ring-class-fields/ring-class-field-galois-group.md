# Galois group of a ring class field

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$ with
class group $C(\mathcal{O})$, the group of proper fractional $\mathcal{O}$-ideals (lattices
$\mathfrak{b} \subset K$ in $\mathbb{C}$ that are
[proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
of $\mathcal{O}$) modulo principal ideals, of order the class number $h(\mathcal{O})$, and $L$ the
[ring class field](ring-class-field.md) of $\mathcal{O}$. Then $L$ is a finite Galois extension of $K$,
and there is a group isomorphism

$$\Psi \colon \mathrm{Gal}(L/K) \xrightarrow{\ \sim\ } C(\mathcal{O})$$

such that, for every $\sigma \in \mathrm{Gal}(L/K)$ with $\Psi(\sigma) = [\mathfrak{c}]$,

$$\sigma\bigl(j(\mathfrak{b})\bigr) = j(\mathfrak{c}^{-1}\mathfrak{b}) \qquad \text{for every proper fractional } \mathcal{O}\text{-ideal } \mathfrak{b}.$$

In particular $L/K$ is abelian of degree $[L : K] = h(\mathcal{O})$, and $\mathrm{Gal}(L/K)$ permutes
the values $j(\mathfrak{b})$ transitively. For $\mathcal{O} = \mathcal{O}_K$, $L$ is the Hilbert class
field $H$ of $K$ ([generation of the Hilbert class field by $j$](../hilbert-class-field/hilbert-class-field-generated-by-j.md)),
and comparing the formula with the
[Artin action on CM $j$-invariants](../hilbert-class-field/artin-action-on-cm-j-invariants.md),
$\mathrm{art}_{H/K}(\mathfrak{b})(j(\mathfrak{a})) = j(\mathfrak{b}^{-1}\mathfrak{a})$, shows that $\Psi$
is the inverse of the isomorphism from the class group onto $\mathrm{Gal}(H/K)$ induced by the Artin map.

## Depends on

- [Ring class field of an imaginary quadratic order](ring-class-field.md)
- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)

## Proof depends on

- [Integer coefficients of the class equation of an imaginary quadratic order](class-equation-integer-coefficients.md), for $L$ being the splitting field over $K$ of a polynomial in $\mathbb{Z}[X]$, hence finite and Galois over $K$, and for the distinct values $j(\mathfrak{b})$, one for each class, on which the class group acts freely
- [The class group acts on the j-invariants of proper ideals](class-group-action-on-cm-j-invariants.md), for the free and transitive action $[\mathfrak{c}] \cdot j(\mathfrak{b}) = j(\mathfrak{c}^{-1}\mathfrak{b})$
- [The Galois group of a ring class field embeds in the class group](galois-group-embeds-in-class-group.md), for $\Psi$ as a well-defined injective homomorphism
- [Primes of the ring class field representing each class](primes-representing-each-class.md), for a prime representing each class
- [The Frobenius element of a representing prime maps to its class](frobenius-maps-to-class-of-prime.md), for surjectivity of $\Psi$
- [Chosen Frobenius element at a coprime prime](../artin-map/frobenius-at-coprime-prime.md), for the Frobenius element $\sigma_{\mathfrak{p}}$ of a prime of $K$ unramified in $L$
- [The j-invariant of a CM lattice generates the Hilbert class field](../hilbert-class-field/hilbert-class-field-generated-by-j.md), for $L = H$ when $\mathcal{O} = \mathcal{O}_K$
- [Artin symbols act on the j-invariants of CM lattices](../hilbert-class-field/artin-action-on-cm-j-invariants.md), for the comparison with the Artin map

## Proof sketch

By the class-equation page $L$ is the splitting field of a polynomial in $\mathbb{Z}[X]$, hence finite and Galois over $K$. The map $\Psi$, which sends $\sigma$ to the class $\alpha_\sigma$ with $\sigma(j(\mathfrak{b})) = \alpha_\sigma \cdot j(\mathfrak{b})$, is an injective homomorphism. For surjectivity, take a class $\alpha$ and a prime $\mathfrak{p}$ of $K$ representing it; its Frobenius element satisfies $\Psi(\sigma_{\mathfrak{p}}) = [\mathfrak{p} \cap \mathcal{O}] = \alpha$. So $\Psi$ is an isomorphism, and with $\Psi(\sigma) = [\mathfrak{c}]$ the definition of the action gives $\sigma(j(\mathfrak{b})) = j(\mathfrak{c}^{-1}\mathfrak{b})$. Hence $\mathrm{Gal}(L/K) \cong C(\mathcal{O})$ is abelian of order $h(\mathcal{O}) = [L : K]$, and its action on the values $j(\mathfrak{b})$ is transitive because the class group's is. For $\mathcal{O} = \mathcal{O}_K$, comparing the formula with the Artin action on CM $j$-invariants shows that $\Psi$ is the inverse of the Artin isomorphism.

## Remarks

The [main theorem of complex multiplication](../hilbert-class-field/main-theorem-of-complex-multiplication.md) describes the action of $\mathrm{Gal}(\overline{\mathbb{Q}}/K)$ on the torsion points of elliptic curves with complex multiplication by $K$ through idèles; as that page notes, it strengthens the Artin action on CM $j$-invariants used above for $\mathcal{O} = \mathcal{O}_K$.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), §20.3 and Theorem 20.14 ($\Psi$ is a well-defined injective homomorphism compatible with
  the actions), and [Lecture 21](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec21.pdf), Theorem 21.1 ($\Psi$ is an isomorphism, the First Main Theorem of Complex
  Multiplication) and Corollary 21.2. Sutherland's $\Psi$ sends $\sigma$ to the class $\alpha_\sigma$ with
  $j(E)^\sigma = \alpha_\sigma j(E)$, and $[\mathfrak{c}]$ acts by $j(\mathfrak{b}) \mapsto
  j(\mathfrak{c}^{-1}\mathfrak{b})$ (§20.3), which gives the formula above.
