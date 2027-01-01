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

## Expansion

The following results remain to be stated and linked:

- invariance of complex multiplication by $\mathcal{O}$ under
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ for elliptic curves over number fields
  (Sutherland, Lecture 20, proof of Theorem 20.12);
- for an elliptic curve $E/L$ with $E(\mathbb{C}) \simeq \mathbb{C}/\mathfrak{b}$ and an integral
  representative $\mathfrak{c}$ of the [acting class](class-group-action-on-cm-j-invariants.md),
  the isogeny to $\mathfrak{c}E$ with complex torus $\mathbb{C}/\mathfrak{c}^{-1}\mathfrak{b}$
  (Lecture 20, §20.3) and the geometric isomorphism
  $(\mathfrak{c}E)^\sigma \simeq \mathfrak{c}^\sigma E^\sigma$ for $\sigma \in \mathrm{Gal}(L/K)$
  (Lecture 20, equation (2), whose proof the notes omit and cite from Silverman,
  *Advanced topics in the arithmetic of elliptic curves*, Prop. II.2.5);
- the injective homomorphism $\Psi$ compatible with both actions (Lecture 20, Theorem 20.14);
- good reduction of fixed models over $L$ for the distinct values $j(\mathfrak{b})$ and pairwise
  distinct residues of these values at all but finitely many primes of $L$ (Lecture 21, proof of
  Theorem 21.1);
- the identity $\Psi(\sigma_{\mathfrak{p}}) = [\mathfrak{p} \cap \mathcal{O}]$ for arithmetic
  Frobenius at a prime $\mathfrak{p}$ of $K$ of prime norm $p$, away from the conductor of
  $\mathcal{O}$, with $p$ unramified in $K$, $\mathfrak{p}$ unramified in $L$ and the preceding
  reduction conditions at every prime above $\mathfrak{p}$ (Lecture 21, proof of Theorem 21.1).

## Depends on

- [Ring class field of an imaginary quadratic order](ring-class-field.md)
- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
- [The $j$-invariant of a period lattice](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md)
- [Membership of the $j$-invariant in the ring class field](j-invariant-mem-ring-class-field.md)
- [Hilbert class field of a number field](../hilbert-class-field/is-hilbert-class-field.md)
- [Artin map](../artin-map/artin-map.md)

## Proof depends on

- [Integer coefficients of the class equation of an imaginary quadratic order](class-equation-integer-coefficients.md), for the integral polynomial with the distinct CM values as roots
- [The class group action on CM $j$-invariants](class-group-action-on-cm-j-invariants.md)
- [Realising a given $j$-invariant over the base field](../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/a-weierstrass-model-with-prescribed-j-invariant/realising-a-given-j-invariant-over-the-base-fiel.md), for models over $L$
- [Finiteness of the ramified primes in a number field extension](../../discriminants-ramification/ramification-in-extensions-of-number-fields/finite-ramified-primes.md)
- [Generation of the class group by primes of prime norm](../../discriminants-ramification/orders-in-number-fields/closure-class-group-mk-eq-top.md), with norms avoiding any prescribed finite set of rational primes
- [Contraction of an extended ideal coprime to the conductor](../../discriminants-ramification/orders-in-number-fields/comap-map-eq-of-sup-eq-top.md)
- [The residue ring of an ideal coprime to the conductor](../../discriminants-ramification/orders-in-number-fields/quotient-map-map-bijective.md)
- [The index of a lattice multiplied by a proper ideal of prime norm](../../quadratic-fields/ideals-and-orders-in-quadratic-fields/lattice-mul-le-and-rel-index-eq-of-rel-i.md)
- [Chosen Frobenius element at a coprime prime](../artin-map/frobenius-at-coprime-prime.md), for a modulus supported at the ramified finite primes
- [The arithmetic Frobenius congruence at a prime above the given prime](../artin-map/frobenius-at-coprime-prime-spec.md)
- [Independence of the prime above in an abelian extension](../../../../RingTheory/ramification/frobenius-elements/arith-frob-at-eq-of-under-eq.md)
- [Generation of the Hilbert class field by $j$](../hilbert-class-field/hilbert-class-field-generated-by-j.md), for the maximal order
- [Artin action on CM $j$-invariants](../hilbert-class-field/artin-action-on-cm-j-invariants.md), for the maximal order

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), §20.3 and Theorem 20.14 ($\Psi$ is a well-defined injective homomorphism compatible with
  the actions), and [Lecture 21](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec21.pdf), Theorem 21.1 ($\Psi$ is an isomorphism, the First Main Theorem of Complex
  Multiplication) and Corollary 21.2. Sutherland's $\Psi$ sends $\sigma$ to the class $\alpha_\sigma$ with
  $j(E)^\sigma = \alpha_\sigma j(E)$, and $[\mathfrak{c}]$ acts by $j(\mathfrak{b}) \mapsto
  j(\mathfrak{c}^{-1}\mathfrak{b})$ (§20.3), which gives the formula above.
