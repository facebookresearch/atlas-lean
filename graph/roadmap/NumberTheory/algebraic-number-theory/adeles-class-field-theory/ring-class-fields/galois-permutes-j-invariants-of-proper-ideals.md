# Galois conjugates of the j-invariants of proper ideals

Let $K \subset \mathbb{C}$ be an imaginary quadratic field and $\mathcal{O}$ an order in $K$. The $j$-invariants of proper fractional $\mathcal{O}$-ideals (lattices in $K$ that are [proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md) of $\mathcal{O}$) are [algebraic](proper-ideal-j-invariant-algebraic-integer.md), and for every $\sigma \in \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ and every proper fractional $\mathcal{O}$-ideal $\mathfrak{a}$ there is a proper fractional $\mathcal{O}$-ideal $\mathfrak{b}$ with

$$\sigma\bigl(j(\mathfrak{a})\bigr) = j(\mathfrak{b}).$$

## Depends on

- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
- [JInvariant](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md)
- [The j-invariant of a proper ideal is an algebraic integer](proper-ideal-j-invariant-algebraic-integer.md)

## Expansion

This node is still to be broken down. The notes' argument uses results of earlier lectures: the elliptic curves over $\mathbb{C}$ with endomorphism ring $\mathcal{O}$ are the tori $\mathbb{C}/\mathfrak{b}$ for proper $\mathcal{O}$-ideals $\mathfrak{b}$ (recalled in §20.3; on the lattice side, the [endomorphism ring of a period lattice](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/endomorphism-ring.md), which [homothetic lattices share](../../../quadratic-forms-sums-of-squares/binary-quaternary-forms/form-classes-and-proper-ideal-classes/endomorphism-ring-eq.md)); a curve whose $j$-invariant is algebraic has a Weierstrass model over $\mathbb{Q}(j)$ (Theorem 13.12, cited there); applying $\sigma$ to the Weierstrass coefficients gives a curve $E^\sigma$ with $j(E^\sigma) = \sigma(j(E))$; and $\sigma$ induces a ring isomorphism $\mathrm{End}(E) \cong \mathrm{End}(E^\sigma)$. A good expansion states and links each of these.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), the second and third paragraphs of the proof of Theorem 20.12 (p. 6), and §20.3 (p. 5).
