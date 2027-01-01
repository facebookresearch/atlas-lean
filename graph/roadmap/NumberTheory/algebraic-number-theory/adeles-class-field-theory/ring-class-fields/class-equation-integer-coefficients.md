# Integer coefficients of the class equation of an imaginary quadratic order

Let $K \subset \mathbb{C}$ be an imaginary quadratic field and $\mathcal{O}$ an order in $K$, with class
group $C(\mathcal{O})$, the group of proper fractional $\mathcal{O}$-ideals modulo principal ideals, of
order $h = h(\mathcal{O})$. A proper fractional $\mathcal{O}$-ideal is a lattice
$\mathfrak{a} \subset K$ in $\mathbb{C}$ that is a
[proper ideal](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
of $\mathcal{O}$, and
$j(\mathfrak{a}) = 1728\, g_2(\mathfrak{a})^3 / (g_2(\mathfrak{a})^3 - 27\, g_3(\mathfrak{a})^2)$ is its
$j$-invariant, with $g_2$ and $g_3$ the Eisenstein invariants of the lattice. Let
$\mathfrak{a}_1, \ldots, \mathfrak{a}_h$ represent the classes of $C(\mathcal{O})$. Then:

1. for proper fractional $\mathcal{O}$-ideals $\mathfrak{a}$ and $\mathfrak{b}$,
   $j(\mathfrak{a}) = j(\mathfrak{b})$ exactly when $[\mathfrak{a}] = [\mathfrak{b}]$ in
   $C(\mathcal{O})$; so $j(\mathfrak{a}_1), \ldots, j(\mathfrak{a}_h)$ are distinct, and they are all
   the values $j(\mathfrak{a})$;
2. $j(\mathfrak{a})$ is an algebraic integer for every proper fractional $\mathcal{O}$-ideal
   $\mathfrak{a}$;
3. the class equation of $\mathcal{O}$,

    $$H_{\mathcal{O}}(X) = \prod_{i=1}^{h} \bigl(X - j(\mathfrak{a}_i)\bigr),$$

    has coefficients in $\mathbb{Z}$.

Part 1 and part 2 are the two lemmas below. For part 3, following the last paragraph of Sutherland's
proof of Theorem 20.12 (Lecture 20, p. 6), $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
maps each $j(\mathfrak{a}_i)$ to some $j(\mathfrak{a}_k)$, hence permutes the distinct roots of
$H_{\mathcal{O}}$; its coefficients, symmetric in the roots, are fixed by the Galois group and are
algebraic integers, so they lie in $\mathbb{Q} \cap \overline{\mathbb{Z}} = \mathbb{Z}$.

## Depends on

- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)

## Proof depends on

- [Homothetic period pairs](../../../../Analysis/special-functions/elliptic-functions/homothetic-complex-period-lattices/is-homothetic.md), for homothety of lattices
- [The `j`-invariant separates lattices in a subfield](../../../../Analysis/special-functions/elliptic-functions/j-invariant-eq-iff-exists-mem-subfield.md), applied to proper fractional ideals for part 1
- [The j-invariant of a proper ideal is an algebraic integer](proper-ideal-j-invariant-algebraic-integer.md), for part 2 and the integrality of the coefficients
- [Galois conjugates of the j-invariants of proper ideals](galois-permutes-j-invariants-of-proper-ideals.md), for the Galois action on the roots

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 19](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec19.pdf), Theorem 19.17 ($\Phi_N \in \mathbb{Z}[X, Y]$), and [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), §20.3 (the free and transitive action of $C(\mathcal{O})$ on the
  $j$-invariants of the curves with complex multiplication by $\mathcal{O}$, which are the tori
  $\mathbb{C}/\mathfrak{b}$ for proper $\mathcal{O}$-ideals $\mathfrak{b}$), Theorem 20.12 (integer
  coefficients) with its proof, and Corollary 20.13 (integrality of $j$).
