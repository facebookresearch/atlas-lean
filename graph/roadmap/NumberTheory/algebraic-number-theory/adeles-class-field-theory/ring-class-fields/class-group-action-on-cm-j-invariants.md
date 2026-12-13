# The class group acts on the j-invariants of proper ideals

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$, and $C(\mathcal{O})$ the group of proper fractional $\mathcal{O}$-ideals modulo principal ideals, where a proper fractional $\mathcal{O}$-ideal is a lattice in $K$ that is a [proper ideal](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md) of $\mathcal{O}$. Let $J(\mathcal{O})$ be the set of the values $j(\mathfrak{b})$ of the [$j$-invariant](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md) at proper fractional $\mathcal{O}$-ideals $\mathfrak{b}$. Then

$$[\mathfrak{c}] \cdot j(\mathfrak{b}) = j(\mathfrak{c}^{-1}\mathfrak{b})$$

is a well-defined action of $C(\mathcal{O})$ on $J(\mathcal{O})$, and this action is free and transitive.

## Depends on

- [Lattices that are proper ideals](../../../../Analysis/special-functions/elliptic-functions/complex-multiplication-of-period-lattices/is-proper-ideal.md)
- [JInvariant](../../../../Analysis/special-functions/elliptic-functions/j-invariant.md)

## Proof depends on

- [The j-invariant determines the class of a proper ideal](proper-ideal-class-of-j-invariant.md), for well-definedness and freeness

## Proof sketch

The proper fractional $\mathcal{O}$-ideals form a group under multiplication, so $\mathfrak{c}^{-1}\mathfrak{b}$ is again one. By [the j-invariant determines the class of a proper ideal](proper-ideal-class-of-j-invariant.md), $j(\mathfrak{c}^{-1}\mathfrak{b})$ depends only on the class of $\mathfrak{c}^{-1}\mathfrak{b}$, hence only on $[\mathfrak{c}]$ and on $j(\mathfrak{b})$, and the rule is an action. It is transitive, since $[\mathfrak{b}\mathfrak{a}^{-1}]$ sends $j(\mathfrak{b})$ to $j(\mathfrak{a})$. It is free, since $j(\mathfrak{c}^{-1}\mathfrak{b}) = j(\mathfrak{b})$ gives $[\mathfrak{c}^{-1}\mathfrak{b}] = [\mathfrak{b}]$ by the same lemma, so $[\mathfrak{c}]$ is trivial.

## Remarks

The class $[\mathfrak{c}]$ sends $j(\mathfrak{b})$ to $j(\mathfrak{c}^{-1}\mathfrak{b})$ through the isogeny $\mathbb{C}/\mathfrak{b} \to \mathbb{C}/\mathfrak{c}^{-1}\mathfrak{b}$ (Sutherland, Lecture 20, §20.3).

For $\mathcal{O} = \mathcal{O}_K$ the [Artin action on CM $j$-invariants](../hilbert-class-field/artin-action-on-cm-j-invariants.md) realizes this action through the Artin map of the Hilbert class field.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), §20.3 (p. 5), which recalls that the class group acts on the curves with complex multiplication by $\mathcal{O}$ through these isogenies and that the action is free and transitive.
