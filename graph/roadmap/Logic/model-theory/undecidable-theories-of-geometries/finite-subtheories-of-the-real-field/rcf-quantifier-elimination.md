# Quantifier elimination for real closed ordered fields

The first-order theory $\mathrm{RCF}$ of [real closed ordered fields](real-closed-ordered-field.md) has quantifier elimination in the language $\mathcal{L}_{\mathrm{or}} = \{+, -, \times, 0, 1, \le\}$: for every $\mathcal{L}_{\mathrm{or}}$-formula $\varphi(\bar{v})$ there exists a quantifier-free $\mathcal{L}_{\mathrm{or}}$-formula $\psi(\bar{v})$ in the same free variables such that

$$
\mathrm{RCF} \models \forall \bar{v}\,\bigl(\varphi(\bar{v}) \leftrightarrow \psi(\bar{v})\bigr).
$$

## Depends on

- [Real closed ordered field](real-closed-ordered-field.md)

## Proof depends on

None.

## Expansion

Marker's proof of Theorem 3.5 (§3, pp. 24-25) uses the following, which a good expansion records as pages:

- Marker's quantifier elimination test (§3, Theorem 3.1, p. 21): for a language $\mathcal{L}$ with at least one constant symbol, an $\mathcal{L}$-theory $T$ and an $\mathcal{L}$-formula $\varphi(\bar{v})$, there is a quantifier-free $\psi(\bar{v})$ with $T \models \forall \bar{v}\,(\varphi(\bar{v}) \leftrightarrow \psi(\bar{v}))$ if and only if, for all models $\mathcal{A}, \mathcal{B}$ of $T$ with a common substructure $\mathcal{C}$, $\mathcal{A} \models \varphi(\bar{a})$ exactly when $\mathcal{B} \models \varphi(\bar{a})$ for every tuple $\bar{a}$ from $\mathcal{C}$; together with Lemma 3.2 (pp. 22-23), which reduces quantifier elimination to formulas $\exists w\, \theta(\bar{v}, w)$ with $\theta$ quantifier-free.
- The existence and uniqueness of real closures: every ordered field has a real closed ordered algebraic extension, unique up to isomorphism over the field. Marker uses it, for the fraction field of an ordered domain, as an algebraic fact (§3, p. 24, citing Lang 1984, Section XI.2 (not read; unverified)).
- Over a real closed field, every polynomial in one variable is a product of linear factors and irreducible quadratic factors (Marker, §3, p. 24, the same algebraic fact and citation).

## Sources

- D. Marker, "Introduction to Model Theory", in *Model Theory, Algebra, and Geometry* (eds. D. Haskell, A. Pillay and C. Steinhorn), MSRI Publications Vol. 39, Cambridge University Press, 2000, pp. 15-35, <https://library.slmath.org/books/Book39/files/marker.pdf>: §3, Theorem 3.5, pp. 24-25.
- L. van den Dries and C. W. Henson, *Lecture Notes for Mathematics 571, Fall 2016: Model Theory*, University of Illinois at Urbana-Champaign, 2016, <https://www.math.mcgill.ca/atserunyan/Courses/2016F.Math571.MT/Henson--van%20den%20Dries.pdf>: §12, Theorem 12.3, pp. 74-75.
