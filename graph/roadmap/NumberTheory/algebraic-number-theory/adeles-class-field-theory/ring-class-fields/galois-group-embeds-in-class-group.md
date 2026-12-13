# The Galois group of a ring class field embeds in the class group

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $\mathcal{O}$ an order in $K$ with class group $C(\mathcal{O})$, and $L$ the [ring class field](ring-class-field.md) of $\mathcal{O}$, the splitting field over $K$ of the [class equation](class-equation-integer-coefficients.md) of $\mathcal{O}$. For every $\sigma \in \mathrm{Gal}(L/K)$ there is a unique class $\alpha_\sigma \in C(\mathcal{O})$ with

$$\sigma\bigl(j(\mathfrak{b})\bigr) = \alpha_\sigma \cdot j(\mathfrak{b}) \qquad \text{for every proper fractional } \mathcal{O}\text{-ideal } \mathfrak{b},$$

where $\cdot$ is the [action of the class group on these $j$-invariants](class-group-action-on-cm-j-invariants.md), and the map $\Psi \colon \mathrm{Gal}(L/K) \to C(\mathcal{O})$, $\sigma \mapsto \alpha_\sigma$, is an injective group homomorphism.

## Depends on

- [Ring class field of an imaginary quadratic order](ring-class-field.md)
- [Integer coefficients of the class equation of an imaginary quadratic order](class-equation-integer-coefficients.md)
- [The class group acts on the j-invariants of proper ideals](class-group-action-on-cm-j-invariants.md)

## Proof depends on

- [Galois conjugates of the j-invariants of proper ideals](galois-permutes-j-invariants-of-proper-ideals.md), for $\sigma$ mapping the set of values $j(\mathfrak{b})$ into itself
- [Galois conjugation commutes with the action of proper ideals](galois-conjugate-of-ideal-action.md), for the compatibility of $\sigma$ with the action
- [The j-invariant determines the class of a proper ideal](proper-ideal-class-of-j-invariant.md)

## Proof sketch

Fix $\mathfrak{b}$. By the Galois-conjugates lemma $\sigma(j(\mathfrak{b}))$ is again a value $j(\mathfrak{b}')$, and by transitivity of the action there is a unique class $\alpha$ with $\sigma(j(\mathfrak{b})) = \alpha \cdot j(\mathfrak{b})$. For another ideal, write $j(\mathfrak{b}'') = \beta \cdot j(\mathfrak{b})$; the compatibility $(\mathfrak{c}E)^\sigma \cong \mathfrak{c}E^\sigma$, together with $C(\mathcal{O})$ being abelian, gives $\sigma(\beta \cdot j(\mathfrak{b})) = \beta \cdot \sigma(j(\mathfrak{b})) = \alpha\beta \cdot j(\mathfrak{b}) = \alpha \cdot j(\mathfrak{b}'')$, so $\alpha = \alpha_\sigma$ does not depend on $\mathfrak{b}$. The same computation gives $\alpha_{\sigma\tau} = \alpha_\sigma\alpha_\tau$. If $\alpha_\sigma$ is trivial, $\sigma$ fixes every root of the class equation and so is the identity on $L$.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT OpenCourseWare, Fall 2025, [Lecture 20](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec20.pdf), Theorem 20.14 and the discussion before it, including equation (2) (p. 7).
