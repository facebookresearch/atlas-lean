# Dedekind–Hasse criterion for principal ideal domains

Let $R$ be an integral domain and $f \colon R \to \mathbb{N}$ a function with $f(\alpha) = 0$ exactly when $\alpha = 0$. Suppose that for all nonzero $\alpha, \beta \in R$ such that $\beta$ does not divide $\alpha$ there are $\lambda, \mu \in R$ with $0 < f(\lambda\alpha - \mu\beta) < f(\beta)$. Then every ideal of $R$ is principal, so $R$ is a [principal ideal domain](principal-ideal-ring.md). The source also states the converse: every principal ideal domain has such a function.

The proof follows the proof that a Euclidean domain is a principal ideal domain: in a nonzero ideal $I$ choose $\beta \in I \setminus \{0\}$ with $f(\beta)$ least; if some $\alpha \in I$ were not divisible by $\beta$, the element $\lambda\alpha - \mu\beta$ of $I$ would be nonzero with a smaller value of $f$. An integral domain with a Euclidean function $d \colon R \setminus \{0\} \to \mathbb{N}$ satisfies the hypothesis for $f = d + 1$ on nonzero elements and $f(0) = 0$, with $\lambda = 1$ and $\mu$ the quotient of $\alpha$ by $\beta$, since $\beta \nmid \alpha$ makes the remainder nonzero; the criterion also applies to rings that are not Euclidean. It is an elective topic of the undergraduate route.

## Expansion

Statement prerequisites:

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../Algebra/rings-and-fields/domain.md)
- [Principal ideal ring and principal ideal domain](principal-ideal-ring.md)

Proof prerequisites:

- [Ideal of a ring](../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Sources

- Franz Lemmermeyer, *The Euclidean algorithm in algebraic number fields*, Expo. Math. 13 (1995), 385–416, updated version of 14 February 2004, http://www.fen.bilkent.edu.tr/~franz/publ/survey.pdf, Proposition 2.4, stated for an integral domain $R$ (the setting of its Section 2) and a function $f$ satisfying "(E1)", as an equivalence between being a principal ideal ring and the existence of such a function. The survey defines no condition labelled (E1); its Section 2 numbers the conditions on a Euclidean function (1), (2) and (3), and (E1) is read here as its condition (1), $f(\alpha) = 0$ exactly when $\alpha = 0$. The survey also quantifies over all $\alpha, \beta$ with $\beta \nmid \alpha$; for $\beta = 0$ the inequality $f(\lambda\alpha - \mu\beta) < f(0) = 0$ cannot hold, so the condition is meant for nonzero $\beta$, as stated above.
