# Unitary finite-dimensional representation

Let $G$ be a group. A *unitary finite-dimensional representation* of $G$ is a representation
$\rho \colon G \to GL(V)$ of $G$ on a finite-dimensional complex vector space $V$ together with a
positive definite Hermitian form $(\cdot, \cdot)$ on $V$, linear in the first argument and
antilinear in the second, that is invariant under $G$:

$$(\rho(g) v, \rho(g) w) = (v, w) \quad \text{for all } g \in G \text{ and } v, w \in V,$$

so that every $\rho(g)$ is a unitary operator for this form. Such a form is a *unitary structure*
on the representation $V$.

Here the form is Hermitian if $(w, v) = \overline{(v, w)}$ for all $v, w \in V$, and positive
definite if $(v, v)$ is a positive real number for every $v \ne 0$ in $V$. The space $V$ may be
zero, and $G$ may be infinite.

## Sources

- E. Kowalski, [*Representation theory*](https://people.math.ethz.ch/~kowalski/representation-theory.pdf), version of 17 February 2017, §1.3(14), p. 8 (positive definite Hermitian forms, linear in the first variable); Definition 3.4.1 and Remark 3.4.2(1), p. 112 (unitary and unitarizable representations, with the discrete topology for an abstract group).
- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, Definition 3.10 and footnote, p. 38; Theorem 3.11, p. 39. (not read; unverified)
