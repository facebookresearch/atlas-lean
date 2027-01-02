# Foundation is equivalent to ∈-induction over ZF without Foundation

The *$\in$-induction schema* consists of
the sentences

$$\forall \vec z\,\bigl[\forall x\,\bigl(\forall y\,(y \in x \to \varphi(y, \vec z)) \to \varphi(x, \vec z)\bigr) \to \forall x\,\varphi(x, \vec z)\bigr],$$

one for each formula $\varphi(x, \vec z)$ of the language of set theory, where $\vec z$ lists the free
variables of $\varphi$ other than $x$, $y$ is a variable that does not occur in $\varphi$, and
$\varphi(y, \vec z)$ is the result of replacing the free occurrences of $x$ in $\varphi$ by $y$. Then ZF and the theory obtained from ZF by
replacing Foundation with the $\in$-induction schema derive the same sentences: each axiom of either theory is derivable in the other.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](zf-axioms.md) — the common axioms and Foundation.
- [Membership induction sentence](../zermelo/induction-sentence.md) — a schema instance with parameters.
- [Provability from a set of formulas](../../../Logic/first-order-logic/first-order-natural-deduction/provable.md) — derivability in either theory.

## Proof depends on

- [Pairing](../zermelo/pairing-sentence.md)
- [Transitive closure in ZF without Foundation](transitive-closure-without-foundation.md)
- [Separation](../zermelo/separation-sentence.md)
- [Weakening](../../../Logic/first-order-logic/first-order-natural-deduction/mono.md)
- [Cut](../../../Logic/first-order-logic/first-order-natural-deduction/cut.md)

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Exercise 1.9 (1),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
