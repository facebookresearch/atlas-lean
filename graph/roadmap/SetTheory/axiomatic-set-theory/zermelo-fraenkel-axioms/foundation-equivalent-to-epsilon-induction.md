# Foundation is equivalent to ∈-induction over ZF without Foundation

The *$\in$-induction schema* consists of
the sentences

$$\forall \vec z\,\bigl[\forall x\,\bigl(\forall y\,(y \in x \to \varphi(y, \vec z)) \to \varphi(x, \vec z)\bigr) \to \forall x\,\varphi(x, \vec z)\bigr],$$

one for each formula $\varphi(x, \vec z)$ of the language of set theory, where $\vec z$ lists the free
variables of $\varphi$ other than $x$, $y$ is a variable that does not occur in $\varphi$, and
$\varphi(y, \vec z)$ is the result of replacing the free occurrences of $x$ in $\varphi$ by $y$. Then ZF and the theory obtained from ZF by
replacing Foundation with the $\in$-induction schema derive the same sentences: each axiom of either theory is derivable in the other.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](zf-axioms.md)

## Proof depends on

For the implication from Foundation to induction, specify the set of possible counterexamples in a transitive closure before applying Foundation. The exercise itself gives no proof.

## Expansion

For the implication from Foundation to induction, specify the set of possible counterexamples in a transitive closure before applying Foundation. State the missing prerequisites in the same foundational theory before using this node as a proof task.

## Sources

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Exercise 1.9 (1),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
