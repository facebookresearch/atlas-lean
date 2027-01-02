# Relativization and transitive models of set theory

Let $W$ be a class given by a formula $W(x)$ of set theory (possibly with set parameters), or a set.
For a set $W$, read $W(x)$ as $x \in W$. The language has equality and membership. Choose variable
names so that the parameters of $W$ are not captured by a binder of the formula being relativized.

The *relativization* $\varphi^W$ leaves atomic formulas unchanged and commutes with negation and
disjunction. It replaces $\exists v\,\psi$ by $\exists v\,(W(v) \land \psi^W)$, or equivalently
bounds a universal quantifier by writing $\forall v\,(W(v) \to \psi^W)$ in place of
$\forall v\,\psi$.

Write $W \models \varphi$ when $\varphi^W$ holds in the ambient membership structure, at the given
assignment if $\varphi$ has free variables. When that assignment takes values in $W$, this is truth
in $(W, \in)$. For a family $\Phi$ of formulas, $W \models \Phi$ means that each member holds at the
given assignment. When $\Phi$ is infinite, as for the theory ZF, this is a schema in the
metatheory, not a single sentence of set theory.

A set or class $W$ is *transitive* if every member of a member of $W$ is itself a member of $W$.
A *transitive model* of a theory $T$ is a nonempty transitive $W$ with $W \models T$. The theory
$T$ is a set of sentences, so no assignment of free variables is needed.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 2, Definition 1 (relativization) and the discussion after it,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 1, Definition 1.32 (transitive model),
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap1.pdf>.
