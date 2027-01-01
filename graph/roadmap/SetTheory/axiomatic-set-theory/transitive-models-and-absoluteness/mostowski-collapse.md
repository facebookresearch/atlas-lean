# Mostowski collapse of an extensional set

Work in ZF. Let $N$ be a set on which $\in$ is extensional, that is, $(\mathrm{Extensionality})^N$
holds: for all $x, y \in N$, if $x \cap N = y \cap N$ then $x = y$. Then there are a transitive set
$\bar N$ and a bijection $\pi\colon N \to \bar N$ that is an $\in$-isomorphism,
$x \in y \leftrightarrow \pi(x) \in \pi(y)$ for all $x, y \in N$. Moreover $\bar N$ and $\pi$ are
uniquely determined by $N$, and $\pi$ is given by the $\in$-recursion
$\pi(y) = \{\pi(x) : x \in y \cap N\}$. The pair $(\bar N, \pi)$ is the *Mostowski collapse* of $N$.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)
- [Relativization and transitive models of set theory](relativization-and-transitive-models.md)
- [Transitive set](../transitive-sets-and-von-neumann-ordinals/transitive-set.md)
- [Bijective function](../../sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Membership recursion on a set in ZF](membership-recursion.md)
- [Foundation is equivalent to ∈-induction over ZF without Foundation](../zermelo-fraenkel-axioms/foundation-equivalent-to-epsilon-induction.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 7, Theorem 37,
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, Definition 2.38 and Lemma 2.39,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
