# Forcing notions and generic filters

A *forcing notion* (forcing poset) is a triple $(P, \le, 1_P)$ where $\le$ is a reflexive and
transitive relation on $P$ (a preorder) and $1_P \in P$ is a largest element, $p \le 1_P$ for all
$p \in P$. Elements of $P$ are *conditions*; $p$ is *stronger* than $q$ when $p \le q$, and
conditions are *compatible* when they have a common extension, as for partial orders.

- $D \subseteq P$ is *dense* in $P$ if for every $p \in P$ there is $q \in D$ with $q \le p$.
- $G \subseteq P$ is a *filter* on $P$ if $1_P \in G$; $q \in G$ and $q \le p$ imply $p \in G$; and
  any two elements of $G$ have a common extension in $G$.
- Let $M$ be a transitive set with $(P, \le, 1_P) \in M$. A filter $G$ on $P$ is *$M$-generic* if
  $G \cap D \ne \emptyset$ for every $D \in M$ that is dense in $P$.

Genericity refers only to the dense sets that are elements of $M$.

## Depends on

- [Compatible conditions](../proper-forcing-and-the-proper-forcing-axiom/is-compatible.md)
- [Transitive set](../../axiomatic-set-theory/transitive-sets-and-von-neumann-ordinals/transitive-set.md)

## Proof depends on

None for the definition.

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 8, Definitions 42 and 43, and Section 9, Definition 53 (the source calls $1_P$ a maximal
  element; its examples and uses take it to lie above every condition),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 3, Definitions 3.12, 3.14, 3.15 and 3.18,
  <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap3.pdf>.
