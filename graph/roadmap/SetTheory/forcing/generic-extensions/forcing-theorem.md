# The forcing theorem

Let $M$ be a countable transitive model of ZFC and $(P, \le, 1_P) \in M$ a forcing notion. For a
formula $\varphi(v_0, \dots, v_{n-1})$ of the language of set theory, names
$\dot x_0, \dots, \dot x_{n-1} \in M$ and $p \in P$, say that $p$ *forces*
$\varphi(\dot x_0, \dots, \dot x_{n-1})$, written $p \Vdash \varphi(\dot x_0, \dots, \dot x_{n-1})$,
if $\varphi^{M[G]}(\dot x_0^G, \dots, \dot x_{n-1}^G)$ holds for every $M$-generic filter $G$ on $P$
with $p \in G$. Then for every formula $\varphi(v_0, \dots, v_{n-1})$:

1. (Definability) the relation $p \Vdash \varphi(\dot x_0, \dots, \dot x_{n-1})$, for $p \in P$ and
   $\dot x_0, \dots, \dot x_{n-1} \in M$, is definable over $M$: there is a formula
   $\psi_\varphi$ such that for all such $p, \dot x_i$,
   $p \Vdash \varphi(\dot x_0, \dots, \dot x_{n-1}) \iff \psi_\varphi^M(p, \dot x_0, \dots, \dot x_{n-1}, P, \le, 1_P)$;
2. (Truth) if $G$ is $M$-generic on $P$ and $\varphi^{M[G]}(\dot x_0^G, \dots, \dot x_{n-1}^G)$, then
   some $p \in G$ forces $\varphi(\dot x_0, \dots, \dot x_{n-1})$.

Together with the definition of $\Vdash$, the truth part says that a statement holds in $M[G]$ if
and only if it is forced by some condition in $G$.

## Depends on

- [Forcing notions and generic filters](generic-filter.md)
- [Valuation of forcing names and the generic extension](valuation-of-forcing-names.md)

## Proof depends on

- [Rasiowa–Sikorski lemma](../../../Order/lattices-boolean-algebras/ideals-galois-connections-and-modular-lattices/rasiowa-sikorski-lemma.md)

## Sources

- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 9, Definition 55, Lemma 56, Definition 57 and Lemma 58, and Section 10, Lemmas 59 and 60
  and Theorem 61 (the forcing theorem),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
