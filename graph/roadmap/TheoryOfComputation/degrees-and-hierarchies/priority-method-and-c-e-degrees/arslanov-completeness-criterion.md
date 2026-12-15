# Arslanov completeness criterion

A computably enumerable set is Turing complete exactly when it computes a total function without a fixed point in the sense of Kleene's recursion theorem.

**Theorem (Arslanov, 1981).** Fix an acceptable numbering $(\varphi_e)_{e \in \mathbb{N}}$ of the partial computable functions and let $W_e = \operatorname{dom} \varphi_e$; a set $A \subseteq \mathbb{N}$ is c.e. if $A = W_e$ for some $e$, and $\le_T$, $\equiv_T$ denote Turing reducibility and equivalence. A c.e. set $A$ satisfies $K \le_T A$, where $K$ is the halting set, if and only if there is a total function $f : \mathbb{N} \to \mathbb{N}$ with $f \le_T A$ and $W_{f(e)} \ne W_e$ for every $e \in \mathbb{N}$.

## Expansion

The forward direction is direct: from $K$ one computes a function $f$ with $W_{f(e)} = \{0\}$ if $W_e = \emptyset$ and $W_{f(e)} = \emptyset$ otherwise. For the converse, suppose $f = \Phi^A$ is total and fixed-point free, and fix a computable enumeration $(A_s)$ of $A$. Using the recursion theorem with parameters, for each $x$ build an index $e(x)$ whose c.e. set copies $W_{f_s(e(x))}$, where $f_s$ is the stage-$s$ approximation to $\Phi^{A_s}$, at the stage $x$ enters $K$. The modulus of the approximation to $f$ then bounds when $x$ can enter $K$, which gives $K \le_T A$; otherwise some $e(x)$ would be a fixed point of $f$.

The argument combines the recursion theorem with the fact that a c.e. set has a computable approximation whose settling-time function is computable from the set.

Key unstated prerequisites needed before this node is ready for formalization:

- Kleene's recursion theorem with parameters
- Computable approximations of functions computable from a c.e. set and their moduli
- Completeness of the halting set among c.e. sets

## Depends on

- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Proof depends on

- [A quine](../../computability/kleene-s-recursion-theorem/exists-quine.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Halting set](../turing-reducibility/halting-set.md)

## Sources

- M. M. Arslanov, "Some generalizations of a fixed-point theorem", *Izvestiya Vysshikh Uchebnykh Zavedenii. Matematika* 1981, no. 5, 9–16; English translation *Soviet Mathematics (Iz. VUZ)* 25(5) (1981), 1–10 (main theorem).
- C. G. Jockusch Jr., M. Lerman, R. I. Soare and R. M. Solovay, "Recursively enumerable sets modulo iterated jumps and extensions of Arslanov's completeness criterion", *Journal of Symbolic Logic* 54 (1989), 1288–1323, [https://doi.org/10.2307/2274816](https://doi.org/10.2307/2274816) (Arslanov's criterion, restated and generalized).
