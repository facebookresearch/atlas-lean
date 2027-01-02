# Finite-valued logics and weak soundness

A Hilbert-type calculus is weakly sound for a finite-valued logic when each of its theorems is a tautology of the logic, whatever its rules do to formulas that are not tautologies.

**Setting.** Let $L$ be a propositional language, with variables and finitely many connectives, constants included, as for [propositional Hilbert-type calculi](hilbert-type-calculi-and-their-theorems.md).

**Definition.** A **finite-valued logic** $M$ over $L$ consists of a finite non-empty set $V(M)$ of truth values, a set $V^+(M)\subseteq V(M)$ of *designated* values, and a function $\square_M:V(M)^k\to V(M)$ for every $k$-ary connective $\square$ of $L$; for a constant this is an element of $V(M)$. A *valuation* is a function $v$ from variables to $V(M)$, extended to all formulas over $L$ by $v(\square(A_1,\dots,A_k))=\square_M(v(A_1),\dots,v(A_k))$. The set of **tautologies** of $M$ is

$$\mathrm{Taut}(M)=\{A:\ v(A)\in V^+(M)\ \text{for every valuation } v\}.$$

A Hilbert-type calculus $C$ over $L$ is **weakly sound** for $M$ if $\mathrm{Thm}(C)\subseteq\mathrm{Taut}(M)$.

A finite-valued logic is the same as a finite [non-deterministic matrix](non-deterministic-logical-matrices.md) in which every connective is interpreted by singletons, and its tautologies are the theorems of the logic of that matrix.

## Depends on

- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof depends on

None.

## Sources

- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, <https://doi.org/10.1007/978-3-540-78127-1_7>, Definitions 9, 10 and 17 to 19 of arXiv:1908.01200v1 (not read; unverified): finite-valued logics, their tautologies and weak soundness.
- Carlos Caleiro, Pedro Filipe and Sérgio Marcelino, "Equivalence of finite non-deterministic logical matrices is undecidable", *Studia Logica*, 2025, <https://doi.org/10.1007/s11225-025-10212-x>, Section 2.2 of arXiv:2412.14057v1 (not read; unverified): deterministic matrices as non-deterministic matrices with singleton interpretations.
