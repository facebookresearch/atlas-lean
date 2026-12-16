# Theoremhood in a propositional calculus reduces to weak soundness for a finite-valued logic

A *propositional Hilbert-type calculus* $C$ over a propositional language (variables and finitely many connectives, possibly $0$-ary) has finitely many axioms and finitely many rules $A_1, \ldots, A_n / B$, and its theorems are the formulas derivable from substitution instances of axioms by substitution instances of rules; write $C \vdash A$. An *$m$-valued logic* $M$ is a finite deterministic [logical matrix](non-deterministic-logical-matrices.md): a set of $m$ truth values, a set of designated values and a truth function for each connective; $\mathrm{Taut}(M)$ is the set of formulas that take a designated value under every valuation, and $C$ is *weakly sound* for $M$ if every theorem of $C$ lies in $\mathrm{Taut}(M)$. Let $C$ be a calculus, $F$ a formula with variables $X_1, \ldots, X_k$, and $c, c_1, \ldots, c_k$ new $0$-ary connectives not occurring in $C$, with $\sigma$ the substitution $X_i \mapsto c_i$. Let $C'$ be $C$ with the additional rule $F\sigma / c$, and let $M$ be an $m$-valued logic with $m \ge 2$ over the extended language that gives $c$ a non-designated value and interprets every other connective as a constant function with a designated value. Then $C'$ is weakly sound for $M$ if and only if $C \nvdash F$.

## Depends on

- [Non-deterministic logical matrices and their decision problems](non-deterministic-logical-matrices.md)

## Proof depends on

None.

## Expansion

- Prove that $C \vdash F$ if and only if $C \vdash F\sigma$ (stated without proof in Baaz and Zach, 2008, proof of Proposition 20).
- Prove that $C' \vdash c$ if and only if $C' \vdash F\sigma$ (stated without proof in Baaz and Zach, 2008, proof of Proposition 20).
- Prove that $C' \vdash F\sigma$ if and only if $C \vdash F$ (stated without proof in Baaz and Zach, 2008, proof of Proposition 20).

## Sources

- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, doi:10.1007/978-3-540-78127-1_7; read as arXiv:1908.01200v1, <https://arxiv.org/abs/1908.01200v1>: Definitions 4, 9, 10 and 17, and the proof of Proposition 20.
