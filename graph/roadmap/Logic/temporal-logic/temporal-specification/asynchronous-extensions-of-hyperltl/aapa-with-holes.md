# Alternating asynchronous parity automata with holes

Fix an integer $n\ge 1$ and a finite nonempty alphabet $\Sigma$. An $n$-tape alternating asynchronous parity automaton $A$ with holes has a finite nonempty state set $Q$, partitioned into ordinary states and distinct holes $X_1,\ldots,X_m$, where $m\ge 0$. It has an initial condition $\rho_0$, a priority in $\mathbb N=\{0,1,\ldots\}$ for each ordinary state, and a transition condition $\rho(q,s,d)$ for each ordinary state $q$, letter $s\in\Sigma$, and tape index $1\le d\le n$. The initial and transition conditions are positive Boolean formulas over $Q$, built from state names, conjunction, disjunction, and the constants $\top$ and $\bot$. A subset $U\subseteq Q$ satisfies a condition when it evaluates to true with exactly the states in $U$ assigned true.

For an input in $(\Sigma^n)^\omega$, regard its $n$ coordinates as infinite tapes indexed from zero. Fix a language $B_j\subseteq(\Sigma^n)^\omega$ for each hole $X_j$. A run is a rooted tree whose root has one child for each state in a chosen subset satisfying $\rho_0$; those children start at offset vector $(0,\ldots,0)$. At a node labeled by an ordinary state $q$ and offsets $v\in\mathbb N^n$, choose a tape $d$ and a subset $U$ satisfying $\rho(q,s,d)$, where $s$ is the letter at position $v_d$ on tape $d$. The node has one child for every state in $U$, all at offsets obtained by increasing $v_d$ by one and leaving the other offsets unchanged. Both subset choices may be empty if the corresponding condition permits it; such a choice ends the branch successfully. This convention represents a successful finite branch without an explicit accepting sink. A hole node has no children and does not advance any tape: its test succeeds exactly when the tape suffixes starting at its offsets, grouped position by position into a word, lie in its assigned language.

The run accepts if all hole tests succeed and the least priority occurring infinitely often on each infinite branch is even. No condition requires every tape to advance infinitely often. Write $L(A;B_1,\ldots,B_m)$ for the inputs for which there exists an accepting run.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. O. Gutsfeld, M. Müller-Olm and C. Ohrem, "Automata and Fixpoints for Asynchronous Hyperproperties", Proceedings of the ACM on Programming Languages 5 (POPL), 2021, doi:10.1145/3434319, arXiv:2010.11605v1, Section 3 (AAPA runs), Definition 5.1 and Section 5.1 (holes and sink states), and Appendix A.2 (accepting loops for empty conjunctions).
