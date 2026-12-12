# Conjecture holds

Resolved true: Erdos-Komornik proved x\_\{n+1\}-x_n tends to 0 for every 1< q< sqrt(q_1), about
1.175. The Lean target, exists eps>0 such that for all q in (1,1+eps) every strictly increasing
enumeration x of the subset sums of q^i has gaps tending to 0, holds with eps about 0.175. The
enumeration x_1=0< x_2<... is the source's ordering. If no such x existed the Lean statement
would be vacuous, but it does exist. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Erdos Problems #1096,
https://www.erdosproblems.com/1096; formal-conjectures ErdosProblems/1096.lean,
https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1096.lean.
Moved from `OpenConjectures/NumberTheory/ErdosProblem1096`.
