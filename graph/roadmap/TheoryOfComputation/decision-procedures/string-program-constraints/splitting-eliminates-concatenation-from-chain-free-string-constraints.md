# Splitting eliminates concatenation from chain-free string constraints

Every chain-free string formula can be transformed, by an algorithm, into an equisatisfiable formula that is both chain-free and concatenation-free.

Use the string formulas, splitting graphs and chain-free formulas of [chain-free string constraints](chain-free-string-constraints.md). A formula is *concatenation-free* if both arguments of each of its relational constraints are single variables. There is an algorithm that, given a chain-free formula $\Psi$ over a finite alphabet $\Sigma$, with its automata and transducers written out, computes a formula $\Psi'$ over $\Sigma$ that is chain-free and concatenation-free and is satisfiable if and only if $\Psi$ is.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Expansion

The source computes $\Psi'$ with its splitting algorithm (Theorem 2), which works on the clauses of the disjunctive normal form.

- *Split.* Let $\varphi = R(x \circ t, y \circ t')$ be a relational constraint, with $x$ and $y$ variables and $t$, $t'$ terms, not both empty. Its *left split* is a disjunction $\Phi_L = \bigvee_i \big(R_i(x_1, y) \wedge R'_i(x_2 \circ t, t')\big)$, in which $x$ is replaced by $x_1 \circ x_2$ in $t$ and $t'$, and its *right split* is a disjunction $\Phi_R = \bigvee_j \big(S_j(x, y_1) \wedge S'_j(t, y_2 \circ t')\big)$, in which $y$ is replaced by $y_1 \circ y_2$; here $x_1, x_2, y_1, y_2$ are fresh variables, and an assignment satisfies $\varphi$ exactly when it extends to one satisfying $(\Phi_L \wedge x = x_1 \circ x_2) \vee (\Phi_R \wedge y = y_1 \circ y_2)$. The left split is left out when $t' = \varepsilon$, and the right split when $t = \varepsilon$. For an equation the left split is $x_1 = y \wedge x_2 \circ t = t'$. For a transducer $T$ with set of states $Q$ it is $\bigvee_{q \in Q} \big(T_q(x_1, y) \wedge {}_qT(x_2 \circ t, t')\big)$, where $T_q$ and ${}_qT$ are $T$ with its set of final, respectively initial, states replaced by $\{q\}$. Right splits are symmetric.
- *Splitting step.* A clause $\varphi \wedge \Psi_0$, with $\varphi$ as above, is replaced by the clauses of the disjunctive normal form of

    $$(\Phi_L \wedge \Psi_0[x/x_1 \circ x_2] \wedge |x| = |x_1| + |x_2|) \vee (\Phi_R \wedge \Psi_0[y/y_1 \circ y_2] \wedge |y| = |y_1| + |y_2|),$$

    without the disjunct of a split that is left out.
- *Regimen.* In a first phase, a step applies only to a *root constraint* of a part of the clause that the algorithm keeps, its *reminder*: a constraint of the reminder one of whose sides consists of positions without incoming edges in the splitting graph of the reminder. In a second phase, steps apply in any order until every relational constraint is concatenation-free.

Every step keeps satisfiability. A step creates at most as many clauses as its split has disjuncts: at most twice the number of states of the transducer, one disjunct for each state in each of the left and right splits, or two for an equation. So the clauses form a finitely branching tree, which is finite once each of its branches is (König's lemma). The extended report proves that splitting steps preserve chain-freeness (Lemma 3), that the first phase terminates, by a lexicographic measure on the reminders (Lemmas 4 and 5), and that the second phase terminates (Lemmas 6–8), by a lexicographic measure on the lengths of the inner sides of the constraints, grouped by the step of the first phase at which they or their ancestors left the reminder; the conference version gives an overview of this proof. The two versions describe the reminder differently. In the conference version it is a subgraph of the splitting graph that starts as the whole graph and keeps, after each step, only the successors of its constraints that are not concatenation-free, and the first phase ends when every reminder is empty. In the extended report it starts as the clause without its concatenation-free root constraints, loses, after each step, the constraints that are not successors of the reminder and the concatenation-free root constraints, and the first phase ends when every reminder is concatenation-free.

## Remarks

The source's claims beyond the statement above. Abdulla, Atig, Diep, Holík and Janků (Theorem 2, Section 6 of the conference version; Theorem 2, Section 6.2 of the extended report): "When run on a chain-free formula, the splitting algorithm terminates with an equisatisfiable chain and concatenation-free formula."

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, "Chain-free string constraints", Automated Technology for Verification and Analysis (ATVA 2019), Lecture Notes in Computer Science 11781, Springer, 2019, pp. 277–293, doi:[10.1007/978-3-030-31784-3_16](https://doi.org/10.1007/978-3-030-31784-3_16): Section 3 (concatenation-free formulae) and Section 6 (splits, the splitting algorithm, Theorem 2 and the overview of its proof); extended technical report arXiv:2307.03970v1 (author list there run together as "Mohamed Faouzi Atig Bui Phi Diep"), <https://arxiv.org/abs/2307.03970v1>: Section 3 (concatenation-free formulae), Section 6 (splits, the splitting algorithm and Theorem 2) and Section 7 (the proof of Theorem 2, Lemmas 3–8).
