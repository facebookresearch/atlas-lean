# Parikh images of finite automata are existential Presburger definable

From a nondeterministic finite automaton one can compute an existential Presburger formula whose solutions are exactly the Parikh vectors of the words that the automaton accepts.

Let $T$ be a finite alphabet. A *nondeterministic finite automaton* $A$ over $T$ has a finite set of states, a finite set of transitions $(p, a, q)$, each with states $p$, $q$ and a letter $a \in T$, and sets of initial and of accepting states. It accepts a word $a_1 \cdots a_k$, $k \ge 0$, if there are transitions $(q_0, a_1, q_1), (q_1, a_2, q_2), \dots, (q_{k-1}, a_k, q_k)$ with $q_0$ initial and $q_k$ accepting; $L(A)$ is the set of words it accepts. An *existential Presburger formula* is a formula $\exists y_1 \cdots \exists y_m\, \psi$, $m \ge 0$, in which $\psi$ is built with $\wedge$, $\vee$ and $\neg$ from equations $t_1 = t_2$ and inequalities $t_1 \le t_2$ between terms formed from $0$, $1$ and variables with $+$; all variables range over $\mathbb{N}$.

There is an algorithm that, given $A$, computes an existential Presburger formula $\varphi_A$ whose free variables are $x_a$, one for each letter $a \in T$, such that for every $v \in \mathbb{N}^T$, $\varphi_A$ holds when each $x_a$ takes the value $v_a$ if and only if $v$ belongs to the [Parikh image](parikh-image.md) of $L(A)$: some word that $A$ accepts has exactly $v_a$ occurrences of each letter $a$.

## Depends on

- [Parikh image of a language](parikh-image.md)

## Proof depends on

None.

## Expansion

The source proves this as its Theorem 1, with a sketch of the proof. An accepting run of $A$ on a word gives a *flow* on the transitions of $A$, the number of times the run takes each transition. The formula has an existentially quantified variable $y_\tau$ for the flow of each transition $\tau$ and checks two properties: the flow is locally consistent, the flow into each state other than the first and last state of the run equaling the flow out of it; and the states with nonzero flow induce a connected subgraph, which the formula checks by guessing, for each state, its distance from the first state along transitions with nonzero flow. The letter counts are then $x_a = \sum_{\tau = (p, a, q)} y_\tau$, the sum of the flows of the transitions labelled $a$: the free variables count letters of $T$, while the quantified variables count transitions and distances. Verma, Seidl and Schwentick prove the corresponding result for context-free grammars, with a full proof (Theorem 4), by combining Esparza's characterization of the numbers of occurrences of transitions in the runs of communication-free Petri nets (their Theorem 3) with the technique of the source: their formula has one balance equation for each nonterminal and expresses connectivity through guessed distances.

## Remarks

The source's claims beyond the statement above. Seidl, Schwentick, Muscholl and Habermehl (Theorem 1, Section 3): "For any NFA $A$, an existential Presburger formula $\varphi_A$ for the Parikh image of the language $L(A)$ of $A$ can be constructed in time $O(|A|)$." There, the size $|A|$ of $A$ "equals the number of states plus the number of transitions".

## Sources

- H. Seidl, T. Schwentick, A. Muscholl and P. Habermehl, "Counting in trees for free", Automata, Languages and Programming (ICALP 2004), Lecture Notes in Computer Science 3142, Springer, 2004, pp. 1136–1149, doi:[10.1007/978-3-540-27836-8_94](https://doi.org/10.1007/978-3-540-27836-8_94), read in the authors' copy <http://www2.in.tum.de/bib/files/Seidl04Counting.pdf>: Section 2 (Parikh images) and Section 3 (Theorem 1 and the sketch of its proof).
- K. N. Verma, H. Seidl and T. Schwentick, "On the complexity of equational Horn clauses", Automated Deduction – CADE-20, Lecture Notes in Computer Science, Springer, 2005, pp. 337–352, doi:[10.1007/11532231_25](https://doi.org/10.1007/11532231_25), read in the authors' copy <http://www2.in.tum.de/bib/files/Verma05Complexity.pdf>: Section 3 (existential Presburger formulas; Theorem 3, quoted from Esparza; Theorem 4 and its proof).
