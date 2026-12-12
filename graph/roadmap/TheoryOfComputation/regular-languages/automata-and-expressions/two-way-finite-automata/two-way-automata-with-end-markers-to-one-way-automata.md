# Two-way automata with end-markers convert to one-way automata

A nondeterministic two-way finite automaton whose input is framed by end-markers can be converted, in exponential time, into a nondeterministic one-way finite automaton accepting the same language, with $2^{O(n \log n)}$ states for $n$ states of the two-way automaton.

Let $\Sigma$ be a finite alphabet and $\triangleright$, $\triangleleft$ two symbols outside $\Sigma$, the left and right end-markers. A *two-way finite automaton* (2FA) over $\Sigma$ is a tuple $A = (Q, q_0, F, \delta)$ of a finite set $Q$ of states, an initial state $q_0 \in Q$, a set $F \subseteq Q$ of final states and a transition relation $\delta \subseteq Q \times (\Sigma \cup \{\triangleright, \triangleleft\}) \times \{-1, 1\} \times Q$ that contains no transition $(p, \triangleright, -1, q)$ and no transition $(p, \triangleleft, 1, q)$. For a word $w = a_1 \cdots a_n \in \Sigma^*$ put $a_0 = \triangleright$ and $a_{n+1} = \triangleleft$. A *run* of $A$ on $w$ is a sequence $(p_0, i_0), \dots, (p_m, i_m)$ of states and positions $i_j \in \{0, \dots, n+1\}$ with $p_0 = q_0$ and $i_0 = 0$ such that for every $j < m$ there is a direction $d \in \{-1, 1\}$ with $(p_j, a_{i_j}, d, p_{j+1}) \in \delta$ and $i_{j+1} = i_j + d$. The run is *accepting* if $i_m = n + 1$ and $p_m \in F$. The language $L(A)$ is the set of words with an accepting run, and the size of $A$ is $|A| = |Q|$.

A (nondeterministic, one-way) *finite automaton* (FA) over $\Sigma$ is a tuple $B = (Q', q_0', F', \delta')$ with $\delta' \subseteq Q' \times \Sigma \times Q'$; it accepts $a_1 \cdots a_n$ if there are states $q_0', p_1, \dots, p_n$ with $(p_{j-1}, a_j, p_j) \in \delta'$ for $j = 1, \dots, n$ (where $p_0 = q_0'$) and $p_n \in F'$, and its size is $|Q'|$.

Then every 2FA $A$ can be transformed, in exponential time, into an FA $B$ with $L(B) = L(A)$ of size $2^{O(|A| \log |A|)}$.

The convention differs from that of [finite two-way nondeterministic automata accept regular languages](language-is-regular-2.md), where the tape carries no end-markers and a step may also leave the head in place. Here the head reads the two end-markers, every step moves it, and a run is accepting as soon as it ends on the right end-marker in a final state: the run is not required to halt there.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source states this result without proof: "The following result is standard and can be found in textbooks on automata theory (e.g. [32])." (Section 4.1, before Proposition 4.2), where [32] is J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages and Computation*, Addison-Wesley, 1979.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Definition 2.2 (finite automata and their size), Definition 4.1 with the definition of runs after it, and Proposition 4.2.
