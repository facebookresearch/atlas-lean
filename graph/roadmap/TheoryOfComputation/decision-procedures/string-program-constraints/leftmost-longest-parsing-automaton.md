# Leftmost-longest parsing automaton

For a regular expression $e_0$ that does not match the empty word, the parsing automaton $\mathcal{A}_{e_0}$ guesses where each leftmost and longest match of $e_0$ starts and ends in its input, tracking the states of the threads of an automaton for $e_0$ started at the earlier positions.

Let $e_0$ be a regular expression over a finite alphabet $\Sigma$ with $\varepsilon \notin L(e_0)$, and let $A_0 = (Q_0, \delta_0, q_{0,0}, F_0)$ be an NFA for $e_0$ without transitions into $q_{0,0}$; then $q_{0,0} \notin F_0$. For $S \subseteq Q_0$ and $a \in \Sigma$ put $\delta_0(S, a) = \{q' \in Q_0 \mid \exists q \in S.\ (q, a, q') \in \delta_0\}$, and for a vector $\rho = S_1 \cdots S_n$ of subsets of $Q_0$ put $\delta_0(\rho, a) = \delta_0(S_1, a) \cdots \delta_0(S_n, a)$. The vector $\mathrm{red}(S_1 \cdots S_n)$ is defined by recursion on $n$:

- $\mathrm{red}(S_1) = S_1$ if $S_1 \neq \emptyset$, and $\mathrm{red}(S_1) = \varepsilon$ (the empty vector) otherwise;
- for $n > 1$, $\mathrm{red}(S_1 \cdots S_n) = \mathrm{red}(S_1 \cdots S_{n-1})$ if $S_n \subseteq \bigcup_{i \in [n-1]} S_i$, and $\mathrm{red}(S_1 \cdots S_{n-1})\,\big(S_n \setminus \bigcup_{i \in [n-1]} S_i\big)$ otherwise.

For instance, $\mathrm{red}(\{q_1, q_2\}\{q_1, q_3\}\{q_2, q_4\}) = \{q_1, q_2\}\{q_3\}\{q_4\}$.

The NFA $\mathcal{A}_{e_0} = (Q_{e_0}, \delta_{e_0}, q_{0,e_0}, F_{e_0})$ over $\Sigma$ has the following components.

- **States** $Q_{e_0}$: the tuples $(\{q_{0,0}\}, \mathrm{left}, S)$ with $S \subseteq Q_0$; the tuples $(\rho\{q_{0,0}\}, \mathrm{left}, S)$ with $\rho = S_1 \cdots S_n$, $n \geq 1$, every $S_i \subseteq Q_0 \setminus \{q_{0,0}\}$, $S_i \cap S_j = \emptyset$ for $i < j$, and $S \subseteq Q_0 \setminus F_0$; and the tuples $(S_1, \mathrm{long}, S)$ with $S_1 \subseteq Q_0$, $S \subseteq Q_0 \setminus F_0$ and $S_1 \not\subseteq S$.
- **Initial state:** $q_{0,e_0} = (\{q_{0,0}\}, \mathrm{left}, \emptyset)$.
- **Final states** $F_{e_0}$: the states of the form $(-, \mathrm{left}, -)$.
- **Transitions** $\delta_{e_0}$. Below, $a \in \Sigma$, $\rho = S_1 \cdots S_n$ with $n \geq 0$ ($n = 0$ means $\rho$ is empty), and $U = \bigcup_{j \in [n]} \delta_0(S_j, a)$.
    1. *Continue left.* If $\big(U \cup \delta_0(\{q_{0,0}\}, a)\big) \cap F_0 = \emptyset$ and $\delta_0(S, a) \cap F_0 = \emptyset$, then $\big((\rho\{q_{0,0}\}, \mathrm{left}, S),\, a,\, (\mathrm{red}(\delta_0(\rho\{q_{0,0}\}, a))\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a))\big) \in \delta_{e_0}$.
    2. *Start long.* If $\delta_0(S, a) \cap F_0 = \emptyset$, $U \cap F_0 = \emptyset$ and $\delta_0(\{q_{0,0}\}, a) \not\subseteq \delta_0(S, a) \cup U$, then $\big((\rho\{q_{0,0}\}, \mathrm{left}, S),\, a,\, (\delta_0(\{q_{0,0}\}, a), \mathrm{long}, \delta_0(S, a) \cup U)\big) \in \delta_{e_0}$.
    3. *Continue long.* From $(S_1, \mathrm{long}, S)$: if $\delta_0(S, a) \cap F_0 = \emptyset$ and $\delta_0(S_1, a) \not\subseteq \delta_0(S, a)$, then $\big((S_1, \mathrm{long}, S),\, a,\, (\delta_0(S_1, a), \mathrm{long}, \delta_0(S, a))\big) \in \delta_{e_0}$.
    4. *End long.* From $(S_1, \mathrm{long}, S)$: if $\delta_0(S_1, a) \cap F_0 \neq \emptyset$ and $\delta_0(S, a) \cap F_0 = \emptyset$, then $\big((S_1, \mathrm{long}, S),\, a,\, (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup \delta_0(S_1, a))\big) \in \delta_{e_0}$.
    5. *The letter matches $e_0$.* If $U \cap F_0 = \emptyset$, $\delta_0(\{q_{0,0}\}, a) \cap F_0 \neq \emptyset$ and $\delta_0(S, a) \cap F_0 = \emptyset$, then $\big((\rho\{q_{0,0}\}, \mathrm{left}, S),\, a,\, (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup U \cup \delta_0(\{q_{0,0}\}, a))\big) \in \delta_{e_0}$.

Let $Q_{\mathrm{left}}$ and $Q_{\mathrm{long}}$ be the sets of states of $\mathcal{A}_{e_0}$ of the forms $(-, \mathrm{left}, -)$ and $(-, \mathrm{long}, -)$ respectively.

In a "left" state the first component records the sets of states of the threads of $A_0$ started at the earlier positions, and the last component the states that must never reach $F_0$; a "long" state follows the single thread started at the first position of the match.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "Then there exists a unique accepting run r of $\mathcal{A}_{e_0}$ on v such that the state sequence in r is of the form $(\{q_{0,0}\}, \mathrm{left}, \emptyset)\, r_1\, (\{q_{0,0}\}, \mathrm{left}, -)\, r_2 \cdots r_l\, (\{q_{0,0}\}, \mathrm{left}, -)\, r_{l+1}$, where for each $j \in [l]$, $r_j \in \mathcal{L}((Q_{\mathrm{left}})^* \circ (Q_{\mathrm{long}})^*)$, and $r_{l+1} \in \mathcal{L}((Q_{\mathrm{left}})^*)$", for $v = v_1 u_1 v_2 u_2 \cdots v_l u_l v_{l+1}$ such that $u_j$ is the leftmost and longest matching of $e_0$ in $(v_1 u_1 \cdots v_{j-1} u_{j-1})^{-1} v$ for each $j \in [l]$ and $v_{l+1} \notin \Sigma^* e_0 \Sigma^*$ (Section 8, p. 3:23). "Since in the first component $\rho q_{0,0}$ of each state of $\mathcal{A}_{e_0}$, no states from $\mathcal{A}_0$ occur more than once, it is not hard to see that $|\mathcal{A}_{e_0}|$ is $2^{O(p(|\mathcal{A}_0|))}$ for some polynomial p." (Section 8, p. 3:23). "The case that ε ∈ L(e0) can be dealt with in a slightly more technical albeit similar way." (Section 8, p. 3:20); the source gives no construction for it. The source states these claims without proof.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 8 (pp. 3:20–3:23), the definition of $\mathrm{red}$ and of $\mathcal{A}_{e_0}$ with its five kinds of transitions, and Example F.1 in Appendix F.
