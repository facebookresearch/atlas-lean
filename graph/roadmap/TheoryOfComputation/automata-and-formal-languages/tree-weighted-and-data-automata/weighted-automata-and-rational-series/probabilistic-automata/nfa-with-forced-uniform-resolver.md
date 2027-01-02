# Resolvability with threshold one quarter can force the uniform resolver

Let $\mathcal A$ be a binary nondeterministic finite automaton over $\Sigma$ with state set $Q$ and initial state $q_0$, and let $\mathcal U$ be the probabilistic automaton of its [uniform resolver](memoryless-stochastic-resolvers.md).

Let $\mathcal A'$ be the automaton with the states $Q$ and $s,b,b',b_0,b_1,b_2,h_1,h_2,f,z$, with the initial state $s$, with the letters of $\Sigma$ and new letters $t$, $d$, $e_1$, $e_2$ and $t_p$, $c_p$ for $p\in Q$, whose accepting states are those of $\mathcal A$ and $b_0,b_1,b_2,f$, and whose transitions are those of $\mathcal A$ and the following, for all $p\in Q$ and $\sigma\in\Sigma$:

- $s\xrightarrow{t}q_0$, $s\xrightarrow{t}b$, $s\xrightarrow{t_p}p$, $s\xrightarrow{t_p}b_0$ and $p\xrightarrow{c_p}f$;
- $b\xrightarrow{\sigma}b'$, $b'\xrightarrow{\sigma}b'$, $b'\xrightarrow{c_p}f$;
- $b_0\xrightarrow{\sigma}b_1$, $b_1\xrightarrow{\sigma}b_2$, $b_2\xrightarrow{\sigma}b_2$, $b_2\xrightarrow{c_p}f$;
- $b\xrightarrow{d}h_i$, $b_0\xrightarrow{d}h_i$ and $h_i\xrightarrow{e_i}f$ for $i=1,2$;
- a transition to the rejecting sink $z$ for each state and letter for which none is listed.

Then $\mathcal A'$ is $\frac14$-resolvable if and only if $\mathcal U$ accepts every word of $L(\mathcal A)$ with probability at least $\frac12$.

## Depends on

- [Memoryless stochastic resolvers of nondeterministic automata](memoryless-stochastic-resolvers.md)

## Expansion

Compare the automaton with the one in the proof of the cited theorem. The proof reads off, from the words $t_p\sigma c_q$, $t_pde_i$ and $tde_i$, which probabilities a resolver may give to the transitions.

## Sources

- S. Paul, D. Purser, S. Schewe, Q. Tang, P. Totzke and D.-D. Yen, "Resolving Nondeterminism by Chance", in *36th International Conference on Concurrency Theory (CONCUR 2025)*, Leibniz International Proceedings in Informatics (LIPIcs) 348, 2025, paper 32, doi:10.4230/LIPIcs.CONCUR.2025.32; in the numbering of arXiv:2504.10234v2, the proof of Theorem 3.2 (not read; unverified), for the idea of a larger automaton that forces the probabilities of the given one.
- The automaton in this form and the equivalence are derived here.
