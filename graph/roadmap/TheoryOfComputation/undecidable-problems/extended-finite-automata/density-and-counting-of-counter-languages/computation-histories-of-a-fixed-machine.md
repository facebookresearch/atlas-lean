# Computation histories of a fixed Turing machine

A fixed Turing machine and a fixed input determine the words that have the shape of a halting computation, those among them whose steps are not all correct, and, for each position of a word, those whose fault shows at that position.

**Definition.** Fix a deterministic Turing machine $Z$ that accepts an input exactly when it halts on it. Let $Q$ be the state set of $Z$, let $\Gamma$ be its worktape alphabet and $a \in \Gamma$ a letter of it, let $q_0 \in Q$ be its initial state, and put $\Sigma = Q \cup \Gamma \cup \{\#\}$ for a separator $\#$ outside $Q \cup \Gamma$. Assume, as one may, that there is a single configuration in which $Z$ halts, with a single final state $q_f \neq q_0$; that $q_0$ occurs in no configuration of a computation of $Z$ after the initial one; and that every halting computation of $Z$ runs through an even number of configurations. A configuration of $Z$ is written in the usual way as an instantaneous description, a word over $Q \cup \Gamma$ that records the worktape, the state and the position of the head, and $w^R$ denotes the reversal of a word $w$.

Fix $d \ge 0$, and write the configurations of a computation alternately forwards and backwards:

- $T$ is the set of words $ID_1 \# ID_2^R \# \cdots \# ID_{k-1} \# ID_k^R$ over $\Sigma$ with $k \ge 2$ even, where $ID_1 = q_0 a^d$ is the initial configuration of $Z$ on $a^d$, $ID_k$ is the halting configuration of $Z$, and $ID_2, \ldots, ID_{k-1}$ are arbitrary configurations of $Z$;
- $L_{na}$ is the set of words of $T$ for which there is an $i$ with $1 \le i < k$ such that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step;
- for $p \ge 1$, $L_{na}(p)$ is the set of words $w \in T$ whose $p$-th letter lies in the block carrying $ID_i$ for some $i$ with $1 \le i < k$, at the $j$-th letter of $ID_i$ itself, counted in $ID_i$ and not in its block, which is written in reverse for even $i$, and for which what stands at the positions $j-2, j-1, j, j+1, j+2$ of $ID_i$ and of $ID_{i+1}$, each of the ten either a letter or the absence of a position there, together with the states of $ID_i$ and of $ID_{i+1}$ and the letter following each of the two states, already implies that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: the machine $Z$ with the assumptions made of it, the input $a^d$, the alphabet $\Sigma$ and the languages $T$, $L_{na}$ and $L_{na}(p)$, in the paragraphs of Section 3 that precede Lemma 1.
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, Chapter 7, Section 7.2 (the Turing machine model, where instantaneous descriptions are defined), the reference the source gives for them.
