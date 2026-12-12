# Computation histories of a fixed Turing machine

The words that have the shape of a halting computation of a fixed Turing machine on a fixed input form a regular language, and one of them whose steps are not all correct carries an error that five neighbouring letters already reveal.

**Definition.** Fix a unary language $U \subseteq \{a\}^*$ that is recursively enumerable but not [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), and a deterministic Turing machine $Z$ accepting $U$ that accepts an input exactly when it halts on it. Let $Q$ be the state set of $Z$, let $\Gamma$ be its worktape alphabet, which contains $a$, let $q_0 \in Q$ be its initial state, and put $\Sigma = Q \cup \Gamma \cup \{\#\}$ for a separator $\#$ outside $Q \cup \Gamma$. Assume, as one may, that $Z$ halts in a single configuration with a single final state $q_f \neq q_0$, that $q_0$ occurs in no configuration after the initial one, and that every halting computation of $Z$ runs through an even number of configurations. A configuration of $Z$ is written in the usual way as an instantaneous description, a word over $Q \cup \Gamma$ that records the worktape, the state and the position of the head, and $w^R$ denotes the reversal of a word $w$.

Fix $d \ge 0$, and write the configurations of a computation alternately forwards and backwards:

- $T$ is the set of words $ID_1 \# ID_2^R \# \cdots \# ID_{k-1} \# ID_k^R$ over $\Sigma$ with $k \ge 2$ even, where $ID_1 = q_0 a^d$ is the initial configuration of $Z$ on $a^d$, $ID_k$ is the halting configuration of $Z$, and $ID_2, \ldots, ID_{k-1}$ are configurations of $Z$ whose state is neither $q_0$ nor $q_f$;
- $L_{na}$ is the set of words of $T$ for which there is an $i$ with $1 \le i < k$ such that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step;
- for $p \ge 1$, $L_{na}(p)$ is the set of words $w \in T$ whose $p$-th letter lies in the block carrying some $ID_i$, at the position $j$ of $ID_i$, and for which those of the letters at the positions $j-2, j-1, j, j+1, j+2$ of $ID_i$ and of $ID_{i+1}$ that exist, together with the states of $ID_i$ and of $ID_{i+1}$ and the letter following each of the two states, already imply that $ID_{i+1}$ is not the configuration $Z$ reaches from $ID_i$ in one step.

The language $T$ is regular, so a deterministic finite automaton accepts it. The initial state $q_0$ occurs in a word of $T$ only as its first letter, and the final state $q_f$ only in its last configuration, since a configuration carries exactly one state. Finally $\bigcup_{p \ge 1} L_{na}(p) = L_{na}$: the state of $ID_i$ and the letter it scans determine the transition $Z$ applies, hence the successor configuration and whether it is one letter longer or shorter, so a step that is wrong is wrong already in a window of five letters around some position.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The halting problem for single-tape machines is undecidable](../../../computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: the machine $Z$, the input $a^d$, the alphabet $\Sigma$ and the languages $T$, $L_{na}$ and $L_{na}(p)$, in the paragraphs of Section 3 that precede Lemma 1, with the regularity of $T$ and the identity $\bigcup_{p \ge 1} L_{na}(p) = L_{na}$ stated there. The states of the configurations $ID_2, \ldots, ID_{k-1}$ are restricted here so that $T$ has the property the source's proof of Proposition 8 uses, that the initial and the final state occur in a word of $T$ only in its first and its last configuration; the source's own wording there allows any configuration in the middle.
- J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979, the chapter on Turing machines (instantaneous descriptions), the reference the source gives for them.
