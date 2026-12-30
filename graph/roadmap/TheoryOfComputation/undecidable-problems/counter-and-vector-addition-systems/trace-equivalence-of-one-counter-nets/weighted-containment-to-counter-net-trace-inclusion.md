# Weighted-automaton containment reduces to one-counter net trace inclusion

Given weighted finite automata $A$ and $B$ over the same finite alphabet $\Sigma$ with natural-number transition rewards, one can effectively construct one-counter nets $M_A$ and $M_B$ over a common finite action alphabet, with designated control states $q_A$ and $q_B$, such that

$$
L(A)\subseteq L(B) \quad\Longleftrightarrow\quad T_{M_A}(q_A,0)\subseteq T_{M_B}(q_B,0).
$$

Here the left side compares maximum run rewards on every word, and the right side compares finite path labels from the indicated zero-counter configurations.

## Proof

Choose distinct fresh actions $h,d\notin\Sigma$. Let $R$ be the largest transition reward in either automaton, taking $R=0$ if both tables are empty. Encode each letter $a\in\Sigma$ as the block $ah^R$, where $h^R$ consists of $R$ repetitions of $h$. Write $E(w)$ for the concatenation of the blocks of a word $w\in\Sigma^*$, including the empty encoding for the empty word.

In each net, keep the automaton's original states and its initial state. Replace each transition reading $a$ and earning $r$ by a path labeled $ah^R$ from its source to its destination. Give the $a$-step update zero, the first $r$ padding steps update $+1$, and the remaining padding steps update zero. Intermediate states are private to the path and have no other outgoing transitions. From each original state add a $d$-step of update $-1$ to a fresh state whose only outgoing transition is a $d$-loop of update $-1$. This gives a finite net with only unit updates.

For either automaton $C\in\{A,B\}$ let $q_C$ denote its initial state, also used as the starting control state of its net $M_C$. From $(q_C,0)$, paths labeled $E(w)$ correspond to runs on $w$ and finish in original states with the run reward in the counter. Consequently, for every $k\in\mathbb{N}$, the word $E(w)d^k$ is a trace, where $d^k$ is $k$ repetitions of $d$, exactly when $L(C,w)\ge k$. This includes $k=0$, which tests whether any run exists.

If trace inclusion holds and $A$ has a run on $w$, take $k=L(A,w)$ to get $L(B,w)\ge L(A,w)$. When $A$ has no run, the value inequality holds by the bottom-value convention. Conversely, suppose containment holds. Every trace of the form $E(w)d^k$ from $M_A$ is then a trace from $M_B$. All other traces from $M_A$ stop in an unfinished block: they have the form $E(w)ah^j$ with $a\in\Sigma$ and $0\le j<R$. The selected transition path can finish its block because its updates are nonnegative. Thus $A$ has a run on $wa$, and containment guarantees that $B$ also has a run on $wa$. The unfinished trace is a prefix of $E(wa)$, so it is a trace of $M_B$ as well.

## Depends on

- [Containment of weighted finite automata](weighted-automaton-containment.md)
- [Traces of one-counter net processes](one-counter-net-process-traces.md)

## Remarks

The shared padding makes explicit how to realize the reward accumulator using the unit updates in Definition 1. The padding action is visible, and the proof checks traces that stop in the middle of a block. The locators refer to the 2014 extended arXiv preprint of the LICS paper.

## Sources

- P. Hofman, R. Mayr and P. Totzke, *Decidability of Weak Simulation on One-counter Nets*, LICS 2013, https://doi.org/10.1109/LICS.2013.26; [extended version (2014)](https://arxiv.org/html/1304.4104v2), §2, Definition 1, and §7, Definition 19 and the proof of Theorem 20.
