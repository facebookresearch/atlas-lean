# Empty-input nonhalting reduces to n + 1 multi-tape running time

A one-tape machine can be transformed into a multi-tape machine whose $n+1$ running-time bound detects whether the original machine runs forever on the empty input.

**Lemma.** Fix $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ with $T(n) \ge n+1$ for every $n \in \mathbb{N}$. There is an algorithm that, from a deterministic one-tape Turing machine $H$, constructs a deterministic multi-tape Turing machine $\widetilde H$ such that

$$
H(\varepsilon)=\infty
\quad\Longleftrightarrow\quad
\widetilde H\text{ runs in time }n+1
\quad\Longleftrightarrow\quad
\widetilde H\text{ runs in time }T(n)
\quad\Longleftrightarrow\quad
\widetilde H\text{ halts on every input}.
$$

Both running-time clauses quantify over every input word $w$: the first bounds the run by $|w|+1$ transitions and the second by $T(|w|)$ transitions. The one-tape machine has one two-way-infinite read-write tape carrying its input. The constructed multi-tape machine has a read-only input tape and finitely many two-way-infinite work tapes, as in the source's deterministic machine model.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Expansion

Break the construction down inside the source's machine model, with no simulation overhead hidden in a change of models. On an input word $w$, the constructed machine uses the read-only input tape as a clock for exactly $|w|+1$ transitions while simulating exactly one transition of $H$ on $\varepsilon$ per transition of its own. If the simulated machine has not halted, the constructed machine halts after that exact budget; if the simulated machine halts first, the constructed machine branches to an infinite loop. Add pages for this transition-for-transition clocked simulator and for the correctness of the looping branch. Together they must prove all three equivalences, including failure of every finite bound on sufficiently long inputs when $H$ halts.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.2 and its proof.
