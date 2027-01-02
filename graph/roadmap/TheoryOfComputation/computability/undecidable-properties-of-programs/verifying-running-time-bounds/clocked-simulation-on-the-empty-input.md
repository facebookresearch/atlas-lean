# Clocked simulation of a one-tape machine on the empty input

The *clocked simulation* of a deterministic one-tape Turing machine $H$ is a deterministic multi-tape machine $\tilde{H}$ that runs $H$ on the empty input on its work tape and uses its own input only to count steps.

Both machines are in the model of [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md). Let $\Sigma$ be the nonempty input alphabet of $H$, $\Gamma \supseteq \Sigma$ its tape alphabet, $\sqcup \in \Gamma \setminus \Sigma$ the blank, $Q$ the finite set of its states other than the accepting state $\mathrm{acc}$ and the rejecting state $\mathrm{rej}$, $q_0 \in Q$ its initial state, and

$$
\delta : Q \times \Gamma \to \Gamma \times \{\mathrm{L}, \mathrm{R}\} \times (Q \cup \{\mathrm{acc}, \mathrm{rej}\})
$$

its transition function: if $\delta(q, s) = (s', D, p)$, then in the state $q$ on a cell that holds $s$ the machine writes $s'$, moves its head one cell in the direction $D$ and enters the state $p$.

**Definition.** The machine $\tilde{H}$ has the input alphabet $\Sigma$, the tape alphabet $\Gamma$ and the blank $\sqcup$ of $H$, one work tape, the halting states $\mathrm{acc}$ and $\mathrm{rej}$, the non-halting states $Q \cup \{\infty\}$ with a new state $\infty$, and the initial state $q_0$. Its step depends on its state, on the symbol $a \in \Gamma$ under its input head and on the symbol $s \in \Gamma$ under its work head.

In a state $q \in Q$, let $\delta(q, s) = (s', D, p)$. The machine writes $s'$ on the work tape, moves the work head one cell in the direction $D$ and the input head one cell to the right, and enters the state

$$
\begin{cases}
\mathrm{acc} & \text{if } a = \sqcup, \\
\infty & \text{if } a \ne \sqcup \text{ and } p \in \{\mathrm{acc}, \mathrm{rej}\}, \\
p & \text{if } a \ne \sqcup \text{ and } p \in Q.
\end{cases}
$$

In the state $\infty$ it changes nothing: both tapes, both heads and the state stay as they are.

On a word $w \in \Sigma^*$ of length $n$, the machine $\tilde{H}$ starts in the state $q_0$, with $w$ on the cells $0, \dots, n - 1$ of the input tape, every other cell of its two tapes blank, and the input head on cell $0$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

None.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed pages of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 2 (p. 2) for the two models, and the proof of Lemma 3.2 (p. 6) for the machine, which is described there in words. The transition table is written out here.
