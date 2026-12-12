# Turing machines with a right-unbounded tape

The machine model the undecidability proofs reduce from: one tape, unbounded to the right, the head starting at its leftmost cell.

**Definition.** A Turing machine is a tuple $T = (Q, q_0, F, \Gamma, \Sigma, \Box, \delta)$ with a finite set of states $Q$, an initial state $q_0$, final states $F \subseteq Q$, a tape alphabet $\Gamma$, an input alphabet $\Sigma \subseteq \Gamma$, the blank symbol $\Box \in \Gamma \setminus \Sigma$, and a partial transition function $\delta : Q \times \Gamma \to Q \times \Gamma \times \{-1, +1\}$ with $\delta(f, \gamma)$ undefined for every $f \in F$ and $\gamma \in \Gamma$. The tape is unbounded to the right only; the head starts on the leftmost cell and moves one cell right or left at each transition. The machine *halts on the blank tape* when the run started in $q_0$ on the all-blank tape reaches a state in $F$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering is used and whose published numbering and text were not checked: Section 2, where the machine model is fixed, and Section 3.2, where the head starts on the leftmost cell of a tape unbounded to the right.
