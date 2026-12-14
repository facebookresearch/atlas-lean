# Turing machines with a right-unbounded tape

A one-tape Turing machine whose tape is unbounded to the right only, with the head starting on the leftmost cell, and its halting on the blank tape.

**Definition.** A Turing machine is a tuple $T = (Q, q_0, F, \Gamma, \Sigma, \Box, \delta)$ with a finite set of states $Q$, an initial state $q_0 \in Q$, accepting states $F \subseteq Q$, a tape alphabet $\Gamma$, an input alphabet $\Sigma \subseteq \Gamma$, the blank symbol $\Box \in \Gamma \setminus \Sigma$, and a partial transition function $\delta : Q \times \Gamma \to Q \times \Gamma \times \{-1, +1\}$ with $\delta(f, \gamma)$ undefined for every accepting state $f \in F$ and every $\gamma \in \Gamma$.

A *configuration* of $T$ is a triple $(q, \theta, p)$ of a state $q \in Q$, a nonempty *tape word* $\theta = \theta_0 \theta_1 \cdots \theta_{|\theta| - 1} \in \Gamma^+$, the symbols on the visited part of the tape, and a head position $p \in \mathbb{N}$ with $p < |\theta|$, counted from $0$ at the leftmost cell; the head reads $\theta_p$. If $\delta(q, \theta_p) = (q', \gamma, d)$ and $p + d \ge 0$, the *successor* of $(q, \theta, p)$ is $(q', \theta', p + d)$, where $\theta'$ is $\theta$ with $\theta_p$ replaced by $\gamma$, followed by one blank $\Box$ when $p + d = |\theta|$. A transition that would move the head left of cell $0$ has no successor configuration, and the run ends there without halting.

The run of $T$ on the blank tape starts from $(q_0, \Box, 0)$. The machine *halts on the blank tape* when this run reaches, after finitely many successor steps, a configuration $(q, \theta, p)$ with $\delta(q, \theta_p)$ undefined, whatever the state $q$ is; in particular, reaching an accepting state halts the machine.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's model, Section 2, p. 4: "In our model, the TM tape is only unbounded to the right. The TM head starts on the leftmost cell and moves right ($+1$) or left ($-1$) in each transition." Its configurations, Appendix A.2.2, p. 20: "A configuration $C$ of a TM $T = (Q, q_0, F, \Gamma, \Sigma, \Box, \delta)$ is a triple $(q, \theta, p) \in Q \times \Gamma^+ \times \mathbb{N}$, representing the Turing machine’s state, the tape word, i.e., the word of symbols on the tape, and the (0-indexed) position of the Turing machine’s head in the tape word." On the left end, p. 20: "At the other end, the beginning of the tape word can never be exceeded since $p' \in \mathbb{N}$, realizing the aforementioned left-boundedness of the TM tape." On halting, p. 20: "With this notation the halting problem may be phrased as follows: Decide whether there are $m \in \mathbb{N}, (q, \theta, p) \in Q \times \Gamma^+ \times \mathbb{N}$, such that $(q_0, \Box, 0) \to^m_T (q, \theta, p)$ and $\delta(q, \theta_p) = \bot$."

## Sources

- Flavio T. Principato, Javier Esparza and Philipp Czerner, "Undecidability of the emptiness problem for weak models of distributed computing", *Theoretical Computer Science* 1067, 2026, article 115757, doi:[10.1016/j.tcs.2026.115757](https://doi.org/10.1016/j.tcs.2026.115757); read in arXiv:2504.07339v1 ([arXiv](https://arxiv.org/abs/2504.07339v1)), whose numbering and printed page numbers are used and whose published numbering and text were not checked: Section 2, p. 4, where the machine model is fixed, and Appendix A.2.2, p. 20, where configurations, the successor relation (TM), the left end of the tape and halting are defined.
