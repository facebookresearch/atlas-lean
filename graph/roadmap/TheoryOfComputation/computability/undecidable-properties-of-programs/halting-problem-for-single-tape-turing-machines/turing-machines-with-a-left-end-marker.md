# Deterministic Turing machines with a left end marker

A *deterministic Turing machine with a left end marker* is a tuple $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ consisting of a finite set $Q$ of states, an initial state $q_0 \in Q$, an accepting state $q_{\mathrm{acc}} \in Q$, a rejecting state $q_{\mathrm{rej}} \in Q$, a finite tape alphabet $\Gamma$, a left end marker $\natural \in \Gamma$, a blank symbol $\beta \in \Gamma$ and a partial function

$$
\delta : (Q \setminus F) \times \Gamma \rightharpoonup Q \times \Gamma \times \{\lhd, \rhd\},
$$

the transition function, where $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$ is the set of *halting states*. If $\delta(p, a) = (q, b, d)$, the machine in state $p$ reading $a$ writes $b$, enters $q$ and moves its head one cell to the left if $d = {\lhd}$ and one cell to the right if $d = {\rhd}$. The transition function respects the marker: for every $q \in Q \setminus F$, if $\delta(q, \natural)$ is defined, then $\delta(q, \natural) = (r, \natural, \rhd)$ for some $r \in Q$.

The page assumes that $\lhd$ is a move to the left and $\rhd$ a move to the right.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.1, the components of a deterministic Turing machine and the convention on the left marker, pp. 14–15, where the left end marker is written as a dollar sign and the machine also has a set $\Sigma \subseteq \Gamma$ of input symbols, which plays no role for the empty input (footnote (i), p. 15); §5.4, the paragraph after Lemma 31, p. 18, for the directions of $\lhd$ and $\rhd$.
