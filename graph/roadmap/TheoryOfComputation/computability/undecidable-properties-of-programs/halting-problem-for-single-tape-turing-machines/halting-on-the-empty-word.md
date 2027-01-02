# Halting on the empty word

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](turing-machines-with-a-left-end-marker.md), with halting states $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$. A *configuration* of $T$ is a triple $(p, t, h)$ of a state $p \in Q$, a tape $t : \mathbb N \to \Gamma$ and a head position $h \in \mathbb N$. If $p \notin F$, $\delta(p, t(h)) = (q, b, d)$ is defined, and $h \ge 1$ or $d = {\rhd}$, the configuration has the *successor* $(q, t', h')$, where $t'(h) = b$, $t'(n) = t(n)$ for $n \ne h$, and $h' = h - 1$ if $d = {\lhd}$, $h' = h + 1$ if $d = {\rhd}$; otherwise it has no successor. The *run of $T$ on the empty word* starts from the configuration $(q_0, t_0, 0)$, where $t_0(0) = \natural$ and $t_0(n) = \beta$ for $n \ge 1$, and passes from each configuration to its successor as long as there is one. The machine *halts on the empty word in $m$ transitions* if the run has $m + 1$ configurations and the state of the last one lies in $F$, and it *halts on the empty word* if it does so in some number $m \in \mathbb N$ of transitions.

The page assumes the configurations, the tape indexed by $\mathbb N$, the successor relation above, in which a move to the left from cell $0$ ends the run, and halting as reaching a state of $F$.

## Depends on

- [Deterministic Turing machines with a left end marker](turing-machines-with-a-left-end-marker.md)

## Proof depends on

None.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.1, the head on the left end marker at the start of a computation, p. 15; §5.3, Definition 28 and the initial setup in the proof of Proposition 29, p. 17; §5.4, Proposition 32, p. 18.
