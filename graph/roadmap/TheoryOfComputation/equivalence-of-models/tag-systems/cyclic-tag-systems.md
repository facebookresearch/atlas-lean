# Cyclic tag systems

A *cyclic tag system* is a nonempty finite list of appendants $\beta_0, \dots, \beta_{m-1} \in \{Y, N\}^*$. Its configurations are pairs of a phase $j \in \{0, \dots, m - 1\}$ and a tape $w \in \{Y, N\}^*$. One step acts on $(j, b u)$, with first symbol $b$, by deleting $b$, appending $\beta_j$ if $b = Y$ and nothing if $b = N$, and advancing the phase to $j + 1$ modulo $m$, on either symbol: $(j, Y u) \mapsto (j + 1 \bmod m,\ u\, \beta_j)$ and $(j, N u) \mapsto (j + 1 \bmod m,\ u)$. On the empty tape there is no step, whatever the phase. Starting at phase $0$, step $t$ (counting from $0$) uses the appendant $\beta_{t \bmod m}$.

## Related topics

- [Tag systems](tag-systems-and-cyclic-tag-systems.md)
- [Phase of run](phase-of-run.md)

## Sources

- M. Cook, "Universality in elementary cellular automata", *Complex Systems* 15(1):1–40, 2004: Section 2.2, p. 7 (cyclic tag systems).
