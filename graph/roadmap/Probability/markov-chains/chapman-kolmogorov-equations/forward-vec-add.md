# The forward vector splits at an intermediate step

For a finite set of states, initial
weights $\mu$, step weights $K_t$ and $n, m \in \mathbb{N}$, the forward vector at step $n + m$
equals the forward vector at step $m$ started from $\alpha_n$ with the step weights
$t \mapsto K_{n + t}$.

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the prefix values at node $b$ are computed from those at node $b - 1$).
