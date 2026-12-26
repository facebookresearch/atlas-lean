# Subsingleton runs

Over a finite alphabet and countably infinite equality atoms, a deterministic register
machine with simultaneous writes has at most one run on each finite data word, including the
empty word. A run starts in an initial configuration and need not be accepting.

Here determinism (`IsDeterministic`) tests guard overlap via `ParallelRule.Holds`, which
supplies an actual input atom (`some a`, never $\bot$) for the input variable while allowing
registers to hold $\bot$; rules whose guards overlap only when the input variable is $\bot$ do
not count as overlapping under this convention.

## Sources

- [L. Clemente, S. Lasota and R. Piórkowski, *Determinisability of register and timed automata* (§3, pp. 9:7–9:8)](<https://arxiv.org/abs/2104.03690v4>), which proves uniqueness of runs for deterministic register automata while stating guard overlap over valuations that may also assign $\bot$ to the input variable.
