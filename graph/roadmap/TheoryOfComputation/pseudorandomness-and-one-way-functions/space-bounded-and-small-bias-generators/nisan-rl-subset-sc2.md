# Nisan's theorem: $\mathsf{BPL} \subseteq \mathsf{SC}^2$ (simultaneous polynomial time and $O(\log^2 n)$ space)

Every randomized logarithmic-space algorithm with one-way random coins can be simulated deterministically in simultaneous polynomial time and $O(\log^2 n)$ space, avoiding the $n^{O(\log n)}$ quasipolynomial time blowup of Savitch's theorem or seed enumeration of Nisan's generator.

**Theorem (Nisan, 1994).** Let $\mathsf{SC}^k = \mathsf{DTISP}(n^{O(1)}, O(\log^k n))$ denote the class of languages decided by deterministic multi-tape Turing machines running simultaneously in polynomial time and $O(\log^k n)$ space. Let $\mathsf{BPL}$ (respectively $\mathsf{RL}$) denote the class of languages decided by randomized logarithmic-space Turing machines running in polynomial time with *one-way* (read-once) access to the random coin tape, accepting yes-instances with probability at least $2/3$ and no-instances with probability at most $1/3$ (respectively, at least $1/2$ and $0$ for $\mathsf{RL}$). Then:

$$
\mathsf{BPL} \subseteq \mathsf{SC}^2
$$

(and in particular $\mathsf{RL} \subseteq \mathsf{BPL} \subseteq \mathsf{SC}^2$).

## Depends on

Definitions of one-way-coin $\mathsf{BPL}$ and $\mathsf{RL}$ and of the simultaneous time–space classes $\mathsf{DTISP}(T, S)$ and $\mathsf{SC}^k$ are statement prerequisites still to be supplied, as listed below.

## Proof depends on

- [Read-once branching program and space-bounded pseudorandom generator](read-once-branching-programs-and-space-bounded-prgs.md)
- [Nisan's generator fools space-bounded computation](nisan-generator-fools-space-bounded-computation.md)

## Expansion

Add planned definition pages for simultaneous time–space classes $\mathsf{DTISP}(T, S)$ / $\mathsf{SC}^k$ and one-way-coin $\mathsf{BPL}$/$\mathsf{RL}$ (distinct from transition-table coin models with indexed coin access), plus a planned proof-prerequisite lemma for deterministic verification and search of a *good* hash function at each level of Nisan's generator. Given a $\mathsf{BPL}$ machine on input $x$ of length $n$, construct its polynomial-width read-once branching program ([read-once branching programs](read-once-branching-programs-and-space-bounded-prgs.md)) and build Nisan's $k = O(\log n)$-level hash sequence $h_1, \dots, h_k$ *one level at a time*: at level $i$, show that a random pairwise-independent hash $h_i$ is good (approximating the composition of level-$(i-1)$ transition matrices within $\varepsilon / k$ in $\ell_\infty$-operator norm) with high probability, and that goodness of a candidate $h_i$ can be checked deterministically in polynomial time using $O(\log^2 n)$ total space ($O(\log^2 n)$ bits to store $h_1, \dots, h_{i-1}$ plus $O(\log n)$ working space to enumerate the $O(\log n)$-bit seed). Once good $h_1, \dots, h_k$ are fixed, enumerate the single $O(\log n)$-bit base seed to approximate the acceptance probability in polynomial time and $O(\log^2 n)$ space.

## Sources

- N. Nisan, "RL ⊆ SC", *Computational Complexity* 4(1) (1994), 1–11 (conference version: *STOC 1992*, 619–623).
