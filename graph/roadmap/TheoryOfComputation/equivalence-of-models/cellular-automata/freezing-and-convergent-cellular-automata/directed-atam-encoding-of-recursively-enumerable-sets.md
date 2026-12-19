# Directed tile assembly systems encode recursively enumerable sets along the positive x-axis

For a fixed strictly increasing quadratic-order function $f$ on the positive integers, every recursively enumerable subset of $\mathbb{Z}^+$ is encoded along the cells $(f(n), 0)$ by the unique terminal assembly of a directed temperature-$2$ tile assembly system starting from a single seed tile at the origin, placing a distinguished tile at $(f(n), 0)$ when $n$ belongs to the set and leaving that cell empty otherwise.

Write $\mathbb{Z}^+ = \{n \in \mathbb{Z} : n \ge 1\}$ and define $f : \mathbb{Z}^+ \to \mathbb{Z}^+$ by

$$
f(n) = \binom{n + 1}{2} + (n + 1)\lfloor\log_2 n\rfloor + 6n - 2^{1 + \lfloor\log_2 n\rfloor} + 2.
$$

**Theorem (Lathrop, Lutz, Patitz and Summers; as extracted by Ollinger and Theyssier).** For every recursively enumerable set $A \subseteq \mathbb{Z}^+$, there exist a directed temperature-$2$ [tile assembly system](abstract-tile-assembly-model.md) $\mathcal{T}_A = (T_A, \sigma, 2)$ whose seed assembly $\sigma$ consists of a single tile at the origin $(0, 0)$, and a tile type $t \in T_A$, such that the unique terminal assembly $\alpha \in \mathcal{A}_\square[\mathcal{T}_A]$ satisfies:

1. $\alpha^{-1}(\{t\}) = \{(f(n), 0) \mid n \in A\}$;
2. for every $n \in \mathbb{Z}^+$, if $n \in A$ then $(f(n), 0) \in \mathrm{dom}\,\alpha$ and $\alpha(f(n), 0) = t$, whereas if $n \notin A$ then $(f(n), 0) \notin \mathrm{dom}\,\alpha$.

## Expansion

In Section 4 of Lathrop, Lutz, Patitz and Summers, given a deterministic single-tape Turing machine $M = (Q, \{0, 1\}, \Gamma, \text{-}, \delta, q_0, q_h)$ recognizing $A \subseteq \mathbb{Z}^+$ on a one-way infinite tape (starting in $q_0$ at the leftmost symbol of the binary input and never moving left from the leftmost cell), the tile assembly system $\mathcal{T}_M = (T_M, \sigma, 2)$ is built from three modules separated by module-indicator symbols:

- The *planter module* $\mathcal{T}_P = (T_P, \sigma, 2)$ (Sections 4.4-4.5, pp. 12-17; 94 tile types): a horizontal log-width binary counter below the $x$-axis ($y \le -1$) counting every $n \in \mathbb{Z}^+$ in order, followed after each $n$ by $n + 1$ subtraction columns, a rotation square of side $\lfloor\log_2 n\rfloor + 1$ presenting the binary digits of $n$ along $y = -1$, and three dummy spacing columns. Setting $f(0) = -1$ and $Q_n = \{f(n - 1) + 2, \dots, f(n) - 1\} \times \{-2, -1\}$, the planter assembly $\sigma^*$ embeds for each $n \in \mathbb{Z}^+$ a subassembly $\sigma_n$ on $Q_n$. Lemma 4.6 proves $\mathcal{A}_\square[\mathcal{T}_P] = \{\sigma^*\}$ by local determinism; Lemma 4.7 proves that $\sigma^*$ is a pseudoseed of $\mathcal{T}_M$; Lemma 4.8 proves that $\sigma^*$ is a $\vec\sigma$-$T_C$-$T_M$-multiseed.
- The *ray module* $\mathcal{T}_{R,n} = (T_R, \sigma_n, 2)$ (Sections 4.2-4.3, pp. 6-12; 68 tile types plus the benign tile type appearing in $\sigma_n$): for each $n \in \mathbb{Z}^+$, a fixed-width periodic binary counter $\rho_n$ of width $w = n + 2 \ge 3$ and slope $2^w / (2^{w - 1} - 1) = 2 + 2 / (2^{w - 1} - 1)$, sending color signals (red, orange, yellow, green, blue, indigo) along its right edge; consecutive rays are disjoint with unboundedly growing horizontal gaps between them. Lemma 4.2 proves $\mathcal{A}_\square[\mathcal{T}_{R,n}] = \{\sigma_n^*\}$ where $\sigma_n^* = \sigma_n + \rho_n$, by local determinism; Lemma 4.3 proves that $\sigma_n^*$ is a pseudoseed of $\mathcal{T}_{C,n} = (T_C, \sigma_n, 2)$.
- The *computation module* $\mathcal{T}_{C,n}^* = (T_C, \sigma_n^*, 2)$ (Sections 4.6-4.7, pp. 17-23; nine tile groups): simulates $M$ on the binary representation of $n$ vertically along the east contour of $\rho_n$, widening the working tape by one cell and executing one transition on each green/blue signal pair while keeping a constant width-$2$ empty gap before $\rho_{n+1}$. When $M$ halts on $n$, a halting signal travels across the top of the final row and down the right contour of the simulation to place the unique halting-indicator tile type $t$ (item 9, p. 23) at $(f(n), 0)$; when $M$ does not halt on $n$, no tile attaches at $(f(n), 0)$. Lemma 4.4 proves $\mathcal{A}_\square[\mathcal{T}_{C,n}^*] = \{\alpha_n\}$ ($\alpha_n = \sigma_n^* + \gamma_n$) by local determinism; Lemma 4.5 deduces $\mathcal{A}_\square[\mathcal{T}_{C,n}] = \{\alpha_n\}$ from Lemmas 4.3 and 4.4 and the pseudoseed lemma.
- Lemma 4.9 combines Lemmas 4.5, 4.6, 4.7 and 4.8 through the multiseed and pseudoseed lemmas to obtain $\mathcal{A}_\square[\mathcal{T}_M] = \{\alpha\}$ where $\alpha = \sigma^* + \sum_{n=1}^\infty \alpha_n$.

A good expansion specifies the three tile modules and adds pages for Lemmas 4.2 to 4.9 of Section 4.8, together with the conversion from a multi-stack or single-tape recognizer of $A$ to a one-way single-tape machine reading the binary encoding presented by the planter (noting that the planter presents $n = 1$ with a leading zero as `01`, Section 4.7, p. 23).

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)
- [Recognizability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)
- [Locally deterministic tile assembly systems are directed](locally-deterministic-tile-assembly-systems-are-directed.md)
- [Pseudoseed lemma for tile assembly systems](pseudoseed-lemma-for-tile-assembly.md)
- [Multiseed lemma for tile assembly systems](multiseed-lemma-for-tile-assembly.md)
- [Single-tape and multi-stack machines recognize the same predicates](../../single-tape-machines-decide-the-recursive-predic/single-tape-recognizable-iff-tm2-recogni.md)

## Sources

- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 1 (definition of $f$, p. 2), Sections 4.1 to 4.7 (construction of the ray, planter and computation modules, the width-$2$ gap on pp. 17-18, and the unique black halting-indicator tile in item 9 on p. 23), and Section 4.8 (Lemmas 4.2 to 4.9, pp. 23-26).
- Nicolas Ollinger and Guillaume Theyssier, "Freezing, Bounded-Change and Convergent Cellular Automata", *Discrete Mathematics & Theoretical Computer Science* 24(1) (2022), paper 2 (5734), doi:[10.46298/dmtcs.5734](https://doi.org/10.46298/dmtcs.5734) (same numbering and pagination as [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4)): Theorem 10, Section 5.3 (p. 33).
