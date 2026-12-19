# The unique terminal assembly of a directed tile assembly system is the limit of its freezing automaton

The cellular automaton associated with a positive-temperature finite tile assembly system is freezing, simulates each synchronous step by finitely many single-tile additions on finite assemblies, and converges from a single-tile seed configuration at the origin to the unique terminal assembly whenever the system is directed.

**Theorem (Ollinger and Theyssier).** Let $\mathcal{T} = (T, \sigma, \tau)$ be a finite [tile assembly system](abstract-tile-assembly-model.md) with positive temperature $\tau \ge 1$. Let $R_{\mathcal{T}} \subseteq Q^U \times Q$ be its local compatibility rule on $Q = T \cup \{\epsilon\}$ with the flat partial order $\preceq$, let $F = F_{R_{\mathcal{T}}} : Q^{\mathbb{Z}^2} \to Q^{\mathbb{Z}^2}$ be its [associated cellular automaton](freezing-cellular-automaton-of-a-tile-assembly-system.md) (for any tie-breaking linear order $\le_{\mathrm{tie}}$ extending $\preceq$), and let $c_0 = \bar\sigma \in Q^{\mathbb{Z}^2}$ be its seed configuration.

1. The relation $R_{\mathcal{T}}$ is a monotone local compatibility rule on $(Q, \preceq)$, and $F$ is a two-dimensional [freezing](freezing-cellular-automata.md) cellular automaton with respect to $\preceq$ (with every tile $t \in T$ minimal and $\epsilon$ maximal), and hence is [convergent](convergent-cellular-automata.md).
2. For every $\alpha \in \mathcal{A}[\mathcal{T}]$ with finite domain, the configuration $F(\bar\alpha)$ has finite support (only finitely many cells take a state different from $\epsilon$) and equals $\bar\alpha'$ for an assembly $\alpha' \in \mathcal{A}[\mathcal{T}]$ reachable from $\alpha$ by finitely many single-tile extensions.
3. If $\mathcal{T}$ is directed, with unique terminal assembly $\alpha_\square \in \mathcal{A}_\square[\mathcal{T}]$, and its seed assembly $\sigma$ consists of a single tile at the origin $(0, 0)$, then the limit configuration $F^\omega(c_0)$ equals $\bar\alpha_\square$: for every $z \in \mathbb{Z}^2$,

$$
F^\omega(c_0)_z = \begin{cases}
\alpha_\square(z) & \text{if } z \in \mathrm{dom}\,\alpha_\square, \\
\epsilon & \text{if } z \notin \mathrm{dom}\,\alpha_\square.
\end{cases}
$$

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)
- [Freezing cellular automaton of a tile assembly system](freezing-cellular-automaton-of-a-tile-assembly-system.md)
- [Freezing cellular automata](freezing-cellular-automata.md)
- [Convergent cellular automata](convergent-cellular-automata.md)

## Proof depends on

- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)

## Sources

- Nicolas Ollinger and Guillaume Theyssier, "Freezing, Bounded-Change and Convergent Cellular Automata", *Discrete Mathematics & Theoretical Computer Science* 24(1) (2022), paper 2 (5734), doi:[10.46298/dmtcs.5734](https://doi.org/10.46298/dmtcs.5734) (same numbering and pagination as [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4)): Example 5, Section 2 (pp. 5-6), and Section 5.3 (p. 33). The source leaves the local compatibility rule abstract with no temperature parameter (footnote (iii), p. 5) and writes the minimum for $\preceq$ directly (p. 6); instantiating the theorem with the concrete strength rule $R_{\mathcal{T}}$ under the hypothesis $\tau \ge 1$ and for any tie-breaking linear order $\le_{\mathrm{tie}}$ extending $\preceq$ are departures from the source's abstract statement.
- James I. Lathrop, Jack H. Lutz and Scott M. Summers, "Strict Self-Assembly of Discrete Sierpinski Triangles", *Theoretical Computer Science* 410(4-5) (2009), 384-405, doi:[10.1016/j.tcs.2008.09.062](https://doi.org/10.1016/j.tcs.2008.09.062); read in [arXiv:0903.1818v1](https://arxiv.org/abs/0903.1818v1): Section 2.2, Lemma 2.1 (p. 4), used in clause 2 to identify frontier additions under $R_{\mathcal{T}}$ with $\tau$-stable single-tile extensions.
