# Abstract tile assembly model

The two-dimensional abstract tile assembly model (aTAM) describes asynchronous, nondeterministic self-assembly of oriented unit square tiles with labeled, weighted glues on the integer lattice $\mathbb{Z}^2$ at a temperature threshold $\tau \in \mathbb{N}$.

Let $U_2 = \{(0, 1), (1, 0), (0, -1), (-1, 0)\} \subseteq \mathbb{Z}^2$ be the set of the four cardinal unit vectors in $\mathbb{Z}^2$, and write $\mathbb{Z}^+ = \{n \in \mathbb{Z} : n \ge 1\}$.

**Tile types and configurations.** Let $\Sigma$ be an alphabet. A *tile type* over $\Sigma$ is a function $t : U_2 \to \Sigma^* \times \mathbb{N}$, written $t(\vec u) = (\mathrm{col}_t(\vec u), \mathrm{str}_t(\vec u))$ for each $\vec u \in U_2$, where $\mathrm{col}_t(\vec u) \in \Sigma^*$ is the glue *color* and $\mathrm{str}_t(\vec u) \in \mathbb{N}$ is the nonnegative glue *strength* on side $\vec u$. Tiles can be translated on $\mathbb{Z}^2$ but not rotated. Given a set $T$ of tile types, a *$T$-configuration* is a partial function $\alpha : \mathbb{Z}^2 \rightharpoonup T$ with domain $\mathrm{dom}\,\alpha \subseteq \mathbb{Z}^2$.

- A $T$-configuration $\alpha$ is a *subconfiguration* of $\alpha'$, written $\alpha \sqsubseteq \alpha'$, if $\mathrm{dom}\,\alpha \subseteq \mathrm{dom}\,\alpha'$ and $\alpha(\vec m) = \alpha'(\vec m)$ for all $\vec m \in \mathrm{dom}\,\alpha$.
- Two $T$-configurations $\alpha, \alpha'$ are *consistent* if $\alpha(\vec m) = \alpha'(\vec m)$ for every $\vec m \in \mathrm{dom}\,\alpha \cap \mathrm{dom}\,\alpha'$; their *sum* $\alpha + \alpha'$ is the unique $T$-configuration with domain $\mathrm{dom}\,\alpha \cup \mathrm{dom}\,\alpha'$ satisfying $\alpha \sqsubseteq \alpha + \alpha'$ and $\alpha' \sqsubseteq \alpha + \alpha'$. More generally, for any pairwise consistent family $(\alpha_i)_{0 \le i < k}$ ($k \in \mathbb{Z}^+ \cup \{\infty\}$), $\sum_{0 \le i < k} \alpha_i$ is the unique $T$-configuration with domain $\bigcup_{0 \le i < k} \mathrm{dom}\,\alpha_i$ extending each $\alpha_i$.

**Binding graphs and $\tau$-stability.** The *binding graph* of a $T$-configuration $\alpha$ is the edge-weighted undirected grid graph $G_\alpha = (V, E, \beta)$ with vertex set $V = \mathrm{dom}\,\alpha$, where $\{\vec m, \vec n\} \in E$ if and only if $\vec m - \vec n \in U_2$, $\alpha(\vec m)(\vec n - \vec m) = \alpha(\vec n)(\vec m - \vec n)$ (the abutting sides match in both color and strength), and $\mathrm{str}_{\alpha(\vec m)}(\vec n - \vec m) > 0$, with edge weight $\beta(\{\vec m, \vec n\}) = \mathrm{str}_{\alpha(\vec m)}(\vec n - \vec m) \in \mathbb{Z}^+$. A *cut* of $G_\alpha$ is a partition $(C_0, C_1)$ of $V$ into two nonempty disjoint subsets, and its *binding strength* is

$$
\beta_{(C_0, C_1)} = \sum_{e \in E,\, e \cap C_0 \ne \emptyset,\, e \cap C_1 \ne \emptyset} \beta(e) \in \mathbb{N} \cup \{\infty\},
$$

where the sum is taken in the extended natural numbers $\mathbb{N} \cup \{\infty\}$: it is the finite sum of positive integer edge weights when finitely many edges of $E$ cross $(C_0, C_1)$ and takes the value $\infty$ when infinitely many edges of $E$ cross $(C_0, C_1)$ (equivalently, the supremum over all finite subsets of crossing edges), with $\infty \ge \tau$ for every $\tau \in \mathbb{N}$. For a *temperature* $\tau \in \mathbb{N}$, $\alpha$ is *$\tau$-stable* if every cut $(C_0, C_1)$ of $G_\alpha$ satisfies $\beta_{(C_0, C_1)} \ge \tau$ (this holds vacuously whenever $|\mathrm{dom}\,\alpha| \le 1$, in particular for every single-tile configuration). A *$\tau$-$T$-assembly* is a nonempty ($\mathrm{dom}\,\alpha \ne \emptyset$) $\tau$-stable $T$-configuration, and $\mathcal{A}_T^\tau$ denotes the set of all $\tau$-$T$-assemblies.

**Frontiers and assembly sequences.** For a $T$-configuration $\alpha$, a temperature $\tau \in \mathbb{N}$, and a tile type $t \in T$, let $M(\alpha, \vec m, t) = \{\vec u \in U_2 : \vec m + \vec u \in \mathrm{dom}\,\alpha \text{ and } \alpha(\vec m + \vec u)(-\vec u) = t(\vec u)\}$. The *$\tau$-$t$-frontier* of $\alpha$ is

$$
\partial_t^\tau\alpha = \left\{\vec m \in \mathbb{Z}^2 \setminus \mathrm{dom}\,\alpha \;\middle|\; \sum_{\vec u \in M(\alpha, \vec m, t)} \mathrm{str}_t(\vec u) \ge \tau\right\},
$$

and the *$\tau$-frontier* of $\alpha$ is $\partial^\tau\alpha = \bigcup_{t \in T} \partial_t^\tau\alpha$. A $T$-configuration $\alpha'$ is a *single-tile extension* of $\alpha$ if $\alpha \sqsubseteq \alpha'$ and $\mathrm{dom}\,\alpha' \setminus \mathrm{dom}\,\alpha = \{\vec m\}$ is a singleton, written $\alpha' = \alpha + (\vec m \mapsto t)$ where $t = \alpha'(\vec m)$. Write $\alpha \xrightarrow{1}_{\tau,T} \alpha'$ when $\alpha, \alpha' \in \mathcal{A}_T^\tau$ and $\alpha'$ is a single-tile extension of $\alpha$.

A *$\tau$-$T$-assembly sequence* is a finite or countably infinite sequence $\vec\alpha = (\alpha_i \mid 0 \le i < k)$ in $\mathcal{A}_T^\tau$, with $k \in \mathbb{Z}^+ \cup \{\infty\}$, such that $\alpha_i \xrightarrow{1}_{\tau,T} \alpha_{i+1}$ for every $i$ with $i + 1 < k$. Its *result* $\mathrm{res}(\vec\alpha)$ is the unique $T$-configuration with domain $\bigcup_{0 \le i < k} \mathrm{dom}\,\alpha_i$ satisfying $\alpha_i \sqsubseteq \mathrm{res}(\vec\alpha)$ for every $0 \le i < k$. For $\alpha, \alpha' \in \mathcal{A}_T^\tau$, write $\alpha \to_{\tau,T} \alpha'$ if there is a $\tau$-$T$-assembly sequence $\vec\alpha$ with $\alpha_0 = \alpha$ and $\mathrm{res}(\vec\alpha) = \alpha'$. An assembly $\alpha \in \mathcal{A}_T^\tau$ is *terminal* if it is $\to_{\tau,T}$-maximal in $\mathcal{A}_T^\tau$ (that is, $\alpha \to_{\tau,T} \alpha'$ implies $\alpha' = \alpha$).

**Tile assembly systems, directedness, and weak self-assembly.** A *generalized tile assembly system* (GTAS) is a triple $\mathcal{T} = (T, \sigma, \tau)$ consisting of a set $T$ of tile types, a *seed assembly* $\sigma \in \mathcal{A}_T^\tau$, and a temperature $\tau \in \mathbb{N}$. A *tile assembly system* (TAS) is a GTAS $\mathcal{T} = (T, \sigma, \tau)$ in which both $T$ and $\mathrm{dom}\,\sigma$ are finite.

- The set of *assemblies produced* by $\mathcal{T}$ is $\mathcal{A}[\mathcal{T}] = \{\alpha \in \mathcal{A}_T^\tau \mid \sigma \to_{\tau,T} \alpha\}$, and the set of *terminal assemblies* produced by $\mathcal{T}$ is $\mathcal{A}_\square[\mathcal{T}] = \{\alpha \in \mathcal{A}[\mathcal{T}] \mid \alpha \text{ is terminal}\}$.
- A GTAS $\mathcal{T}$ is *directed* if $\to_{\tau,T}$ directs $\mathcal{A}[\mathcal{T}]$, meaning that for all $\alpha, \alpha' \in \mathcal{A}[\mathcal{T}]$ there exists $\hat\alpha \in \mathcal{A}[\mathcal{T}]$ with $\alpha \to_{\tau,T} \hat\alpha$ and $\alpha' \to_{\tau,T} \hat\alpha$.
- A set $X \subseteq \mathbb{Z}^2$ *weakly self-assembles* in $\mathcal{T}$ if there exists a subset $B \subseteq T$ such that $\alpha^{-1}(B) = X$ for every $\alpha \in \mathcal{A}_\square[\mathcal{T}]$. The set $X$ *weakly self-assembles* if there exists a finite TAS $\mathcal{T}$ in which $X$ weakly self-assembles.

## Depends on

None.

## Proof depends on

None.

## Sources

- James I. Lathrop, Jack H. Lutz and Scott M. Summers, "Strict Self-Assembly of Discrete Sierpinski Triangles", *Theoretical Computer Science* 410(4-5) (2009), 384-405, doi:[10.1016/j.tcs.2008.09.062](https://doi.org/10.1016/j.tcs.2008.09.062); read in [arXiv:0903.1818v1](https://arxiv.org/abs/0903.1818v1): Section 2.1 (binding graphs and $\tau$-stability, p. 3) and Section 2.2 (Definitions 1 to 15, pp. 3-6).
- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 1 (seed assembly consisting of one or more tiles, p. 2), Section 2 (pp. 2-3) and Section 3 (consistent configurations and their sums, p. 4).
- Matthew J. Patitz, "An introduction to tile-based self-assembly and a survey of recent results", *Natural Computing*, doi:[10.1007/s11047-013-9379-4](https://doi.org/10.1007/s11047-013-9379-4), published online 21 June 2013; read in the 30-page online-first PDF (<https://www.dna.caltech.edu/courses/cs191/paperscs191/patitz2013review_NatComp.pdf>): Section 2, requiring a $T$-assembly to be defined on at least one point (so that $\mathrm{dom}\,\alpha \ne \emptyset$ for every $\alpha \in \mathcal{A}_T^\tau$). Taking infinite cut weights in $\mathbb{N} \cup \{\infty\}$ with $\infty \ge \tau$ makes $\tau$-stability explicit for infinite assemblies.
