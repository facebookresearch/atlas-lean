# Locally deterministic tile assembly systems are directed

A tile assembly system that admits a locally deterministic assembly sequence, in which every added tile binds with exact strength $\tau$ and no competing tile type can attach when its outgoing neighbors are removed, is directed and uniquely produces that sequence's result.

Let $\mathcal{T} = (T, \sigma, \tau)$ be a generalized tile assembly system in the [abstract tile assembly model](abstract-tile-assembly-model.md). For any $T$-configuration $\alpha$, $\vec m \in \mathbb{Z}^2$, and $\vec u \in U_2$, set

$$
\mathrm{str}_\alpha(\vec m, \vec u) = \begin{cases}
\mathrm{str}_{\alpha(\vec m)}(\vec u) & \text{if } \{\vec m, \vec m + \vec u\} \subseteq \mathrm{dom}\,\alpha \text{ and } \alpha(\vec m)(\vec u) = \alpha(\vec m + \vec u)(-\vec u), \\
0 & \text{otherwise.}
\end{cases}
$$

For a $\tau$-$T$-assembly sequence $\vec\alpha = (\alpha_i \mid 0 \le i < k)$ with result $\alpha = \mathrm{res}(\vec\alpha)$, let $i_{\vec\alpha}(\vec m) = \min\{i \in \mathbb{N} \mid \vec m \in \mathrm{dom}\,\alpha_i\}$ for $\vec m \in \mathrm{dom}\,\alpha$, and write $\vec m \prec_{\vec\alpha} \vec m'$ when $i_{\vec\alpha}(\vec m) < i_{\vec\alpha}(\vec m')$. For each $\vec m \in \mathrm{dom}\,\alpha$, define its sets of input and output directions by

$$
\mathrm{IN}^{\vec\alpha}(\vec m) = \left\{\vec u \in U_2 \;\middle|\; \vec m + \vec u \in \mathrm{dom}\,\alpha,\; \vec m + \vec u \prec_{\vec\alpha} \vec m,\text{ and } \mathrm{str}_{\alpha_{i_{\vec\alpha}(\vec m)}}(\vec m, \vec u) > 0\right\},
$$

$$
\mathrm{OUT}^{\vec\alpha}(\vec m) = \left\{\vec u \in U_2 \;\middle|\; \vec m + \vec u \in \mathrm{dom}\,\alpha \text{ and } -\vec u \in \mathrm{IN}^{\vec\alpha}(\vec m + \vec u)\right\}.
$$

For $\vec m \in \mathrm{dom}\,\alpha \setminus \mathrm{dom}\,\alpha_0$, let $\vec\alpha \setminus \vec m$ be the restriction of $\alpha$ to $(\mathrm{dom}\,\alpha \setminus \{\vec m\}) \setminus (\vec m + \mathrm{OUT}^{\vec\alpha}(\vec m))$, a $T$-configuration (not necessarily $\tau$-stable). The assembly sequence $\vec\alpha$ is *locally deterministic* if:

1. for every $\vec m \in \mathrm{dom}\,\alpha \setminus \mathrm{dom}\,\alpha_0$, $\sum_{\vec u \in \mathrm{IN}^{\vec\alpha}(\vec m)} \mathrm{str}_{\alpha_{i_{\vec\alpha}(\vec m)}}(\vec m, \vec u) = \tau$;
2. for every $\vec m \in \mathrm{dom}\,\alpha \setminus \mathrm{dom}\,\alpha_0$ and every $t \in T \setminus \{\alpha(\vec m)\}$, $\vec m \notin \partial_t^\tau(\vec\alpha \setminus \vec m)$;
3. $\partial^\tau\alpha = \emptyset$.

The system $\mathcal{T}$ is *locally deterministic* if there exists a locally deterministic $\tau$-$T$-assembly sequence $\vec\alpha$ with $\alpha_0 = \sigma$.

**Theorem (Soloveichik and Winfree; Lathrop, Lutz and Summers).** Every locally deterministic generalized tile assembly system $\mathcal{T} = (T, \sigma, \tau)$ is directed, and its unique terminal assembly is $\mathrm{res}(\vec\alpha)$ for any locally deterministic assembly sequence $\vec\alpha$ starting from $\sigma$.

## Depends on

- [Abstract tile assembly model](abstract-tile-assembly-model.md)

## Proof depends on

- [Directed tile assembly systems have a unique terminal assembly](directed-tile-assembly-systems-have-unique-terminal-assembly.md)

## Sources

- David Soloveichik and Erik Winfree, "Complexity of Self-Assembled Shapes", *SIAM Journal on Computing* 36(6) (2007), 1544-1569, doi:[10.1137/S0097539704446712](https://doi.org/10.1137/S0097539704446712); read in the authors' full-paper copy (<http://www.cs.duke.edu/~reif/courses/complectures/AltModelsComp/TilingAssembly/AssemblyComplexity/AssemblingShapes/ComplexityAssembledShapesWinfree.pdf>, 25 pp.): Section 2.1, Definitions 2.1 and 2.2 and Theorem 2.3 (pp. 3-4), and Appendix A, Lemma A.1 (p. 24), stated for finite assembly sequences.
- James I. Lathrop, Jack H. Lutz and Scott M. Summers, "Strict Self-Assembly of Discrete Sierpinski Triangles", *Theoretical Computer Science* 410(4-5) (2009), 384-405, doi:[10.1016/j.tcs.2008.09.062](https://doi.org/10.1016/j.tcs.2008.09.062); read in [arXiv:0903.1818v1](https://arxiv.org/abs/0903.1818v1): Section 2.3, Notations 2 to 5, Definitions 16 to 18 and Theorem 2.6 (pp. 6-7), extending the result to general (finite or infinite) assembly sequences in a GTAS.
- James I. Lathrop, Jack H. Lutz, Matthew J. Patitz and Scott M. Summers, "Computability and Complexity in Self-Assembly", *Theory of Computing Systems* 48(3) (2011), 617-647, doi:[10.1007/s00224-010-9252-0](https://doi.org/10.1007/s00224-010-9252-0); read in the authors' manuscript copy (<http://www.self-assembly.net/mpatitz/papers/CCSA_journal.pdf>, 29 pp.): Section 2 (p. 3).
