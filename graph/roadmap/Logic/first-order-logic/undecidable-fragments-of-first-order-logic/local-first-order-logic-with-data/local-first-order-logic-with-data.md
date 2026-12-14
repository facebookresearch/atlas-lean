# Local first-order logic with data

Local first-order logic over data structures restricts quantification to the r-view of an element, the part of the structure reachable within distance r through shared data values, in order to regain decidability of satisfiability for first-order logic with data.

**Definition.** For a set $\Sigma$ of unary predicates and $Da \ge 0$, a *$Da$-data structure* $\mathfrak A = (A, (P_\sigma)_{\sigma \in \Sigma}, f_1, \ldots, f_{Da})$ has a nonempty **finite** set $A$, sets $P_\sigma \subseteq A$ and maps $f_i : A \to \mathbb N$ (the data values of each node). Each pair $(i, j)$ gives the relation $a \mathrel{{}_i{\sim}_j} b$ iff $f_i(a) = f_j(b)$. For a set $\Gamma$ of such symbols, $\mathrm{dFO}[Da, \Sigma, \Gamma]$ is first-order logic with atoms $\sigma(x)$, $x \mathrel{{}_i{\sim}_j} y$ for ${}_i{\sim}_j \in \Gamma$, and $x = y$.

Let $Da \ge 1$. The *data graph* $G(\mathfrak A)$ has vertices $A \times \{1, \ldots, Da\}$ and edges from $(a, i)$ to $(a, j)$ for $i \neq j$, and from $(a, i)$ to $(b, j)$ when ${}_i{\sim}_j \in \Gamma$ and $a \mathrel{{}_i{\sim}_j} b$. The *radius-$r$ ball* of $a$ is the set of vertices reachable from some $(a, i)$ by a directed path of length at most $r$, and the *$r$-view* $\mathfrak A|^r_a$ is the substructure on the nodes having a vertex in the ball, in which the data values of vertices outside the ball are replaced by pairwise distinct fresh values, which occur nowhere in $\mathfrak A$. The logic $r$-$\mathrm{Loc}$-$\mathrm{dFO}[Da, \Sigma, \Gamma]$ is

$$
\varphi ::= \langle\!\langle \psi \rangle\!\rangle^r_x \mid x = y \mid \exists x.\varphi \mid \varphi \vee \varphi \mid \neg\varphi,
$$

where $\psi$ is a $\mathrm{dFO}[Da, \Sigma, \Gamma]$ formula with at most the free variable $x$, and $\mathfrak A \models_I \langle\!\langle\psi\rangle\!\rangle^r_x$ iff $\mathfrak A|^r_{I(x)} \models_I \psi$; the quantifier $\exists x$ ranges over all nodes of $\mathfrak A$. Its *existential fragment* $\exists$-$r$-$\mathrm{Loc}$-$\mathrm{dFO}$ allows only $\langle\!\langle\psi\rangle\!\rangle^r_x$, $x = y$, $x \neq y$, $\exists$, $\vee$ and $\wedge$ outside the local modalities (with $\psi$ unrestricted). $\mathrm{DataSat}(F, Da, \Gamma)$ asks, given $\Sigma$ and a sentence of $F[Da, \Sigma, \Gamma]$, whether some $Da$-data structure over $\Sigma$ satisfies it.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, "On the Satisfiability of Local First-Order Logics with Data", *Logical Methods in Computer Science* 20(3), 2024, paper 1, pp. 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>; numbers from arXiv:2307.00831v4, <https://arxiv.org/abs/2307.00831v4>: Section 2 (data structures, dFO, DataSat, data graphs, views, local logics) and Section 4 (the existential fragment).
