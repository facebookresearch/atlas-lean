# Sequents and tableaux over a set of inference rules

A *rooted tree* is a triple $(V, \lessdot, r)$ consisting of a set $V$ of nodes, a binary relation $\lessdot$ on $V$, and a distinguished *root* $r \in V$, such that for every $s \in V$ there is a unique finite $\lessdot$-path $x_0 x_1 \cdots x_n$ ($n \ge 0$) with $x_0 = r$, $x_n = s$, and $x_i \lessdot x_{i+1}$ for all $0 \le i < n$. When $s \lessdot t$, $s$ is the *parent* of $t$ and $t$ is a *child* of $s$; a node with no children is a *leaf* and any other node is an *interior node*. The transitive closure of $\lessdot$ is denoted $<$ (so $s < t$ means $s$ is an *ancestor* of $t$ and $t$ is a *descendant* of $s$), and its reflexive-transitive closure is denoted $\le$.

A *sequent* is a finite set of formulas (over [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md), or later extended with loaded formulas). In sequent notation, commas denote union ($\Gamma, \Delta$ for $\Gamma \cup \Delta$ and $\Gamma, \varphi$ for $\Gamma \cup \{\varphi\}$) and $\Gamma \setminus \varphi$ denotes $\Gamma \setminus \{\varphi\}$.

A *schematic inference rule* specifies a parent sequent pattern consisting of a *context* $\Delta$ together with a *principal formula*, and a finite list or set of child sequent patterns, possibly with side conditions. A *rule instance* $\Gamma_0 / \Gamma_1 \mid \cdots \mid \Gamma_n$ instantiates the parent and children of a rule, respecting its side conditions and the convention that in every rule instance the principal formula is not an element of the context.

Given a set $\mathsf{L}$ of inference rules, a *tableau* $\mathcal{T}$ for a sequent $\Gamma$ over $\mathsf{L}$ is a tuple $(V, \lessdot, r, \Lambda, L)$ where $(V, \lessdot, r)$ is a rooted tree, $L$ assigns a rule $L(t) \in \mathsf{L}$ to every interior node $t \in V$, $\Lambda$ assigns a sequent $\Lambda(t)$ to every node $t \in V$ with $\Lambda(r) = \Gamma$, and for every interior node $s \in V$ with children $t_1, \ldots, t_n$, $\Lambda(s) / \Lambda(t_1) \mid \cdots \mid \Lambda(t_n)$ is a rule instance of $L(s)$ respecting any side conditions. In particular, a one-node tree $V = \{r\}$ with $\Lambda(r) = \Gamma$ and empty $L$ is a tableau for $\Gamma$ over any $\mathsf{L}$.

## Depends on

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2, p. 23:6 ($R$-paths), and Section 2.3 and Definition 2.18, pp. 23:11–23:12.
