# Compression of a tree

Chain, pair and leaf compression replace chains of one unary letter, pairs of unary letters and constants beside their parents by single fresh letters; one round of compression combines the three.

Let $\Gamma$ be a ranked alphabet and $t$ a [ground term](gterm.md) over $\Gamma$, read as a rooted ordered tree in which a node labelled by a letter of arity $m$ has $m$ children. A letter of arity $1$ is unary and a letter of arity $0$ is a constant. Every compression below introduces fresh letters, new symbols that occur in no alphabet under consideration, and is determined up to a renaming of them.

**Chain compression.** A chain of $a$, for a unary letter $a$, is a path of nodes $v_1, \dots, v_\ell$ with $\ell \ge 1$, all labelled $a$, in which $v_{i+1}$ is the child of $v_i$; it is $a$-maximal when neither the parent of $v_1$ nor the child of $v_\ell$ is labelled $a$. For a set $\Gamma_1$ of unary letters, $\mathrm{ChainComp}(\Gamma_1, t)$ replaces, for every $a \in \Gamma_1$ and every $\ell \ge 1$, each $a$-maximal chain of length $\ell$ by one node labelled by a fresh unary letter $a_\ell$, the same letter for all chains with the same $a$ and $\ell$ and different letters for different pairs. The new node takes the place of $v_1$ below the parent of $v_1$ (it is the root when $v_1$ is) and has the child of $v_\ell$ as its child.

**Pair compression.** For disjoint sets $\Gamma_1, \Gamma_2$ of unary letters, $\mathrm{PartComp}(\Gamma_1, \Gamma_2, t)$ replaces each pair of nodes $v, w$ in which $w$ is the child of $v$, $v$ is labelled $a \in \Gamma_1$ and $w$ is labelled $b \in \Gamma_2$ by one node labelled by a fresh unary letter $c_{ab}$ (one letter for each pair $(a, b)$, different for different pairs), placed where $v$ was and having the child of $w$ as its child. Because $\Gamma_1 \cap \Gamma_2 = \emptyset$, no node lies in two replaced pairs. For $\Gamma_1 = \{a\}$ and $\Gamma_2 = \{b\}$ this is the $a, b$ pair compression.

**Leaf compression.** For a letter $f$ of arity $m \ge 1$, a position $1 \le i \le m$ and a constant $a$, the $(f, i, a)$ leaf compression replaces each subtree $f(t_1, \dots, t_m)$ with $t_i$ a single node labelled $a$ by $f'(t_1, \dots, t_{i-1}, t_{i+1}, \dots, t_m)$, where $f'$ is a fresh letter of arity $m - 1$, the same for all these subtrees. For a set $\Gamma_{\ge 1}$ of letters of arity at least $1$ and a set $\Gamma_0$ of constants, $\mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0, t)$ treats all nodes at once: for each node with subtree $f(t_1, \dots, t_m)$ and $f \in \Gamma_{\ge 1}$, let $I$ be the set of positions $i$ at which $t_i$ is a single node labelled by a letter of $\Gamma_0$; when $I \neq \emptyset$, the subtree is replaced by $f'(t_j : j \notin I)$, listing the remaining children in their order, where $f'$ is a fresh letter of arity $m - |I|$ determined by $f$, $I$ and the letters at the positions of $I$. The fresh letters introduced are not themselves compressed.

**One round.** Let $\Gamma$ be the set of unary letters occurring in $t$, and $t_1 = \mathrm{ChainComp}(\Gamma, t)$. For a partition of the unary letters occurring in $t_1$ into disjoint sets $\Gamma_1, \Gamma_2$ with that union, let $t_2 = \mathrm{PartComp}(\Gamma_1, \Gamma_2, t_1)$, let $\Gamma_0$ be the set of constants occurring in $t_2$ and $\Gamma_{\ge 1}$ the set of its other letters, and put

$$
\mathrm{TreeComp}(t; \Gamma_1, \Gamma_2) = \mathrm{LeafComp}(\Gamma_{\ge 1}, \Gamma_0, t_2).
$$

## Depends on

- [Ground terms](gterm.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "Context Unification is in PSPACE", ICALP 2014, LNCS 8573, 244–255 (2014), https://doi.org/10.1007/978-3-662-43951-7_21; read as arXiv:1310.4367v2, https://arxiv.org/abs/1310.4367v2, Section 2.2 ("Local compression of trees") and Section 2.2.1 ("Parallel compressions") with Algorithms 1–4
