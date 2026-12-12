# Impagliazzo–Paturi–Zane sparsification lemma

The sparsification lemma writes every k-CNF formula as a disjunction of subexponentially many k-CNF formulas with linearly many clauses, which makes exponential-time hypotheses robust under the number of clauses.

**Theorem (Impagliazzo–Paturi–Zane, 2001).** Represent a $k$-CNF formula on variables $x_1, \ldots, x_n$ as a set of clauses, each a set of at most $k$ literals on distinct variables. For every integer $k \ge 2$ and every $\varepsilon > 0$ there is a constant $C = C(k, \varepsilon)$ and an algorithm that, given a $k$-CNF formula $F$ on $n$ variables with $|F|$ clauses, outputs $k$-CNF formulas $F_1, \ldots, F_s$ on the same variables with $s \le 2^{\varepsilon n}$ such that the set of satisfying assignments of $F$ is the union of those of the $F_i$, each $F_i$ has at most $C n$ clauses, and the algorithm runs in time $2^{\varepsilon n} \cdot \mathrm{poly}(n + |F|)$.

## Expansion

A sunflower is a set of clauses $C_1, \ldots, C_\theta$ of the same size $j$ with a nonempty common heart $H = C_i \cap C_j$ ($i \ne j$) and pairwise disjoint petals $C_i \setminus H$. The algorithm searches, in a fixed order of clause sizes and heart sizes with thresholds $\theta_{j,h}$ depending on $k$, $\varepsilon$, the clause size $j$ and the heart size $h$, for a sunflower with nonempty heart, and branches. In the heart-true branch it replaces the sunflower by the single clause $H$ (some literal of $H$ is true). In the heart-false branch it adds the unit clause $\neg\ell$ for every literal $\ell \in H$, replaces each $C_i$ by its petal $C_i \setminus H$, deletes every clause containing some $\neg\ell$, and deletes the literals $\ell \in H$ from the remaining clauses. Because the unit clauses $\neg\ell$ are retained, the formula of this branch has exactly the satisfying assignments of the original formula that make every literal of $H$ false (for example, from $(x \vee a) \wedge (x \vee b)$ with heart $\{x\}$ the false branch is $\neg x \wedge a \wedge b$, not $a \wedge b$), and the solution set of a node is the union of those of its two children. Unit clauses are clauses of size one; since they mention distinct variables there are at most $n$ of them in any output formula, and later branching treats them like any other clause.

A branch stops when no sunflower meets the thresholds. To bound the number of clauses at a leaf, fix a literal $\ell$ and a size $j \ge 2$, and remove $\ell$ from the size-$j$ clauses containing it, obtaining a family of $(j-1)$-sets. A sunflower among these sets, with possibly empty core, corresponds to a sunflower among the original clauses whose heart contains $\ell$ and is therefore nonempty; so by the Erdős–Rado sunflower lemma the number of size-$j$ clauses containing $\ell$ is at most $(j-1)!\,(\theta - 1)^{j-1}$ for the relevant threshold $\theta$, a constant depending on $k$ and $\varepsilon$. Empty hearts never arise in this argument. Summing over the $2n$ literals and the sizes $j \le k$, and adding at most $n$ unit clauses, gives at most $C n$ clauses. A potential argument on the numbers of clauses of each size, using that the heart-false branch shrinks $\theta$ clauses at once and the heart-true branch strictly decreases a clause size, bounds the number of leaves by $2^{\varepsilon n}$ for suitable thresholds.

Key unstated prerequisites needed before this node is ready for formalization:

- Sunflowers with nonempty hearts among clauses of a fixed size, and the Erdős–Rado sunflower lemma.
- The branching invariant, including the retained unit clauses of the heart-false branch.
- The potential function and threshold choice bounding the number of branching leaves.

## Depends on

None.

## Proof depends on

- [Sunflower](../../../Combinatorics/extremal-set-theory/intersecting-families/sunflower-lemma/is-sunflower.md)

## Sources

- R. Impagliazzo, R. Paturi and F. Zane, "Which problems have strongly exponential complexity?", Journal of Computer and System Sciences 63(4) (2001), 512–530, [doi:10.1006/jcss.2001.1774](https://doi.org/10.1006/jcss.2001.1774) (the sparsification lemma, with the sunflower-based branching algorithm and its analysis, in the section on sparsification).
