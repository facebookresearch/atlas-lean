# Two vertices of equal degree joined by a path of length three in $(2n+1)$-vertex graphs with at least $n^2 + n + 1$ edges, for $n \ge 600$

For every natural number $n \ge 600$, every simple graph on $\{0, \dots, 2n\}$ (with $2n + 1$ vertices) with at least $n^2 + n + 1$ edges has two distinct vertices of the same degree joined by a path of length $3$. That is, the proposition [Erdős Problem 816 for $n \ge 600$](equal-degree-path-three.md) holds.

## Remarks

The statement answers, for $n \ge 600$ and with at least $n^2 + n + 1$ edges, the question of Erdős and Hajnal that Chen and Ma state as their Problem 1, whether each $(2n+1)$-vertex graph with $n^2+n+1$ edges has two vertices of equal degree with a path of length three between them, and which they note is also Problem #816 of Thomas Bloom's Erdős problems collection (Section 1). Chen and Ma prove a stronger form, their **Theorem 2**: for $n \ge 600$, the complete bipartite graph $K_{n,n+1}$ is the only $(2n + 1)$-vertex graph with $n^2 + n$ or more edges in which no two vertices of equal degree have a path of length three between them (Section 1).

Liu and Zeng extend this to every $n \ge 2$ in their **Theorem 1.3**, with the same conclusion: for $n \ge 2$, $K_{n,n+1}$ is the only $(2n + 1)$-vertex graph with $n^2 + n$ or more edges in which no two vertices of equal degree have a path of length three between them (Section 1). The source is an unrefereed preprint.

The Erdős problems database gives Problem 816 the informal status "proved", last updated 2025-08-31, and the status "proved (Lean)", in `data/problems.yaml` of teorth/erdosproblems at commit 02368ba0fa7c1e29c219556884c88188788b342f. Its formal status, "Lean", links a Lean proof in plby/lean-proofs, at commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, of `erdos_816` of google-deepmind/formal-conjectures, which states the question for every $n \ge 2$ with exactly $n^2 + n + 1$ edges.

## Sources

- T. F. Bloom, Erdős Problems, Problem #816, https://www.erdosproblems.com/816; its database entry, `data/problems.yaml` at commit 02368ba0fa7c1e29c219556884c88188788b342f of teorth/erdosproblems, https://github.com/teorth/erdosproblems/blob/02368ba0fa7c1e29c219556884c88188788b342f/data/problems.yaml.
- The Lean proof that the database links: `erdos_816` in `src/latest/ErdosProblems/Erdos816.lean` of plby/lean-proofs at commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e, https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos816.lean; the statement it proves: `erdos_816` in `FormalConjectures/ErdosProblems/816.lean` of google-deepmind/formal-conjectures at commit 60d91e7626a9aab290836f66a790e92db6d35291, https://github.com/google-deepmind/formal-conjectures/blob/60d91e7626a9aab290836f66a790e92db6d35291/FormalConjectures/ErdosProblems/816.lean.
- K. Chen and J. Ma, "A problem of Erdős and Hajnal on paths with equal-degree endpoints", Journal of Combinatorial Theory, Series B 179 (2026), 1–18, https://doi.org/10.1016/j.jctb.2026.01.006. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:2503.19569v1.
- K. Chen and J. Ma, "A problem of Erdős and Hajnal on paths with equal-degree endpoints", arXiv:2503.19569v1 (2025), Section 1 (Problem 1 and Theorem 2), https://arxiv.org/abs/2503.19569v1.
- Z. Liu and Q. Zeng, "A complement of the Erdős-Hajnal problem on paths with equal-degree endpoints", arXiv:2505.00523v2 (2025), Section 1 (Theorem 1.3), https://arxiv.org/abs/2505.00523v2.
