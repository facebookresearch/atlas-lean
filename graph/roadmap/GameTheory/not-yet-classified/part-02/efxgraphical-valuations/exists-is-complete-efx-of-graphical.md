# EFX allocations exist for graphical valuations

Let there be finitely many agents, and let
the goods form the finite edge set $E$ of a graph without loops or parallel edges whose vertices are
the agents: each good $e$ has two distinct endpoints, and no two goods have the same endpoints. Let
each agent $i$ have a monotone valuation $v_i : 2^E \to \mathbb{R}_{\ge 0}$ with
$v_i(\emptyset) = 0$ for which every edge not incident to $i$ is irrelevant:
$v_i(S \cup \{e\}) = v_i(S)$ for all $S \subseteq E$ and every edge $e$ with $i \notin e$. Then a
complete EFX allocation exists: an allocation $X$ of all the goods with
$v_i(X_i) \ge v_i(X_j \setminus \{g\})$ for all agents $i, j$ and goods $g \in X_j$.

## Sources

- G. Christodoulou, A. Fiat, E. Koutsoupias and A. Sgouritsa, *Envy-freeness up to any good allocations on graphs*, Mathematics of Operations Research (2026), doi:10.1287/moor.2025.0915; *Fair allocation in graphs*, Proceedings of the 24th ACM Conference on Economics and Computation (EC 2023); numbering of the authors' version *EFX Allocations on Graphs* of 15 March 2025 (the version read), <http://www.cs.ox.ac.uk/people/elias.koutsoupias/Personal/Papers/fair-allocations-on-graphs.pdf>: §4, Theorem 3, Algorithms 1 and 2, Lemmas 4, 5, 9, 11, 12 and 13 and Claims 6–8 and 10 (pp. 6–13), stated there for monotone valuations $v_i : 2^E \to \mathbb{R}_+$ that need not vanish at the empty set.
