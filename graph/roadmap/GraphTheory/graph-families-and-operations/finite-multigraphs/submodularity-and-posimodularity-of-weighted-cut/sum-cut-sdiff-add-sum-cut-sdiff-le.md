# Posimodularity of weighted cuts of a multigraph

Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, and let
$z : E \to R$ take values $z_e \ge 0$ in an ordered additive commutative monoid $R$. For a finite
set $X \subseteq V$ let $z(\delta(X))$ be the sum of $z_e$ over the edges $e$ with exactly one
endpoint in $X$. Then for all finite sets $A, B \subseteq V$,
$z(\delta(A \setminus B)) + z(\delta(B \setminus A)) \le z(\delta(A)) + z(\delta(B))$.

## Sources

- D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the electronic edition on the authors' website (the version read): Lemma 11.22 (§11.3, p. 299), its second inequality, stated there for real weights $z_e \ge 0$ on the edges of an undirected graph.
