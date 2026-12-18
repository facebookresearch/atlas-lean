# $S_{a,b}$ lies in $\mathbb{Z}_{(p)}$ for $p \in \Delta_{a,b}$, and in $\lbrack -2, 2 \rbrack$ when $\infty \in \Delta_{a,b}$

**$S_{a,b}$ lies in $\mathbb{Z}_{(p)}$ for $p \in \Delta_{a,b}$, and in $[-2, 2]$ when
$\infty \in \Delta_{a,b}$.** Let $a, b \in \mathbb{Q}^\times$. Every
$s \in S_{a,b}$ satisfies $|s|_p \le 1$ for every prime $p \in \Delta_{a,b}$, and
$s \in [-2, 2]$ when $a < 0$ and $b < 0$, that is, when $\infty \in \Delta_{a,b}$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`).

The proof: $s \in S_{a,b}(\mathbb{Q}_p) \subseteq \mathbb{Z}_p$ for $p \in \Delta_{a,b}$
(`Rat.reducedTraceSet_subset_range_coe`, Fact (b)), and $s \in S_{a,b}(\mathbb{R}) = [-2, 2]$
when $a, b < 0$ (`Rat.mem_reducedTraceSet_iff`, Facts (c) and (e)).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), proof of Proposition 6, p. 6: "(b) and (c) immediately give the inclusion $T_{a,b} \subseteq \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$."
