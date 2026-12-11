# Koenigsmann's Proposition 6

For $a, b \in \mathbb{Q}^\times$,

$$T_{a,b} = S_{a,b} + S_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)},$$

where $\mathbb{Z}_{(\infty)} = [-4, 4] \cap \mathbb{Q}$ and the empty intersection is $\mathbb{Q}$.

The intersection is stated as `Rat.integralAtPrimes` of the primes of $\Delta_{a,b}$
(`Rat.quaternionRamifiedPrimes a b`), intersected with $[-4, 4]$ exactly when
$\infty \in \Delta_{a,b}$, that is, when $a < 0$ and $b < 0$
(`Rat.top_mem_quaternionNonsplitPlaces_iff`). `Rat.reducedTraceSet_add_reducedTraceSet_eq_iInter`
is the same statement as an intersection over `Rat.quaternionNonsplitPlaces a b`.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any $a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where $\mathbb{Z}_{(\infty)} := \{x \in \mathbb{Q} \mid -4 \le x \le 4\}$", with the convention, p. 5: "Given an empty collection of subsets of $\mathbb{Q}$, the intersection is $\mathbb{Q}$." Here $T_{a,b} := S_{a,b} + S_{a,b}$ (Definition 4, p. 4).
