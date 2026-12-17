# Koenigsmann's Proposition 6, over the places of $\Delta_{a,b}$

For
$a, b \in \mathbb{Q}^\times$,
$S_{a,b} + S_{a,b} = \bigcap_{v \in \Delta_{a,b}} \mathbb{Z}_{(v)}$, with
$\Delta_{a,b}$ = `Rat.quaternionNonsplitPlaces a b` and
$\mathbb{Z}_{(v)}$ = `Rat.koenigsmannIntegralAtPlace v`; the intersection over the empty set is
$\mathbb{Q}$ (`Set.iInter` over an empty index).

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, read in the preprint arXiv:1011.3424v2 [math.NT] (13 Nov 2013), Proposition 6, p. 5: "For any $a, b \in \mathbb{Q}^\times$, $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, where $\mathbb{Z}_{(\infty)} := \{x \in \mathbb{Q} \mid -4 \le x \le 4\}$."
