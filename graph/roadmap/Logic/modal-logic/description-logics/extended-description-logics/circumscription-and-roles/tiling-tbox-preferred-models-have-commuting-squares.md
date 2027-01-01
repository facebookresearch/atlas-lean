# Preferred models of the ALC tiling TBox that avoid D at an individual have commuting grid squares

Let $P=(T,H,V)$ be a quadrant tiling instance, with the TBox $\mathcal T_P$, its role names $x,y$, its concept names $N,D$ and the circumscription pattern $CP_P$ of the [ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md). Let $a$ be an individual name and let $\mathcal I$ be a model of the cKB $\mathrm{Circ}_{CP_P}(\mathcal T_P,\varnothing)$ with $a^{\mathcal I}\notin D^{\mathcal I}$. Call an element of $\Delta^{\mathcal I}$ *connected* to $a^{\mathcal I}$ if some finite path leads to it from $a^{\mathcal I}$, each step following an edge of $x^{\mathcal I}$ or of $y^{\mathcal I}$ in either direction. Then:

1. every element connected to $a^{\mathcal I}$ belongs to $N^{\mathcal I}$;
2. for every element $e$ connected to $a^{\mathcal I}$ and all $e_1,e_2,d,d'\in\Delta^{\mathcal I}$ with $(e,e_1)\in y^{\mathcal I}$, $(e_1,d)\in x^{\mathcal I}$, $(e,e_2)\in x^{\mathcal I}$ and $(e_2,d')\in y^{\mathcal I}$, we have $d=d'$.

## Depends on

- [The ALC tiling TBox for role-minimizing circumscription](alc-tiling-tbox-for-role-minimizing-circumscription.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Interpretation](../../../alc-description-logic/interpretation.md)

## Proof depends on

None.

## Proof sketch

The inclusion $\neg N\sqsubseteq D$ puts every element outside $N^{\mathcal I}$ into $D^{\mathcal I}$, and the last two inclusions of $\mathcal T_P$ make $D^{\mathcal I}$ closed under $x$- and $y$-edges in both directions. So an element connected to $a^{\mathcal I}$ but outside $N^{\mathcal I}$ would force $a^{\mathcal I}\in D^{\mathcal I}$; this gives the first claim. For the second, suppose $d\neq d'$. Change $\mathcal I$ only on $N$, $B$ and $D$: delete $e$ from $N$, put $d'$ into $B$ and take $d$ out of $B$, and let $D$ be the whole domain. The inclusions mentioning $D$ then hold trivially; at $e$ the second disjunct of the inclusion $\top\sqsubseteq N\sqcup(\exists x.\exists y.B\sqcap\exists y.\exists x.\neg B)$ now holds, every other connected element is still in $N$, and the change of $B$ does not affect elements not connected to $a^{\mathcal I}$. The new interpretation is thus a model of $\mathcal T_P$ that is smaller for the pattern, since only the minimized name $N$ shrank, which contradicts the minimality of $\mathcal I$.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, proof of Lemma 27, the step defining $\pi(i,j)$ for $i,j>0$ and the verification that the modified interpretation is a model of $\mathcal T_P$, pp. 751–752.
