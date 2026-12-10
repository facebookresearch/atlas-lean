# Quadrant tiling reduces to non-instance checking in role-minimizing ALC

Let $P=(T,H,V)$ be a quadrant tiling instance. Use distinct role names $x,y$, distinct concept names $A_t$ for $t\in T$, and three more concept names $N,B,D$. The ALC TBox $\mathcal T_P$ consists of the following inclusions (with $E\sqsupseteq F$ denoting $F\sqsubseteq E$):

$$
\begin{aligned}
\top &\sqsubseteq \exists x.\top\sqcap\exists y.\top,\\
\top &\sqsubseteq \bigsqcup_{t\in T}\left(A_t\sqcap\bigsqcap_{t'\in T,\;t'\ne t}\neg A_{t'}\right),\\
\top &\sqsubseteq \left(\bigsqcap_{t\in T}\left(A_t\to\bigsqcup_{(t,t')\in H}\forall x.A_{t'}\right)\right)
\sqcap\left(\bigsqcap_{t\in T}\left(A_t\to\bigsqcup_{(t,t')\in V}\forall y.A_{t'}\right)\right),\\
\top &\sqsubseteq N\sqcup(\exists x.\exists y.B\sqcap\exists y.\exists x.\neg B),\\
\neg N &\sqsubseteq D,\\
D &\sqsupseteq (\exists x.D\sqcup\exists y.D),\\
D &\sqsubseteq (\forall x.D\sqcap\forall y.D).
\end{aligned}
$$

Use parallel circumscription ($\prec=\varnothing$), with no fixed names, varying $B,D$, and minimizing the remaining names of the construction. For an individual name $a$, the cKB $\mathrm{Circ}_{CP}(\mathcal T_P,\varnothing)$ has a model with $a^{\mathcal I}\notin D^{\mathcal I}$ if and only if $P$ has a solution (Lemma 27).

## Depends on

- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [TBox](../../../alc-description-logic/tbox.md)

## Proof depends on

None.

## Proof sketch

A tiling gives the two successor relations on the quadrant and the tile predicates $A_t$. In that model the two successor paths commute, $N$ is full and $D$ is empty. The totality and tile axioms prevent the successor relations and tile predicates from shrinking, and commutation prevents $N$ from shrinking.

Conversely, start at $a^{\mathcal I}\notin D^{\mathcal I}$. The last three inclusions keep the component reached by travelling along $x,y$ in either direction inside $N^{\mathcal I}$. If the two orders of a grid step end at distinct points, the proof separates the endpoints using the varying $B$, makes $D$ full, and deletes the common starting point from $N$. This contradicts minimality. The proof constructs a grid map by induction on $i+j$ and reads off the $A_t$ label at each point.

## Expansion

Isolate the local commutation argument for the component containing the chosen individual, and the grid-map construction from total successors with commuting squares, as proof prerequisites.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §6.2, equations (66)–(72) and Lemma 27, pp. 751–752.
