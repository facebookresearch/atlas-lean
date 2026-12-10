# Deck transformation groups

- [Monodromy deck smul](monodromy-deck-smul.md)
- [Deck eq of smul eq](deck-eq-of-smul-eq.md)
- [Is Quotient Covering Map deck](is-quotient-covering-map-deck.md)
- [Is Quotient Covering Map deck iff](is-quotient-covering-map-deck-iff.md)

## Monodromy and the subgroups `p_* π₁(E, e)`

- [Mem range map Of Eq iff monodromy eq](mem-range-map-of-eq-iff-monodromy-eq.md)
- [Exists monodromy eq](exists-monodromy-eq.md)
- [Exists deck smul eq iff](exists-deck-smul-eq-iff.md)
- [Forall exists deck smul eq iff normal](forall-exists-deck-smul-eq-iff-normal.md)

## Universal coverings

- [Exists deck smul eq](exists-deck-smul-eq.md)

## Fundamental groups and deck groups

- [Is Quotient Covering Map deck of normal](is-quotient-covering-map-deck-of-normal.md)
- [Quotient Range Mul Equiv Deck](quotient-range-mul-equiv-deck.md)
- [Quotient Range Mul Equiv Deck mk smul](quotient-range-mul-equiv-deck-mk-smul.md)
- [Is Quotient Covering Map deck of simply Connected Space](is-quotient-covering-map-deck-of-simply.md)
- [Fundamental Group Mul Equiv Deck](fundamental-group-mul-equiv-deck.md)
- [Fundamental Group Mul Equiv Deck smul](fundamental-group-mul-equiv-deck-smul.md)

## Expansion

Derived here, not stated by the cited sources: a transitive subgroup need not be the full deck group. Take the fibre product of two copies of $z\mapsto z^2$ on the unit circle. Its points satisfy $w^2=z^2$, so it consists of two circles, $w=z$ and $w=-z$, each projecting by $(z,w)\mapsto z^2$. Changing the two coordinate signs independently gives an abelian group of order four acting transitively on each fibre.

On each circle a deck transformation must send $z$ to $z$ or $-z$: their ratio is continuous with values in $\{1,-1\}$. One can flip just the first circle and fix the second pointwise. Swapping the circles conjugates that flip to the flip on the second. Either permutation and either sign on each circle work, so the full deck group is $(C_2\times C_2)\rtimes C_2$ with the two factors interchanged: the dihedral group of order eight. For a covering $p\colon X\to B$ whose total space is connected and locally path-connected, the deck group is isomorphic to the quotient of the normaliser of $p_*\pi_1(X,x)$ by that subgroup, for any $x\in X$ (Paulin, Corollary 2.36). This fibre product is disconnected, and its full deck group also contains maps that exchange the two components.

Connected **total spaces** also matter for the universal abelian cover, the quotient of a universal cover by the commutator subgroup of its deck group. Over a point it is one point. The two-point cover has full deck group $C_2$ and covers every connected cover of the point, but is not the universal abelian cover. Conversely, one point cannot cover two surjectively. The factor required here is a surjective covering map over the base, not just a map over it.

## Sources

- Frédéric Paulin, *Introduction topologique à la géométrie*, Université Paris-Saclay, 2025–2026: [Corollary 2.36, p. 58](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=58), for a covering $p\colon X\to B$ with $X$ connected and locally path-connected and for $x\in X$: $\operatorname{Aut}(p)$ is isomorphic to the quotient of the normaliser of $p_*\pi_1(X,x)$ by $p_*\pi_1(X,x)$; the [2026 midterm, Exercise I(2–3) and Exercise II(3), pp. 380–382](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=380), on fibre products of coverings and on the universal abelian cover; its [solution, p. 445](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=445), which proves the factorisation through a connected abelian cover.
