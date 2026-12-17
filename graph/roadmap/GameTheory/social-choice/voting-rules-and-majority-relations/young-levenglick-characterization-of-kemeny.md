# Young–Levenglick: characterization of the Kemeny rule

Kemeny's rule is the only preference function on variable electorates that is neutral, consistent and Condorcet in Young and Levenglick's sense, which constrains adjacent pairs in the consensus orders both for strict majorities and for exact majority ties.

**Theorem (Young and Levenglick, 1978).** Let $A = \{a_1, \dots, a_m\}$ be a finite set of alternatives and $L(A)$ the set of linear orders of $A$, written $(a_{i_1}, \dots, a_{i_m})$ from most to least preferred. A *profile* on a finite electorate assigns an order in $L(A)$ to each voter; $n_{ij}(\phi)$ is the number of voters of $\phi$ preferring $a_i$ to $a_j$ minus the number preferring $a_j$ to $a_i$, and $\phi + \phi'$ is the union of profiles on disjoint electorates. A *preference function* (PF) $f$ assigns to every profile $\phi$ a nonempty set $f(\phi) \subseteq L(A)$ of consensus orders. $f$ is *neutral* if it is symmetric in its treatment of alternatives, and *consistent* if for profiles $\phi, \phi'$ on disjoint electorates with $f(\phi) \cap f(\phi') \ne \emptyset$ one has $f(\phi + \phi') = f(\phi) \cap f(\phi')$. $f$ is *Condorcet* if for every profile $\phi$ and all $i \ne j$:

1. if $n_{ij}(\phi) > 0$, then no order in $f(\phi)$ has $a_j$ immediately before $a_i$;
2. if $n_{ij}(\phi) = 0$, then an order with $a_i$ immediately before $a_j$ lies in $f(\phi)$ if and only if the order obtained by exchanging these two adjacent alternatives lies in $f(\phi)$.

*Kemeny's rule* $K$ selects the orders that maximize the total number of pairwise agreements with the voters, equivalently minimize the total Kendall distance to them. Then $K$ is the unique PF that is neutral, consistent and Condorcet. More strongly, call $f$ *quasi-Condorcet* if for every $\phi$ and every alternative $a_i$ with $n_{ij}(\phi) = 0$ for all $j \ne i$, exchanging $a_i$ with an adjacent alternative preserves membership in $f(\phi)$; then the only neutral, consistent, quasi-Condorcet PFs are the trivial PF $T(\phi) = L(A)$, Kemeny's rule $K$, and its dual $-K$, which reverses every order of $K$.

Condition 2 cannot be dropped. Selecting, among the Kemeny orders, those whose top alternative has the largest Borda score is neutral, consistent and satisfies condition 1, since both criteria are sums over voters, but it differs from $K$: with pairwise margins $n(a, b) = 4$, $n(b, c) = 2$ and $n(c, a) = 2$, the orders $(a, b, c)$ and $(c, a, b)$ are both Kemeny orders, and only the first survives, because $a$ has the larger Borda score.

## Expansion

Kemeny's rule depends on a profile only through its skew-symmetric margin matrix $X^\phi = (n_{ij}(\phi))$, and it is consistent because its objective is additive over disjoint electorates. For the uniqueness statement the source first shows that a neutral, consistent, quasi-Condorcet PF depends only on $X^\phi$ and extends uniquely to the rational skew-symmetric matrices as a neutral, consistent, quasi-Condorcet function (Lemma 1), where consistency makes the set of matrices for which a given order is selected convex; a separation argument for convex sets, together with neutrality and the quasi-Condorcet condition on adjacent transpositions, forces these regions to be those of $T$, $K$ or $-K$. Among these three only $K$ is Condorcet once $m \ge 2$. Profiles realizing prescribed margin matrices exist by McGarvey's construction: two voters per decided pair give margin $2$ on that pair and $0$ elsewhere, so every skew-symmetric matrix with even integer entries is a margin matrix.

Key unstated prerequisites needed before this node is ready for formalization:

- Profiles on variable finite electorates, margin matrices, and preference functions with neutrality and consistency.
- The two-part Condorcet condition on adjacent pairs and the quasi-Condorcet condition.
- Kemeny's rule and its additivity over disjoint electorates.
- Realization of even skew-symmetric matrices as margin matrices, and the separation theorem for convex sets.

## Depends on

- [Kemeny rankings maximize agreement](kemeny-agreement-and-reinforcement/is-kemeny-ranking-iff-forall-kemeny-agre.md)

## Proof depends on

- [Kemeny rankings maximize agreement](kemeny-agreement-and-reinforcement/is-kemeny-ranking-iff-forall-kemeny-agre.md)
- [McGarvey realization](mcgarvey-realization-of-tournaments-with-ties/exists-profile-net-preference-eq-of-beat.md)

## Sources

- H. Peyton Young and Arthur Levenglick, "A consistent extension of Condorcet's election principle", SIAM Journal on Applied Mathematics 35(2) (1978), 285–300, [https://doi.org/10.1137/0135023](https://doi.org/10.1137/0135023) (main theorem; locators on the next bullet).
- H. Peyton Young and Arthur Levenglick, "A consistent extension of Condorcet's election principle", IIASA Research Report RR-77-15 (1977), [http://pure.iiasa.ac.at/id/eprint/700/1/RR-77-015.pdf](http://pure.iiasa.ac.at/id/eprint/700/1/RR-77-015.pdf) (consistency in Section 2; the Condorcet conditions (6)–(7) and the quasi-Condorcet condition in Section 3; Theorem 3, statement (26) and Lemma 1 in Section 6).
