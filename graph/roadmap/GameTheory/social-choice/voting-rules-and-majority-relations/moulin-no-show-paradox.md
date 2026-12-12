# Moulin: Condorcet-consistent rules violate participation

With at least four alternatives, every single-valued Condorcet-consistent voting rule on variable electorates violates participation: some voter obtains a strictly better outcome by abstaining than by voting sincerely.

**Theorem (Moulin, 1988).** Let $A$ be a finite set of alternatives with $|A| \ge 4$, and let $f$ assign a single alternative $f(\pi) \in A$ to every profile $\pi$ of strict rankings of $A$ held by a finite nonempty electorate. $f$ is *Condorcet-consistent* if, whenever some alternative is preferred to each other alternative by a strict majority of the voters of $\pi$, $f(\pi)$ is that alternative. $f$ satisfies *participation* if for every profile $\pi$ with at least two voters and every voter $i$ of $\pi$, voter $i$ ranks $f(\pi)$ at least as high as $f(\pi - i)$, where $\pi - i$ is the profile of the remaining voters, which has one voter fewer. Then no Condorcet-consistent $f$ satisfies participation: there are a profile $\pi$ and a voter $i$ of $\pi$ who strictly prefers $f(\pi - i)$ to $f(\pi)$.

The source's construction uses electorates of at most $25$ voters, so the violation occurs at a pair of profiles with $n$ and $n - 1$ voters for some $n \le 25$; the conclusion therefore already holds for rules that are only defined on electorates of at most $25$ voters.

## Expansion

The proof is a construction: an explicit family of profiles on four alternatives, built from blocks of voters with prescribed rankings. Participation, applied each time one voter is added, restricts the outcome of the enlarged profile to alternatives that the added voter ranks at least as high as the previous outcome, and Condorcet consistency fixes the outcome at the profiles of the family that have a strict Condorcet winner. Following these constraints through the family yields a profile at which no outcome is allowed, a contradiction.

Key unstated prerequisites needed before this node is ready for formalization:

- Profiles on variable finite electorates, removal of one voter, and strict pairwise majorities.
- Single-valued Condorcet consistency and the participation axiom.
- The source's explicit family of profiles with at most $25$ voters and the case analysis on outcomes.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hervé Moulin, "Condorcet's principle implies the no show paradox", Journal of Economic Theory 45(1) (1988), 53–64, [https://doi.org/10.1016/0022-0531%2888%2990253-0](https://doi.org/10.1016/0022-0531%2888%2990253-0) (main theorem).
