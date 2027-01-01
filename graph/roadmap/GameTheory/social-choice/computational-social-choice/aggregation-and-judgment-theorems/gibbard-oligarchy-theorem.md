# Gibbard's oligarchy theorem

If social preference only needs a transitive strict part, Arrow's conditions no longer force a dictator but still force an oligarchy: a fixed group that is decisive together and in which each member can block any strict social preference against them.

**Setting.** Let $N$ be a finite nonempty set of voters and $X$ a set of alternatives with $|X|\ge 3$. An aggregation rule $F$ assigns to each profile $R\in\mathcal R(X)^N$ of weak orders a reflexive complete relation $F(R)$ whose strict part $P$ is transitive. $F$ satisfies *weak Pareto* ($x\,P_i\,y$ for all $i$ implies $x\,P\,y$) and IIA. Oligarchies are as in [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md).

**Theorem (Gibbard 2014).** Every such $F$ is oligarchic: there is a unique nonempty coalition $O\subseteq N$ such that for all profiles and all $x,y\in X$,

$$
\bigl(x\,P_i\,y\ \forall i\in O\bigr)\Rightarrow x\,P\,y,\qquad \bigl(x\,P_i\,y \text{ for some } i\in O\bigr)\Rightarrow x\,F(R)\,y .
$$

If $|O|=1$ the rule is dictatorial; if $O=N$ every voter has a veto.

## Expansion

- Use quasi-transitivity and IIA to prove a field-expansion lemma: a coalition decisive for one ordered pair is decisive for every pair.
- Show decisive coalitions are closed under intersection, using a three-alternative profile and transitivity of strict social preference.
- Let O be the smallest decisive coalition (it exists since N is finite and decisive by weak Pareto) and show each member of O has a veto.
- Conclude O is an oligarchy and is unique.

## Depends on

- [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md)

## Proof depends on

- [Oligarchy and collegium of a decision rule](oligarchy-and-collegium.md)

## Sources

- [Gibbard (2014), Intransitive social indifference and the Arrow dilemma, Review of Economic Design 18, 3-10](https://doi.org/10.1007/s10058-014-0158-1)
