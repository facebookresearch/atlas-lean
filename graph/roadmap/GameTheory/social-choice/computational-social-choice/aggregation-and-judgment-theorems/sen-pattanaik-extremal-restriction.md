# Sen-Pattanaik extremal restriction theorem

Majority decision selects a nonempty set of best alternatives from every finite menu, for every profile drawn from a domain, exactly when each triple satisfies extremal restriction: opposite strict rankings of two alternatives must place them at the two extremes.

**Setting.** Let $X$ be a set of alternatives with $|X|\ge 3$ and let $D$ be a nonempty set of weak orders on $X$. For a finite set $N$ of voters and a profile $R\in D^N$, let $R_M$ be the majority relation ($x\,R_M\,y$ iff at least as many voters strictly prefer $x$ to $y$ as the converse). For a finite nonempty $S\subseteq X$ the *majority choice set* is

$$
C(S,R)=\{x\in S : x\,R_M\,y \text{ for all } y\in S\}.
$$

**Definition (extremal restriction).** $D$ satisfies *extremal restriction* on a triple $\{x,y,z\}$ if, whenever some $R\in D$ has $x\,P\,y\,P\,z$, every $R'\in D$ with $z\,P'\,x$ satisfies $z\,P'\,y\,P'\,x$.

**Theorem (strict preferences and odd electorates).** Suppose $D$ consists of linear orders. Every odd finite electorate with preferences in $D$ has a majority winner on every finite nonempty menu if and only if, for every ordered triple of distinct alternatives $(x,y,z)$, the restrictions of $D$ do not contain all three orders $x>y>z$, $y>z>x$, and $z>x>y$. If all three occur, one voter of each type gives a cycle. Otherwise, a majority cycle on a triple would require all three types: without $x>y>z$, for example, the groups supporting $x>y$ and $y>z$ are disjoint. An acyclic tournament has a top alternative.

## Expansion

- Show that extremal restriction rules out majority cycles of strict preference on every triple, for every electorate size.
- Extend from triples to arbitrary finite subsets: a finite set with no majority-maximal element contains a strict majority cycle whose shortest version yields a triple violating the condition.
- For necessity, given a triple violating extremal restriction, choose numbers of voters holding the offending orderings so that the strict majority relation cycles on that triple.
- Conclude that the choice set of that triple is empty for the constructed profile.

## Depends on

None.

## Proof depends on

- [Value-restricted preference profile](value-restricted-profile.md)

## Sources

- [Sen and Pattanaik (1969), Necessary and sufficient conditions for rational choice under majority decision, Journal of Economic Theory 1, 178-202](https://doi.org/10.1016/0022-0531(69)90020-9)
