# Sen-Pattanaik extremal restriction theorem

For strict preferences and odd electorates, majority decision has a winner on every finite nonempty menu exactly when no three alternatives occur in all three cyclic orders. Extremal restriction, by which everyone who prefers $z$ to $x$ must rank $z>y>x$ as soon as the order $x>y>z$ occurs, is sufficient for this but not necessary; for weak orders in general it is exactly the condition under which the majority relation, ties included, is transitive for electorates of every size.

**Setting.** Let $X$ be a set of alternatives with $|X|\ge 3$ and let $D$ be a nonempty set of weak orders on $X$. For a finite set $N$ of voters and a profile $R\in D^N$, let $R_M$ be the majority relation ($x\,R_M\,y$ iff at least as many voters strictly prefer $x$ to $y$ as the converse). For a finite nonempty $S\subseteq X$ the *majority choice set* is

$$
C(S,R)=\{x\in S : x\,R_M\,y \text{ for all } y\in S\}.
$$

**Definition (extremal restriction).** $D$ satisfies *extremal restriction* on a triple $\{x,y,z\}$ if, whenever some $R\in D$ has $x\,P\,y\,P\,z$, every $R'\in D$ with $z\,P'\,x$ satisfies $z\,P'\,y\,P'\,x$.

**Theorem (strict preferences and odd electorates).** Suppose $D$ consists of linear orders. Every odd finite electorate with preferences in $D$ has a majority winner on every finite nonempty menu if and only if, for every ordered triple of distinct alternatives $(x,y,z)$, the restrictions of $D$ do not contain all three orders $x>y>z$, $y>z>x$, and $z>x>y$. If all three occur, one voter of each type gives a cycle. Otherwise, a majority cycle on a triple would require all three types: without $x>y>z$, for example, the groups supporting $x>y$ and $y>z$ are disjoint. An acyclic tournament has a top alternative.

**Extremal restriction is sufficient, not necessary.** If $x>y>z$ occurs, extremal restriction excludes $y>z>x$, so the three cyclic orders never occur together. The converse fails: the two orders $a>b>c$ and $c>a>b$ violate extremal restriction, yet in every odd electorate with these two orders one of them has a majority, and its best alternative on any menu is the majority winner.

**Extremal restriction and transitivity.** Let $D$ be any domain of weak orders as in the setting. The majority relation $R_M$ is transitive for every finite electorate, of odd or even size, with preferences in $D$ if and only if $D$ satisfies extremal restriction on every triple. In that case every such electorate has a nonempty majority choice set on every finite nonempty menu.

## Expansion

- The strict orders of a triple form two cycles, $x>y>z$, $y>z>x$, $z>x>y$ and the three reversed orders. Show that if at least one order of each cycle is missing on a triple, no odd electorate with strict preferences has a majority cycle on it: the groups supporting two of the comparisons in the cycle are disjoint.
- Extend from triples to finite nonempty menus: the majority relation of an odd electorate is a tournament, and a tournament without cyclic triples is transitive, so it has a top alternative.
- For necessity, take one voter of each of the three orders of a cycle: the strict majority relation cycles on the triple.
- Conclude that the choice set of that triple is empty for the constructed profile.
- Check that extremal restriction implies the condition and that the two-order example shows it is not implied by it.
- For transitivity, sufficiency: let $m(a,b)$ be the number of voters with $a>b$ minus the number of voters with $b>a$. If $R_M$ is not transitive, there are distinct $a,b,c$ for which $m(a,b)$, $m(b,c)$ and $m(c,a)$ are nonnegative and one of them is positive. In the sum of these three margins a voter who ranks the triple with a tie counts $0$, a voter with one of the strict orders $a>b>c$, $b>c>a$, $c>a>b$ counts $+1$, and a voter with one of the other three strict orders counts $-1$. The sum is positive, so one of the first three orders occurs; rotate the names so that it is $a>b>c$. By extremal restriction every voter with $c>a$ then has $c>b>a$, so nobody has $b>c>a$ or $c>a>b$. Since $m(c,a)\ge0$, at least as many voters have $c>b>a$ as have $a>b>c$, and the sum is at most $0$, a contradiction.
- For transitivity, necessity: suppose that $a>b>c$ occurs together with an order that has $c>a$ but is not $c>b>a$, and take one voter of each kind. Then $a$ and $c$ tie. If the second voter ranks $b$ above $c$ or level with it, $a$ and $b$ tie as well and $b$ strictly beats $c$. If the second voter ranks $b$ level with $a$ or below it, $b$ and $c$ tie and $a$ strictly beats $b$. In both cases $R_M$ is not transitive.
- $R_M$ is complete, so when it is transitive it has a best element on every finite nonempty menu.

## Depends on

None.

## Proof depends on

- [Value-restricted preference profile](value-restricted-profile.md)

## Sources

- [Sen and Pattanaik (1969), Necessary and sufficient conditions for rational choice under majority decision, Journal of Economic Theory 1, 178-202](https://doi.org/10.1016/0022-0531(69)90020-9)
