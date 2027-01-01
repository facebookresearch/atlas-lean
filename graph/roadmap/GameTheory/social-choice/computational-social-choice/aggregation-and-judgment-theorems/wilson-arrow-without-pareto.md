# Wilson's theorem without the Pareto principle

Dropping the Pareto principle from Arrow's theorem leaves only three kinds of independent, non-imposed rules: the rule declaring everything socially indifferent, a dictatorship, and an inverse dictatorship that reverses one voter's strict preferences.

**Setting.** Let $N$ be a finite nonempty set of voters and $X$ a set with $|X|\ge 3$. A social welfare function $F$ maps every profile $R\in\mathcal R(X)^N$ of weak orders to a weak order $F(R)$ with strict part $P$ and satisfies IIA. $F$ is *non-imposed* if for every ordered pair $(x,y)$ of distinct alternatives there is a profile $R$ with $x\,F(R)\,y$.

**Theorem (Wilson 1972).** Under these conditions exactly one of the following holds:

1. $F$ is *null*: $x\,F(R)\,y$ and $y\,F(R)\,x$ for every profile and all $x,y$;
2. $F$ is *dictatorial*: there is $d\in N$ with $x\,P_d\,y\Rightarrow x\,P\,y$ for all profiles and $x,y$;
3. $F$ is *inversely dictatorial*: there is $d\in N$ with

    $$
    x\,P_d\,y\ \Longrightarrow\ y\,P\,x \quad\text{for all profiles and } x,y\in X.
    $$

Adding weak Pareto excludes the first and third cases and recovers Arrow's theorem.

## Expansion

- Using IIA and non-imposition, show that on each pair the social ranking is either constant indifference or tied, monotonically or inversely, to some coalition's strict preferences.
- Propagate across pairs through triples: either the social relation is null on every pair or every pair has a nonnull rule.
- In the nonnull case, show decisive or inversely decisive coalitions for one pair are so for all pairs, and that they form an ultrafilter on the finite N.
- Conclude the generator is a dictator or an inverse dictator.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Wilson (1972), Social choice theory without the Pareto principle, Journal of Economic Theory 5, 478-486](https://doi.org/10.1016/0022-0531(72)90051-8)
