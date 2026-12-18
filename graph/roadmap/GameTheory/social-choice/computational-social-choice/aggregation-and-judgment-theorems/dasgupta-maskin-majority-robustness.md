# Dasgupta-Maskin robustness of majority rule

Among voting rules that are Paretian, anonymous, neutral and independent of irrelevant alternatives, majority rule yields transitive outcomes on the widest class of preference domains: on every domain where such a rule works, majority works too.

**Setting.** Let $X$ be finite with $|X|\ge 3$ and let voters form the continuum $[0,1]$ with Lebesgue measure $\mu$. A domain $D$ is a set of linear orders on $X$; a profile over $D$ is a measurable assignment of orders in $D$ to voters. A profile is *generic* if no pair is tied, that is $\mu\{i : x\succ_i y\}\ne 1/2$ for all $x\ne y$. *Majority rule* ranks $x$ above $y$ iff

$$
\mu\{i\in[0,1] : x\succ_i y\}>\tfrac12 .
$$

A profile is *regular for* a finite exceptional set $E$ if every pairwise support proportion lies outside $E$. A rule *works well* on a domain if it satisfies Pareto, anonymity, neutrality and IIA there and is decisive on every nonempty agenda at every profile regular for some finite exceptional set. For majority the exceptional set is $\{1/2\}$.

**Theorem (Dasgupta and Maskin 2008).** If $F$ works well on a domain, majority works well there too. If majority works well on a domain and $F$ disagrees with majority at a profile in that domain regular for $F$'s exceptional set, there exists a domain on which majority works well and $F$ does not.

## Expansion

- Characterize the domains on which majority rule works well by a Sen-type restriction on every triple of the support.
- Show that a rule satisfying Pareto, anonymity, neutrality and IIA which works well on a domain forces that domain to satisfy the same triple restriction.
- For a rule distinct from majority, locate a pair and a generic profile where it departs from majority and build a domain on which majority is transitive but the rule cycles.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dasgupta and Maskin (2008), On the robustness of majority rule, Journal of the European Economic Association 6, 949-973](https://doi.org/10.1162/jeea.2008.6.5.949)
