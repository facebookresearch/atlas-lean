# Dasgupta-Maskin robustness of majority rule

Among voting rules that are Paretian, anonymous, neutral and independent of irrelevant alternatives, majority rule yields transitive outcomes on the widest class of preference domains: on every domain where such a rule works, majority works too.

**Setting.** Let $X$ be finite with $|X|\ge 3$ and let voters form the continuum $[0,1]$ with Lebesgue measure $\mu$. A domain $D$ is a set of linear orders on $X$; a profile over $D$ is a measurable assignment of orders in $D$ to voters. A profile is *generic* if no pair is tied, that is $\mu\{i : x\succ_i y\}\ne 1/2$ for all $x\ne y$. *Majority rule* ranks $x$ above $y$ iff

$$
\mu\{i\in[0,1] : x\succ_i y\}>\tfrac12 .
$$

A profile is *regular for* a finite exceptional set $E\subset(0,1)$ if every pairwise support proportion lies outside $E$. A rule *works well* on a domain if it satisfies Pareto, anonymity, neutrality and IIA there and there is one finite exceptional set $E\subset(0,1)$, fixed for the rule and not chosen anew for each profile, such that the rule is decisive on every nonempty agenda at every profile over the domain that is regular for $E$. For majority the exceptional set is $\{1/2\}$. The proportions $0$ and $1$ are never exceptional: otherwise a rule that ranks only unanimous pairs would work well, vacuously, on every domain in which some pair is ranked alike by all orders.

**Theorem (Dasgupta and Maskin 2008).** If $F$ works well on a domain, majority works well there too. If majority works well on a domain and, for every finite set $E\subset(0,1)$, $F$ orders some untied pair against majority at a profile over that domain that is regular for $E$, there exists a domain on which majority works well and $F$ does not.

## Expansion

- Characterize the domains on which majority rule works well by a Sen-type restriction on every triple of the support.
- Show that a rule satisfying Pareto, anonymity, neutrality and IIA which works well on a domain forces that domain to satisfy the same triple restriction.
- Take a rule that, for every finite exceptional set, orders some untied pair against majority at a profile regular for that set. That it differs from majority is not enough, since the difference may concern finitely many support proportions only, and these can be put into the exceptional set. Build a domain on which majority is transitive at generic profiles but the other rule does not work well; if that rule already violates one of the axioms there, no cycle is needed.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Dasgupta and Maskin (2008), On the robustness of majority rule, Journal of the European Economic Association 6, 949-973](https://doi.org/10.1162/jeea.2008.6.5.949)
