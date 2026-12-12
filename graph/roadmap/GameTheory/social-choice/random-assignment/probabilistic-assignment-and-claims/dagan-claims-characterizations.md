# Dagan's characterizations of CEA and Talmud

The constrained equal awards rule is the only rule satisfying equal treatment of equals, claims truncation invariance and composition up; by duality and half-claims this also singles out the constrained equal losses and Talmud rules.

**Setting.** Division rules on [claims problems](claims-problem-and-rule.md) $(c,E)$ for a fixed finite $N$, $n\ge 2$, with $C=\sum_ic_i$; the rules CEA, CEL and Talmud are as in [Constrained equal awards, losses, and Talmud rules](talmud-cea-cel-rules.md). Axioms:

- claims truncation invariance: $R(c,E)=R(\min\{c,E\},E)$, truncating each claim at $E$;
- composition up: for $0\le E<E'\le C$, $R(c,E')=R(c,E)+R(c-R(c,E),E'-E)$;
- minimal rights first: $R(c,E)=m+R(c-m,E-\sum_im_i)$ with $m_i=\max\{E-\sum_{j\ne i}c_j,0\}$;
- composition down: for $0\le E<E'\le C$, $R(c,E)=R(R(c,E'),E)$.

**Theorem (Dagan 1996).**

1. CEA is the only rule satisfying equal treatment of equals, claims truncation invariance and composition up.
2. CEL is the only rule satisfying equal treatment of equals, minimal rights first and composition down.
3. Consequently the Talmud rule is the only self-dual rule $R$ such that, on problems with $E\le C/2$, $R(c,E)=S(c/2,E)$ for some rule $S$ satisfying the axioms of item 1.

## Expansion

- CEA satisfies the three axioms directly from its formula.
- For uniqueness, composition up builds the award path from small increments, truncation invariance makes small increments depend only on which claims are below the increment, and equal treatment forces equal increments.
- Item 2 follows by duality: each axiom of item 1 is dual to the corresponding axiom of item 2, and CEL is the dual of CEA.
- Item 3 combines item 1 at half-claims with self-duality, which determines the rule for $E\ge C/2$.

## Depends on

- [Constrained equal awards, losses, and Talmud rules](talmud-cea-cel-rules.md)
- [Claims problem and division rule](claims-problem-and-rule.md)

## Proof depends on

- [Constrained equal awards, losses, and Talmud rules](talmud-cea-cel-rules.md)

## Sources

- N. Dagan, New characterizations of old bankruptcy rules, Social Choice and Welfare 13 (1996), 51–59: [doi:10.1007/bf00179098](https://doi.org/10.1007/bf00179098).
