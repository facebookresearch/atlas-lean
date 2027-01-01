# No monotone impartial nomination rule excludes no one and is negatively unanimous

For every finite set $N$ of agents with $|N| \ge 2$, no nomination rule $\phi : N^N_- \to N$ satisfies impartiality, no exclusion, negative unanimity and monotonicity.

## Proof sketch

Impartiality, no exclusion and monotonicity together imply positive unanimity. Let $x$ and $i$ satisfy $s_i(x) = n - 1$, and by no exclusion pick $y$ with $\phi(y) = i$. Changing, one at a time, the nomination of each agent $j \ne i$ to $i$ keeps $i$ the winner by monotonicity, and ends at the profile $z$ in which every $j \ne i$ nominates $i$ and $i$ nominates $y_i$. The profile $x$ differs from $z$ at most in $i$'s own nomination, so $\phi(x) = i$ by impartiality. A rule with all four properties would therefore satisfy impartiality and both unanimity axioms, which no nomination rule does.

## Depends on

- [Nomination rules](nomination-rule.md)
- [Impartiality of a nomination rule](impartiality.md)
- [No exclusion by a nomination rule](no-exclusion.md)
- [Negative unanimity of a nomination rule](negative-unanimity.md)
- [Monotonicity of a nomination rule](monotonicity.md)

## Proof depends on

- [Positive unanimity of a nomination rule](positive-unanimity.md)
- [No impartial nomination rule satisfies both unanimity axioms](no-impartial-rule-satisfies-both-unanimities.md)

## Remarks

The source records the implication used in the first step for monotone impartial rules (Section 1.2, p. 176) and derives the statement from Theorem 4; the step-by-step derivation above is not printed there.

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>. Corollary 1 (Section 3, p. 186).
