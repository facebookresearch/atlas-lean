# Interval choice is strongly equivalent to interval boundedness

Let $\mathrm C_I$ choose a point of any nonempty closed interval in $[0,1]$ from an enumeration of its open complement. Let $\mathrm B_I$ choose a real between two ordered real endpoints given by one-sided names. Then $\mathrm B_I\equiv_{sW}\mathrm C_I$, including for singleton intervals.

## Proof sketch

For $\mathrm C_I\le_{sW}\mathrm B_I$, the proof uses the finite unions of complement intervals enumerated so far: how far they cover from $0$ gives lower approximations to the left endpoint, and how far they cover from $1$ gives upper approximations to the right endpoint. The starting bounds are $0$ and $1$. Any point between the resulting endpoints belongs to the given interval.

In the converse direction the proof uses $\mathrm B'_I$. Given left and right names $(q_i)$ and $(r_i)$ of $a$ and $b$, enumerate the parts of $[0,1]$ below the $q_i$ and above the $r_i$. Their union is $[0,1]\setminus[a,b]$. Interval choice returns a point of $[a,b]$; the normalization lemma handles arbitrary real endpoints.

## Depends on

- [Interval boundedness from one-sided names](interval-boundedness.md)
- [Closed choice and interval choice](closed-choice-and-interval-choice.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

- [Restricting interval boundedness to the open unit interval](normalizing-interval-boundedness.md)

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 3.1(3) (p. 12) and Proposition 3.6, first equivalence and its proof (pp. 14–15).
