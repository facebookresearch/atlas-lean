# Hylland-Zeckhauser impossibility of Bayesian group decision

A group that forms its probability only from members' probabilities and its utility only from members' utilities, and then maximizes expected utility, cannot always choose ex ante Pareto-efficient acts unless one member dictates.

**Setting.** Let $S$ be a finite set of states with $|S|\ge 2$, $X$ a finite set of outcomes with $|X|\ge 3$, and acts $f:S\to\Delta(X)$. A member profile is $(p_i,u_i)_{i=1}^n$, $n\ge 2$, with $p_i\in\Delta(S)$ of full support and $u_i:X\to\mathbb{R}$ nonconstant. Separate aggregation consists of maps $g$ and $h$ with group belief $p_0=g(p_1,\dots,p_n)$ and group utility $u_0=h(u_1,\dots,u_n)$, defined on all profiles; the group ranks acts by

$$
V_0(f)=\sum_{s\in S}p_0(s)\sum_{x\in X}f(s)(x)\,u_0(x).
$$

Ex ante Pareto: if every member strictly prefers $f$ to $f'$ by her own expected utility, then $V_0(f)>V_0(f')$.

**Theorem (Hylland and Zeckhauser 1979).** If separate aggregation satisfies ex ante Pareto on all profiles, it is dictatorial: there is a member $j$ such that for every profile $p_0=p_j$ and $u_0$ is a positive affine transformation of $u_j$.

**Conventions.** The dictator is the same for all profiles. Harsanyi aggregation is consistent with ex ante Pareto when beliefs agree, which shows that heterogeneity of beliefs drives the impossibility.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Show that ex ante Pareto on acts with constant lotteries forces $u_0$ to be a nonnegative combination of the $u_i$, up to a constant, for taste profiles at which all members strictly prefer one constant lottery to another; for tastes $u$ and $-u$ there is no such pair and the condition is empty, so constant lotteries alone do not suffice. For identical nonconstant tastes the group has to keep every strict comparison of bets on which all members agree, so $p_0$ lies in the convex hull of the members' beliefs: for $p_0$ outside it, a separating hyperplane gives a bet that every member strictly prefers to some constant lottery while the group strictly prefers the lottery. The comparisons of a single member need not be kept: with two states, beliefs $(\tfrac34,\tfrac14)$ and $(\tfrac14,\tfrac34)$ and identical tastes, a group that copies the first member respects ex ante Pareto and yet reverses the second member's comparison of a prize in the first state with the same prize in the second.
- Construct profiles in which two members differ in both beliefs and tastes and find acts both prefer but the separately aggregated group rejects, unless $(p_0,u_0)$ copies one member.
- Use the independence of $g$ from utilities and $h$ from beliefs to show the copied member is the same across profiles.

## Sources

- Hylland, A., Zeckhauser, R. (1979). [The Impossibility of Bayesian Group Decision Making with Separate Aggregation of Beliefs and Values](https://doi.org/10.2307/1914003). Econometrica 47, 1321.
