# Barbera-Masso-Neme voting under constraints

When only some alternatives of a grid are feasible, the strategy-proof rules that reach every feasible alternative are still coordinatewise generalized median voter schemes, now with decisive coalitions coordinated across issues so that the outcome always stays feasible.

**Setting.** Let $B=\prod_{k=1}^K\{a_k,\dots,b_k\}$ be a grid and $Z\subseteq B$ a nonempty set of feasible alternatives. Voters $i\in N=\{1,\dots,n\}$ have multidimensional single-peaked linear orders on $B$ whose unconditional peaks lie in $Z$ (use the minimal box containing $Z$ for the coordinate rules), and a social choice function $f$ maps profiles to $Z$. $f$ is *onto* $Z$ if every $z\in Z$ is chosen at some profile and *strategy-proof* if no voter gains from misreporting.

**Theorem (Barberà-Massó-Neme 1997).** $f$ is strategy-proof and onto $Z$ if and only if $f$ is a generalized median voter scheme

$$
f_k(\succ)=\min\{\alpha : \{i : \tau(\succ_i)_k\le\alpha\}\in\mathcal L_k(\alpha)\}\qquad(k=1,\dots,K)
$$

whose left-coalition systems satisfy the *intersection property*, the combinatorial condition equivalent to the scheme taking values in $Z$ at every profile of peaks.

## Expansion

- Show a strategy-proof rule onto a feasible set Z depends only on peaks and is coordinatewise monotone, as in the unconstrained case.
- Construct for each coordinate left-decisive families from the rule's behaviour on profiles of peaks.
- Show feasibility at every profile is equivalent to the intersection property linking left and right decisive coalitions across coordinates.
- Verify conversely that such schemes are strategy-proof on the restricted domain.

## Depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Proof depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)
- [Barbera-Gul-Stacchetti generalized median voter schemes](bgs-generalized-median-schemes.md)

## Sources

- [Barberà, Massó and Neme (1997), Voting under constraints, Journal of Economic Theory 76, 298-321](https://doi.org/10.1006/jeth.1997.2301)
