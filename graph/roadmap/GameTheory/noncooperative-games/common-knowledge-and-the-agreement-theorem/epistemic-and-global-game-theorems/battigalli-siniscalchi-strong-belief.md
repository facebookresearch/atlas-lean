# Battigalli-Siniscalchi strong belief and forward induction

Forward induction reasoning is captured by strong belief: in finite extensive games, rationality and common strong belief in rationality yield exactly the extensive-form rationalizable strategies.

**Setting.** A finite extensive game with perfect recall, players $I$, strategy sets $S_i$ and information sets $H_i$. A conditional probability system for $i$ assigns to each information set $h$ of the game reachable by the opponents' strategies a belief on opponents' strategies and types given $h$, satisfying the chain rule. A type structure is complete if every conditional probability system is the belief of some type. A player is rational if her strategy is sequentially optimal given her conditional beliefs. A player strongly believes an event $F$ if she assigns it probability one at every information set consistent with $F$. Let $\mathrm{R}$ be the event that all players are rational and $\mathrm{CSB}(\mathrm{R})$ common strong belief in rationality. Let $S^{\mathrm{EFR}}=\prod_iS_i^{\mathrm{EFR}}$ be the extensive-form rationalizable strategies.

**Theorem (Battigalli-Siniscalchi 2002).** In every complete type structure,

$$
\operatorname{proj}_{S}\big(\mathrm{R}\cap\mathrm{CSB}(\mathrm{R})\big)=S^{\mathrm{EFR}}.
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

- Strong belief is not monotone, so define common strong belief by iterating strong belief in the conjunction of rationality with all lower levels.
- By induction, the $k$-th level event projects to the $k+1$-st step of the extensive-form rationalizability procedure, which keeps strategies optimal under beliefs that rationalize observed play whenever possible.
- Completeness ensures that every conditional probability system used in the procedure is held by some type, giving equality.

## Sources

- Battigalli, P., and Siniscalchi, M. (2002). Strong belief and forward induction reasoning. Journal of Economic Theory 106, 356-391. [doi:10.1006/jeth.2001.2942](https://doi.org/10.1006/jeth.2001.2942)
