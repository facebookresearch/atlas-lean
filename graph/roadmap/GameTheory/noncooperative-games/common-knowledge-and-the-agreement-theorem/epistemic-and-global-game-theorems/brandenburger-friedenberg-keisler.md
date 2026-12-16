# Brandenburger-Friedenberg-Keisler admissibility in games

Iterated admissibility has an exact epistemic basis in lexicographic beliefs: finitely many levels of assumption of rationality yield finitely many rounds of deletion, while in nontrivial two-player games common assumption of rationality is impossible in complete continuous structures.

**Setting.** A finite two-player game with strategy sets $S_i$. A lexicographic type structure gives each type a lexicographic probability system over opponents' strategies and types. A strategy is rational for a type if it is lexicographically optimal and the type's belief has full support on the opponent's strategy–type space. A type assumes an event $F$ if $F$ is infinitely more likely than its complement under its lexicographic belief. Let $R^0$ be rationality and $R^{m}$ rationality together with $m$-th order assumption of rationality. Let $S^0=\prod_iS_i$ and $S^{m+1}$ the profiles surviving one more round of deletion of weakly dominated strategies relative to $S^m$.

**Theorem (Brandenburger-Friedenberg-Keisler 2008).** In every complete lexicographic type structure and every $m\ge 0$,

$$
\operatorname{proj}_{S}R^{m}=S^{m+1}.
$$

If at least one player has two strategies that give different payoffs against some fixed pure opponent strategy, then in every complete continuous lexicographic type structure the event of rationality and common assumption of rationality is empty.

## Depends on

None.

## Proof depends on

None.

## Expansion

- A strategy is admissible relative to a product set iff it is optimal under some full-support lexicographic belief on that set, by an extension of the separating hyperplane argument.
- Induction on $m$ uses completeness to supply types that assume exactly the lower-level rationality events.
- Impossibility: in a complete continuous structure, assuming $R^m$ for all $m$ conflicts with assuming the full-support condition, since the limit event is not assumable.

## Sources

- Brandenburger, A., Friedenberg, A., and Keisler, H. J. (2008). Admissibility in games. Econometrica 76, 307-352. [doi:10.1111/j.1468-0262.2008.00835.x](https://doi.org/10.1111/j.1468-0262.2008.00835.x)
