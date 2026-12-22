# Epistemic formula for Wang tile matching

Fix distinct square and edge agents $s,e$ and distinct direction atoms $u,r,d,\ell$. Use one distinct atom for each member of a finite colour set $C$, disjoint from the direction and centre-suit labels. Let $\Gamma$ be a finite set of [Wang tiles](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) with colours in $C$. For $k\in D=\{u,r,d,\ell\}$, write $\gamma^k$ for the atom naming the colour on side $k$ of $\gamma$.

The tile-matching constraint is the purely epistemic formula $T_\Gamma=\mathrm{oneCol}\land\mathrm{tile}_\Gamma\land\mathrm{match}$, where

$$
\begin{aligned}
\mathrm{oneCol} &= K_s K_e K_s \left(\bigvee_{c\in C}\left(c\land\bigwedge_{b\in C\setminus\{c\}}\neg b\right)\right),\\
\mathrm{tile}_\Gamma &= K_s K_e \left(\bigvee_{\gamma\in\Gamma} K_s \left(\bigwedge_{k\in D}(k\to\gamma^k)\right)\right),\\
\mathrm{match} &= K_s K_e K_s \left(\bigvee_{c\in C} K_e c\right).
\end{aligned}
$$

An empty conjunction is true and an empty disjunction is false. In $\mathrm{tile}_\Gamma$ the choice of tile is outside the innermost $K_s$: the same tile must explain all four sides of the square. This follows the prose specification and the use of $K_s$ in Lemma 6.2, rather than allowing the tile to vary from world to world as in the printed equation (2).

## Depends on

- [Static Formula](static-formula.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- T. Ågotnes, H. van Ditmarsch, and T. French, *The Undecidability of Quantified Announcements*, Studia Logica 104(4), 597–640 (2016), <https://doi.org/10.1007/s11225-016-9657-0>; [corrected manuscript](https://arxiv.org/abs/2405.15671v2), §5, pp. 16 and 18, equations (1)–(4) and surrounding prose, and Lemma 6.2, p. 36 (the tile read at each centre).
