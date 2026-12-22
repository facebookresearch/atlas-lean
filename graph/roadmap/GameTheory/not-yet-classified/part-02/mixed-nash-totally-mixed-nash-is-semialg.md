# Mixed and totally mixed Nash equilibrium sets are semialgebraic

Let finitely many players
have finite nonempty action sets $S_i$ and real costs $c_i$ on pure profiles, and view a profile of
mixed strategies as its vector of weights $x = (x_{i,a})$, a point of $\mathbb{R}^{\sum_i |S_i|}$.
Write $E_i$ for player $i$'s expected-cost polynomial and $D_{i,a}$ for the polynomial of her
expected cost when she plays the pure action $a$ (`costPolynomial`).

1. The weight vectors of the mixed Nash equilibria (`IsMixedNash` for the payoffs $-c$) are exactly
   the basic closed set (`MvPolynomial.basicClosedSet`) where the finitely many polynomials
   $x_{i,a}$, $\pm(\sum_a x_{i,a} - 1)$ and $D_{i,a} - E_i$, for all players $i$ and actions $a$,
   are nonnegative; hence they form a closed semialgebraic set (`TauCeti.IsSemialgebraic`).
2. The weight vectors of the totally mixed Nash equilibria (`IsTotallyMixedNash`) are exactly the
   points with $x_{i,a} > 0$, $\sum_a x_{i,a} = 1$ and $D_{i,a}(x) = D_{i,b}(x)$ for all players
   $i$ and actions $a$, $b$; hence they form a semialgebraic set.

Source's version: Datta observes that the set of Nash equilibria of a game is a semialgebraic
variety, the solutions of a finite system of polynomial equations and inequalities in the mixed
strategies. For payoffs $u_i$, with $s_{i0}, s_{i1}, \dots$ the pure strategies of player $i$,
$\sigma_i$ her mixed strategy and $\sigma_{-i}$ the mixed profile of the others, Datta writes
the conditions for a totally mixed Nash equilibrium as the polynomial equations
$u_i(s_{ij}, \sigma_{-i}) = u_i(s_{i0}, \sigma_{-i})$ together with $0 < \sigma_i(s_i) < 1$ for
every pure strategy $s_i$ of player $i$. The explicit system for mixed equilibria, from pure
deviations, is derived here.

## Sources

- Ruchira S. Datta, *Universality of Nash Equilibria*, Mathematics of Operations Research 28(3) (2003), 424–432; numbering of arXiv:math/0301001 (the version read), §1 and §2, equation (1).
