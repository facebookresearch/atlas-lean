# A unanimous nominee wins with probability (n − 1)/n under symmetric impartial rules

Let $N$ be a finite set of agents with $n = |N| \ge 2$, and let $\varphi$ be a randomized nomination rule satisfying impartiality, negative unanimity and symmetry. If $x \in N^N_-$ and $i \in N$ satisfy $s_i(x) = n - 1$, then $\varphi_i(x) = (n - 1)/n$.

## Proof sketch

Consider profiles whose nomination graph has one directed cycle of length $r$ ($2 \le r \le n$), every other agent nominating an agent on the cycle. Seen from an agent on the cycle, such a profile is described by $(a_1, \dots, a_r)$, where $a_d$ is the number of off-cycle agents nominating the agent $d$ places further along the cycle; these tuples form the set $A_r(n)$ of tuples of nonnegative integers with sum $n - r$. By symmetry the winning probability of that agent depends only on the tuple; call it $\psi(a_1, \dots, a_r)$. By negative unanimity only cycle agents can win, so the $r$ cyclic shifts of a tuple have $\psi$-values summing to $1$; grouping $A_r(n)$ into orbits under cyclic shifts gives $\sum_{a \in A_r(n)} \psi(a) = |A_r(n)|/r = \binom{n-1}{r-1}/r = \binom{n}{r}/n$. Impartiality pairs each tuple $(a_1, \dots, a_r)$ with $a_1 > 0$ with $(0, a_1 - 1, a_2, \dots, a_r) \in A_{r+1}(n)$, the cycle agent moving between the two profiles by changing only its own nomination, so the two have equal $\psi$-values. These pairs cover every tuple of every $A_r(n)$ except $(0, n - 2) \in A_2(n)$, which describes the profile in the statement from $i$'s point of view, and each pair joins an even and an odd $r$. Hence

$$\psi(0, n - 2) = \sum_{r=2}^{n} (-1)^r \sum_{a \in A_r(n)} \psi(a) = \frac{1}{n} \sum_{r=2}^{n} (-1)^r \binom{n}{r} = \frac{n - 1}{n}.$$

## Depends on

- [Nomination profiles](nomination-profile.md)
- [Nomination scores](nomination-score.md)
- [Randomized nomination rules](randomized-rule.md)
- [Impartiality of a randomized nomination rule](randomized-impartiality.md)
- [Negative unanimity of a randomized nomination rule](randomized-negative-unanimity.md)
- [Symmetry of a randomized nomination rule](randomized-symmetry.md)

## Proof depends on

None beyond the statement prerequisites; the proof of Proposition 1 uses only the counting facts in the sketch, each available in Mathlib: the size of $A_r(n)$ by stars and bars (`Sym.card_sym_eq_choose`), orbit sizes under the cyclic shift by the orbit–stabilizer theorem (`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`), the identity $n \binom{n-1}{r-1} = r \binom{n}{r}$, and $\sum_{r=0}^{n} (-1)^r \binom{n}{r} = 0$ for $n \ge 1$ (`Int.alternating_sum_range_choose`).

## Sources

- R. Holzman and H. Moulin, "Impartial Nominations for a Prize", *Econometrica* 81(1) (2013), 173–196, <https://doi.org/10.3982/ECTA10523>; published version, on R. Holzman's Technion page: <https://holzman.technion.ac.il/files/2012/09/ecta10523.pdf>. Section 4: Proposition 1 (p. 189) and its proof (pp. 190–192), including the four-agent illustration.
