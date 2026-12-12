# Every-third central-binomial generating series is not rational

For every natural number $t$, the ordinary generating function

$$F_t(z) = z^t \sum_{n=1}^{\infty} \binom{2n}{n} z^{3n}$$

is not a rational function of $z$. Thus a sequence that is zero except for the values $\binom{2n}{n}$ at indices $3n+t$, for $n \ge 1$, is not the length-counting sequence of a regular language.

## Depends on

- [Count At Length](../count-at-length.md)
- [Language accepted from a DFA state](../../../regular-languages/automata-and-expressions/kleene-s-theorem/from-state.md)

## Proof depends on

- [Central binomial power sums via Stirling numbers](../../../../Combinatorics/binomial-coefficients/central-binomial-harmonic-sums/central-binom-power-sum-stirling.md)
- [Length generating functions of accepted words](../../../../Combinatorics/elementary-enumeration/analytic-combinatorics/rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/accepted-word-length-resolvent.md)

## Sources

- O. H. Ibarra, I. McQuillan and B. Ravikumar, "On counting functions and slenderness of languages", *Theoretical Computer Science* 777:356–378, 2019, doi:[10.1016/j.tcs.2018.11.021](https://doi.org/10.1016/j.tcs.2018.11.021); numbering of arXiv:1903.03504v1: the central-binomial generating function in the proof of Theorem 8, p. 8, and the coefficient count in the proof of Theorem 27 in Section 6.
- Khristo N. Boyadzhiev, "Series with Central Binomial Coefficients, Catalan Numbers, and Harmonic Numbers", *Journal of Integer Sequences* 15 (2012), Article 12.1.7, equation (1), p. 2, <https://cs.uwaterloo.ca/journals/JIS/VOL15/Boyadzhiev/boyadzhiev6.tex>.
