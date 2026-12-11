# Left scalar multiplication preserves coefficient decay

Let $r$ be an element of a normed ring $R$, and let $f$ be a formal series over $R$ in any set of variables $S$. If $f$ is restricted at the weights $c:S\to\mathbb R$, then $r\cdot f$ is restricted at $c$. Here $r$ acts on each coefficient $a_t$ by left multiplication, giving $ra_t$.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Kiran S. Kedlaya, [*Tate algebras (or, Commutative algebra revisited)*](https://kskedlaya.org/18.727/tate-algebras.pdf), MIT 18.727, fall 2004 (PDF dated 23 September 2004), p. 1, “Tate algebras,” for scalar closure in the standard algebra. The declaration permits noncommutative normed coefficient rings and does not assume completeness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.IsRestricted.smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Restricted.lean#L122 "MvPowerSeries.IsRestricted.smul").
