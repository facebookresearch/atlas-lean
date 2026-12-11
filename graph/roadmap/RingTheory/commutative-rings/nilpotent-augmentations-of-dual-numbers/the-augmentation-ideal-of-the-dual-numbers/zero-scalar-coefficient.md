# A dual number has zero scalar coefficient exactly when the infinitesimal divides it

Let $R$ be a unital semiring, not necessarily commutative. Write its dual numbers as $a+b\varepsilon$, with $a,b\in R$, where $\varepsilon$ is central and $\varepsilon^2=0$. The scalar projection sends $a+b\varepsilon$ to $a$. For every $x=a+b\varepsilon$ in $R[\varepsilon]$,

$$a=0\quad\Longleftrightarrow\quad \varepsilon\mid x.$$

Here divisibility means $x=\varepsilon y$ for some dual number $y$. Thus the test describes the kernel of the scalar projection. It does not require additive inverses in $R$ or the assumption $0\ne1$.

## Related results

- [Augmentation Along](../augmentation-along.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DualNumber.fst_eq_zero_iff_eps_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DualNumber.lean#L76 "DualNumber.fst_eq_zero_iff_eps_dvd").
