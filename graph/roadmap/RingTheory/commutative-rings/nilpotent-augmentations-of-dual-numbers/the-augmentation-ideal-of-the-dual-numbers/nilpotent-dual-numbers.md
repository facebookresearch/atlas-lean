# Nilpotent dual numbers over a division semiring

Let $D$ be a division semiring: a unital semiring with $0\ne1$ in which every nonzero element has a multiplicative inverse. Multiplication need not be commutative, and additive inverses are not assumed. In $D[\varepsilon]$, the dual numbers with central $\varepsilon$ satisfying $\varepsilon^2=0$, the following holds for every $x$:

$$x\text{ is nilpotent}\quad\Longleftrightarrow\quad \varepsilon\mid x.$$

On the left, some positive power of $x$ is zero. On the right, $x=\varepsilon y$ for some $y\in D[\varepsilon]$. This characterization includes $x=0$.

## Related results

- [A dual number has zero scalar coefficient exactly when the infinitesimal divides it](zero-scalar-coefficient.md)
- [Ker augmentation Along pow succ](../ker-augmentation-along-pow-succ.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [DualNumber.isNilpotent_iff_eps_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DualNumber.lean#L90 "DualNumber.isNilpotent_iff_eps_dvd").
