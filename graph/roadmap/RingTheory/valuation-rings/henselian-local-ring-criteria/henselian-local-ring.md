# Henselian local ring

Let $R$ be a commutative local ring with maximal ideal $\mathfrak m$ and residue field $k=R/\mathfrak m$. A bar denotes reduction modulo $\mathfrak m$, applied coefficientwise to polynomials. The ring $R$ is **Henselian** if the following lifting property holds: given a monic $f\in R[T]$ and $u\in k$ with $\bar f(u)=0$ and $\bar f'(u)\ne0$, there is an $a\in R$ with $f(a)=0$ and $\bar a=u$. Here the prime denotes the formal derivative.

## Remarks

Mathlib formulates the defining property [HenselianLocalRing.is_henselian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L95 "HenselianLocalRing.is_henselian") with a representative of the residue class in the ring and with a unit derivative there. The residue-field formulation appears in [HenselianLocalRing.TFAE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L105 "HenselianLocalRing.TFAE").

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.153.1, Tag 04GF](https://stacks.math.columbia.edu/tag/04GF), part (1).
- Mathlib: [HenselianLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L94 "HenselianLocalRing").
