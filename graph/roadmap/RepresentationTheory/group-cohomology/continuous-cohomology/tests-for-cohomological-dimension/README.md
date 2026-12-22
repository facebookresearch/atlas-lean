# Tests for cohomological dimension

Fix a prime $p$, a profinite group $G$ and an integer $n\ge 0$. To decide whether
$\operatorname{cd}_p(G)\le n$, one can test whether $H^{n+1}(G,S)$ vanishes for every simple discrete
$G$-module $S$ annihilated by $p$. This is also equivalent to the vanishing of $H^q(G,A)$ for every $q>n$
and every discrete $p$-primary $G$-module $A$. Cohomology here uses continuous cochains.

## Idea

There are two ways to make the test smaller. Instead of checking every higher degree, check just the
first one above the bound on simple modules. Instead of working with $G$, compute the dimension on a
$p$-Sylow subgroup. For a pro-$p$ group the only coefficient needed in the single-degree test is the
trivial module $\mathbb Z/p\mathbb Z$.

## Statements

- [Testing cohomological $p$-dimension on simple modules](simple-module-dimension-criterion.md)
- [The trivial coefficient test for pro-$p$ groups](pro-p-dimension-criterion.md)
- [Upper bound for strict cohomological $p$-dimension](strict-dimension-upper-bound.md)
- [Cohomological $p$-dimensions of closed subgroups](dimensions-of-closed-subgroups.md)
- [Existence of Sylow subgroups in profinite groups](profinite-sylow-existence.md)
- [Computing cohomological $p$-dimensions on a Sylow subgroup](dimensions-on-sylow-subgroups.md)
- [Cohomological dimensions of the profinite integers](dimensions-of-the-profinite-integers.md)
- [Cohomological $p$-dimension in a profinite group extension](dimension-in-extensions.md)
- [Testing strict cohomological $p$-dimension on open subgroups](strict-dimension-open-subgroup-test.md)
- [Profinite groups of cohomological $p$-dimension zero](cohomological-p-dimension-zero.md)
- [Infinite cohomological $p$-dimension for finite groups of order divisible by $p$](infinite-dimension-from-p-torsion.md)

## Sources

- D. Harari, [*Cohomologie galoisienne et théorie des nombres*](https://www.imo.universite-paris-saclay.fr/~david.harari/enseignement/cogal/poly.pdf),
  Orsay M2, final 2011–2012 lecture notes, Definition 3.7, p. 38; §3.4, Definition 3.13 and Theorems 3.14
  and 3.16, pp. 41–43; Corollary 3.21, p. 45.
