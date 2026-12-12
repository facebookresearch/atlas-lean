# Skorobogatov's bielliptic counterexample to the Brauer–Manin obstruction

Skorobogatov constructed a smooth projective bielliptic surface $X/\mathbb{Q}$ with $X(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} \ne \emptyset$ yet $X(\mathbb{A}_{\mathbb{Q}})^{\mathrm{\acute{e}t}, \operatorname{Br}} = \emptyset$ and $X(\mathbb{Q}) = \emptyset$, proving that the Brauer–Manin obstruction does not account for all failures of the Hasse principle on smooth projective surfaces.

**Theorem (Skorobogatov, 1999).** There exists a smooth projective bielliptic surface $X = (C \times E)/(\mathbb{Z}/2\mathbb{Z})$ over $\mathbb{Q}$ such that:

1. (**Nonempty Brauer–Manin set**) $X(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} \ne \emptyset$, i.e. there is no Brauer–Manin obstruction (algebraic or transcendental) to the existence of a $\mathbb{Q}$-rational point on $X$;
2. (**Empty étale Brauer–Manin set**) For the finite étale $(\mathbb{Z}/2\mathbb{Z})$-torsor $f \colon C \times E \to X$ and every twist $d \in H^1(\mathbb{Q}, \mathbb{Z}/2\mathbb{Z}) = \mathbb{Q}^\times/(\mathbb{Q}^\times)^2$, either $C^d(\mathbb{A}_{\mathbb{Q}}) = \emptyset$, or $E^d(\mathbb{A}_{\mathbb{Q}}) = \emptyset$, or $C^d(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}} = \emptyset$ (arising from a nontrivial $2$-torsion element of $\text{Ш}(\operatorname{Jac}(C^d)/\mathbb{Q})$); consequently,

$$
X(\mathbb{A}_{\mathbb{Q}})^{\mathrm{\acute{e}t}, \operatorname{Br}} \subseteq X(\mathbb{A}_{\mathbb{Q}})^{f, \operatorname{Br}} = \emptyset,
$$

and therefore $X(\mathbb{Q}) = \emptyset$.

## Expansion

This is a landmark counterexample whose complete verification requires:

- computation of $\operatorname{Br}(X)/\operatorname{Br}(\mathbb{Q})$ for the bielliptic surface $X = (C \times E)/(\mathbb{Z}/2\mathbb{Z})$ (showing every class in $\operatorname{Br}(X)$ is algebraic or vanishes on a constructed adelic point in $X(\mathbb{A}_{\mathbb{Q}})^{\operatorname{Br}}$);
- local solubility analysis of the quadratic twists $C^d$ and $E^d$ for all $d \in \mathbb{Q}^\times/(\mathbb{Q}^\times)^2$, reducing to finitely many $d$ supported on the bad primes;
- $2$-descent and Brauer–Manin computation on the remaining twists $C^d$ and $E^d$ proving $X(\mathbb{A}_{\mathbb{Q}})^{f, \operatorname{Br}} = \emptyset$ (Skorobogatov 1999, §3).

## Depends on

- [Skorobogatov's bielliptic surface construction](skorobogatov-bielliptic-surface-construction.md)
- [Étale Brauer–Manin obstruction](etale-brauer-manin-obstruction.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Proof depends on

- [Skorobogatov's bielliptic surface construction](skorobogatov-bielliptic-surface-construction.md)
- [Étale Brauer–Manin obstruction](etale-brauer-manin-obstruction.md)
- [Brauer–Manin obstruction for genus-one curves and the Cassels–Tate pairing](../brauer-manin-obstruction/brauer-manin-for-genus-one-curves-and-sha.md)

## Sources

- Alexei N. Skorobogatov, *Beyond the Manin obstruction*, Inventiones Mathematicae 135 (1999), no. 2, 399–424, §3, <https://doi.org/10.1007/s002220050291>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §8.1, <https://doi.org/10.1017/CBO9780511549588>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §8.6.1, <https://doi.org/10.1090/gsm/186>.
