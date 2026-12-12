# A ring Henselian at an ideal

Let $A$ be a commutative ring with identity and $I$ an ideal. The ring is **Henselian at $I$** if $I\subseteq\operatorname{Jac}(A)$ and the following lifting condition holds. For every monic $f\in A[T]$ and every $a_0\in A$ such that $f(a_0)\in I$ and the class of $f'(a_0)$ is a unit of $A/I$, there exists $a\in A$ with

$$
f(a)=0,\qquad a-a_0\in I.
$$

The derivative is tested in the quotient ring, not in a residue field. Neither locality of $A$ nor maximality of $I$ is assumed.

## Sources

- Tongmu He, [*Definitions of Henselian Pairs*](http://fabrice.orgogozo.perso.math.cnrs.fr/enseignement/Orsay-2019/Henselian_pairs-HE_Tongmu.pdf), Orsay seminar note of 11 March 2019, Theorem 1, Newton condition (4), p. 1, for a monic polynomial with a simple root in the quotient.
- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 15.11.1, Tag 09XE](https://stacks.math.columbia.edu/tag/09XE), for the Jacobson-radical condition and the formulation by lifting factorizations, rather than the root formulation used here.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HenselianRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L80 "HenselianRing").
