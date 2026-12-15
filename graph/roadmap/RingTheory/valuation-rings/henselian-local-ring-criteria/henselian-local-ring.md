# Henselian local ring

A commutative ring $R$ with identity is **Henselian local** if it is local and has the following root-lifting property. Locality means that $1\ne0$ and that whenever $x+y=1$ in $R$, at least one of $x,y$ is a unit. Write $\mathfrak m$ for its maximal ideal. For every monic $f\in R[T]$ and every $a_0\in R$ such that $f(a_0)\in\mathfrak m$ and $f'(a_0)$ is a unit of $R$, there exists $a\in R$ with

$$
f(a)=0\qquad\text{and}\qquad a-a_0\in\mathfrak m.
$$

Here $f'$ is the formal derivative. The lifting property asks for existence, not uniqueness.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.153.1, Tag 04GF](https://stacks.math.columbia.edu/tag/04GF), part (1), for the equivalent formulation in the residue field: the prescribed residue is a root of the reduced monic polynomial, and its derivative is nonzero there.
- Mathlib: [HenselianLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L94 "HenselianLocalRing"), with the inherited condition [IsLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Defs.lean#L28 "IsLocalRing"), the lifting condition [HenselianLocalRing.is_henselian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L95 "HenselianLocalRing.is_henselian"), and the comparison [HenselianLocalRing.TFAE](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Henselian.lean#L105 "HenselianLocalRing.TFAE").
