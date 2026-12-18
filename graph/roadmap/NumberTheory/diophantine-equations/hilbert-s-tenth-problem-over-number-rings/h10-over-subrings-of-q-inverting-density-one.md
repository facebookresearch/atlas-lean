# Hilbert's tenth problem is undecidable over some subrings of the rationals inverting a set of primes of density one

There are disjoint computable sets of primes $\mathcal{T}_1$ and $\mathcal{T}_2$, both of natural density zero, such that for every set $\mathcal{S}$ of primes containing $\mathcal{T}_1$ and disjoint from $\mathcal{T}_2$, $\mathbb{Z}$ has a Diophantine model over $\mathcal{O}_{\mathbb{Q},\mathcal{S}}$ and Hilbert's tenth problem over this ring is undecidable.

For a set $\mathcal{S}$ of prime numbers, let

$$
\mathcal{O}_{\mathbb{Q},\mathcal{S}} = \{ x \in \mathbb{Q} : \operatorname{ord}_p x \ge 0 \text{ for every prime } p \notin \mathcal{S} \},
$$

the ring of rational numbers whose denominators are divisible only by primes in $\mathcal{S}$; it is $\mathbb{Z}$ for $\mathcal{S} = \emptyset$ and $\mathbb{Q}$ when $\mathcal{S}$ contains every prime.

**Theorem (Poonen).** There exist computable sets of primes $\mathcal{T}_1$ and $\mathcal{T}_2$, both of natural density zero and with $\mathcal{T}_1 \cap \mathcal{T}_2 = \emptyset$, such that for every set $\mathcal{S}$ of primes with $\mathcal{T}_1 \subseteq \mathcal{S}$ and $\mathcal{S} \cap \mathcal{T}_2 = \emptyset$:

1. $\mathbb{Z}$ has a Diophantine model over $\mathcal{O}_{\mathbb{Q},\mathcal{S}}$;
2. Hilbert's tenth problem over $\mathcal{O}_{\mathbb{Q},\mathcal{S}}$ is undecidable.

Conventions: a Diophantine model of $\mathbb{Z}$ over a ring $R$ is a computable injection $\phi : \mathbb{Z} \to R^k$ (Definition 2.4 of the survey) whose image and the images of the graphs of addition and multiplication are Diophantine over $R$. Taking $\mathcal{S}$ to be the complement of $\mathcal{T}_2$ gives such rings in which the inverted primes have natural density one. Since $\mathcal{S}$ ranges over uncountably many sets, Hilbert's tenth problem over $\mathcal{O}_{\mathbb{Q},\mathcal{S}}$ is meant for rings of algebraic numbers, as on the linked definition page: coefficients are rationals in $\mathcal{O}_{\mathbb{Q},\mathcal{S}}$, written as fractions, with the promise that they lie in the ring.

## Depends on


- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)
- [Commutative ring with identity](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Density of a set](../../additive-number-theory/natural-and-logarithmic-density/has-density.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Hilbert's tenth problem over a ring of algebraic numbers](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-tenth-decidable-algebraic.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Indices with a fixed divisor of the elliptic denominator form a subgroup](elliptic-denominator-divisibility-subgroup.md)
- [Logarithms of elliptic denominators have quadratic growth](elliptic-denominator-quadratic-growth.md)
- [An elliptic denominator at a prime product has a divisor absent at both factors](elliptic-denominator-prime-pair-divisor.md)

## Expansion

The linked denominator lemmas give divisibility along multiples, quadratic growth of the logarithms, and a prime divisor at a sufficiently large product of two primes that is absent at both factors. The prime-pair result allows the two factors to coincide. It does not state the survey’s general primitive-divisor assertion for every sufficiently large index. The proof of the prime-pair result also uses a local valuation calculation from the elliptic formal logarithm.

For each prime $\ell$, Poonen takes $a_\ell$ to be the least positive integer with $d_{\ell^{a_\ell}}>1$, and $p_\ell$ to be the largest prime dividing that denominator. The finite exceptional set $L$ consists of the primes with $a_\ell>1$. At such a prime index, forbidding $p_\ell$ excludes multiples of $\ell^{a_\ell}P$, not necessarily all multiples of $\ell P$. The remaining prime-set steps include the density-zero argument for the indicator primes in Section 9, using Serre’s Galois-image result and Chebotarev; the computable selection of $\ell_i$ using equidistribution and denominator-density bounds; and the proofs that $\mathcal T_1$ and $\mathcal T_2$ are disjoint, computable, and of density zero. The point-selection step must also account for the primes excluded at products of selected indices, including squares, and at products of a selected index with a prime in $L$. Proposition 5.2 leaves only the points $\pm\ell_iP$ and a possible subset of the points $rP$ with $0\ne r$ dividing $\prod_{\ell\in L}\ell^{a_\ell-1}$, with the empty product taken as $1$.

The arithmetic-model steps are to remove the unwanted coordinate values, define the image of the positive integers and the graphs of addition and squaring by rational inequalities encoded using four squares, and recover multiplication from addition and squaring. Poonen uses $|y(\ell_iP)-i|\le 1/(10i)$ and non-strict thresholds $3/10$ and $4/10$ for addition and squaring; Shlapentokh’s sketch uses $|y(\ell_iP)-i|<10^{-i}$ and strict thresholds $1/3$ and $2/5$. The passage from positive integers to a model of all of $\mathbb Z$, and the effective transfer of undecidability under the promised rational-coefficient convention without assuming that $\mathcal S$ is computable, remain separate steps.

## Sources

- Bjorn Poonen, *Hilbert's tenth problem and Mazur's conjecture for large subrings of $\mathbb{Q}$*, J. Amer. Math. Soc. 16 (2003), no. 4, 981–990, https://doi.org/10.1090/S0894-0347-03-00433-8; the statement as recalled in Theorem 4.1 of the version of the survey below that was read.
- Alexandra Shlapentokh, *Defining integers*, Bull. Symbolic Logic 17 (2011), no. 2, 230–251, https://doi.org/10.2178/bsl/1305810912; the statement is Theorem 4.1 of arXiv:1008.0809v1, with the proof sketch of its Section 4.
