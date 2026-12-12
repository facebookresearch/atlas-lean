# The bi-infinite Post correspondence problem is Σ⁰₁-hard

Let $A$ and $B$ be finite alphabets and let $h,g:A^*\to B^*$ be morphisms. A *bi-infinite word* over $A$ is a sequence $w=(w(i))_{i\in\mathbb Z}$. A solution of the *bi-infinite Post correspondence problem* ($\mathbb Z\mathrm{PCP}$) is such a word for which the concatenated images agree up to an integer shift: there is an $S\in\mathbb Z$ such that

$$
h(w)(i)=g(w)(i+S)\qquad\text{for every }i\in\mathbb Z.
$$

**Theorem.** The set of codes of morphism pairs $(h,g)$ with a solution to $\mathbb Z\mathrm{PCP}$ is $\Sigma^0_1$-hard under computable many-one reductions.

The source recalls that the undecidability proof of Halava, Harju and Sahla constructs a reduction from the Turing-machine halting problem to $\mathbb Z\mathrm{PCP}$. Since the halting problem is $\Sigma^0_1$-complete, composing that reduction with the reduction of any $\Sigma^0_1$ predicate to halting gives the stated hardness.

The source places no nonerasing condition on $h$ and $g$ and does not separately discuss candidate words whose morphic images fail to be bi-infinite.

## Depends on

- [The arithmetical class $\Sigma_n$](../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [$\Sigma_1$ is the class of recursively enumerable predicates](../../degrees-and-hierarchies/arithmetical-hierarchy/sigma-one-eq-re.md)
- [Every recognizable predicate many-one reduces to the halting set](../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)

## Sources

- Olivier Finkel, Vesa Halava, Tero Harju and Esa Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO - Theoretical Informatics and Applications* 57 (2023), article 7, doi:[10.1051/ita/2023008](https://doi.org/10.1051/ita/2023008): the proof of Theorem 5.2, p. 10, which states that the proof of Halava, Harju and Sahla gives a reduction from halting to $\mathbb Z\mathrm{PCP}$ and draws the $\Sigma^0_1$-hardness conclusion. Read in the published open-access version.
