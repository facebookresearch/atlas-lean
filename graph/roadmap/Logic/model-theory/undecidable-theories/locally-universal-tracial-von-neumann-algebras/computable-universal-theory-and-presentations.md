# Computable universal theory, upper computable enumerability, and computable presentations

Let $\mathcal{L}$ be a computable continuous first-order language (in particular $\mathcal{L}_{\mathrm{Tr}}$, the language of tracial von Neumann algebras) with a fixed effective Gödel numbering of restricted $\mathcal{L}$-formulas and restricted $\mathcal{L}$-sentences.

**Computable theory and computable universal theory.** For an $\mathcal{L}$-structure $\mathcal{N}$ (in particular a tracial von Neumann algebra), the *theory* (respectively, *universal theory*) of $\mathcal{N}$ is *computable* if there is an algorithm that takes as input a restricted $\mathcal{L}$-sentence (respectively, a restricted universal $\mathcal{L}$-sentence) $\sigma$ and a rational number $\delta > 0$, and outputs rational numbers $a < b$ with $b - a < \delta$ and $\sigma^{\mathcal{N}} \in (a, b)$.

**Decidable and effectively enumerable theories.** A set $T$ of restricted $\mathcal{L}$-sentences is *decidable* (or *recursive*) if there is an algorithm that decides, given a restricted $\mathcal{L}$-sentence $\sigma$, whether $\sigma \in T$; it is *effectively enumerable* (or *recursively enumerable*) if there is an algorithm that enumerates the elements of $T$.

**Upper computably enumerable universal theory.** The universal theory of $\mathcal{N}$ is *upper computably enumerable* if there is an algorithm that enumerates all pairs $(\sigma, r)$ (equivalently, all sentences $\sigma \mathbin{\dot-} r$) such that $\sigma$ is a nonnegative restricted universal $\mathcal{L}$-sentence, $r \in \mathbb{Q}^{>0}$, and $\sigma^{\mathcal{N}} < r$.

**Presentations and computable presentations.** Let $(\mathcal{N}, \tau)$ be a separable tracial von Neumann algebra with operator-norm unit ball $\mathcal{N}_1$. Given $A \subseteq \mathcal{N}_1$, let $\langle A \rangle \subseteq \mathcal{N}_1$ be the smallest subset of $\mathcal{N}_1$ containing $A$ and closed under rational rounded combinations $\lambda x + \mu y$ ($\lambda, \mu \in \mathbb{Q}(i)$, $|\lambda| + |\mu| \le 1$), multiplication, and adjoint. A *presentation* of $\mathcal{N}$ is a pair $\mathcal{N}^\# = (\mathcal{N}, (a_n)_{n \in \mathbb{N}})$ with $a_n \in \mathcal{N}_1$ such that $\langle \{a_n : n \in \mathbb{N}\} \rangle$ is $\|\cdot\|_2$-dense in $\mathcal{N}_1$; elements $a_n$ are the *special points* and elements of $\langle \{a_n : n \in \mathbb{N}\} \rangle$ (represented by finite syntax codes) are the *rational points* of $\mathcal{N}^\#$. A presentation $\mathcal{N}^\#$ is *computable* if there is an algorithm that, on input a rational-point code $p$ of $\mathcal{N}^\#$ and a natural number $k \in \mathbb{N}$, outputs a rational number $q \in \mathbb{Q}$ with $|\|p\|_2 - q| < 2^{-k}$.

## Remarks

The source's claims beyond the statement above. Goldbring and Hart (arXiv:2006.05629v3, Definition 2.6, p. 6) and Arulseelan and Manzoor (arXiv:2508.21709v2, Definition 2.2, p. 3) use the term *weakly effectively enumerable* for an algorithm enumerating $\sigma \mathbin{\dot-} r$ with $r \in \mathbb{Q}^{>0}$ and write the nonstrict inequality $\sigma^{\mathcal{N}} \le r$; the strict-inequality formulation above follows Goldbring and Hart's earlier definition of *upper computably enumerable* (arXiv:1308.2638v1, Section 5, p. 8). For presentations, Arulseelan and Manzoor (arXiv:2508.21709v2, Definition 2.3, pp. 3-4) define rational points as arbitrary $\mathbb{Q}(i)$-coefficient $*$-polynomials in $(a_n)$ generating a $\|\cdot\|_2$-dense $*$-subalgebra of $\mathcal{N}$ and refer to Goldbring and Hart (arXiv:2004.02299v2, Section 3.1, pp. 7-8), where the unit-ball rounded-combination convention above ensures that every rational point lies in $\mathcal{N}_1$ and makes the algebra operations uniformly continuous on the domain of quantification.

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Definitions 2.3, 2.4, and 2.6, pp. 5-6.
- I. Goldbring and B. Hart, "Operator algebras with hyperarithmetic theory", *Journal of Logic and Computation* 31(2):612-629, 2021, doi:10.1093/logcom/exaa059 (not read; unverified); read as arXiv:2004.02299v2, <https://arxiv.org/abs/2004.02299v2>: Section 2.2-2.3 (pp. 5-6, Gödel numbering and Definition 2.3) and Section 3.1 (pp. 7-8, Definition 3.1, Remark 3.2, and Definition 3.3).
- I. Goldbring and B. Hart, "Computability and the Connes Embedding Problem", *Bulletin of Symbolic Logic* 22(2):238-248, 2016, doi:10.1017/bsl.2016.5 (not read; unverified); read as arXiv:1308.2638v1, <https://arxiv.org/abs/1308.2638v1>: Section 5, p. 8 (upper computably enumerable).
- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 2, Definitions 2.1, 2.2, and 2.3, pp. 3-4.
