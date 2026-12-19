# Pavelka-style completeness for continuous first-order logic

**Theorem (Ben Yaacov and Pedersen).** Let $\mathcal{L}$ be a continuous first-order metric signature with the Hilbert-style proof system $\vdash$ of Ben Yaacov and Pedersen (axioms for continuous Łukasiewicz logic, quantifiers, and metric uniform continuity, with modus ponens as the sole rule of inference), and let $\mathbb{D} := \mathbb{Z}[1/2] \cap [0, 1]$ be the dyadic rationals in $[0, 1]$. For every set of sentences $T$ and every $[0, 1]$-valued restricted $\mathcal{L}$-sentence $\sigma$, the semantic degree of truth equals the syntactic degree of provability:

$$\sup\{\sigma^{\mathcal{M}} : \mathcal{M} \models T\} = \inf\{p \in \mathbb{D} : T \vdash \sigma \mathbin{\dot-} p\},$$

with the convention $\sup \emptyset = 0$ when $T$ is inconsistent (in which case $T \vdash \sigma \mathbin{\dot-} 0$).

Equivalently, in Goldbring and Hart's formulation for bounded nonnegative restricted sentences $\sigma$ and any consistent restricted $\mathcal{L}$-theory $T$,

$$\sup\{\sigma^{\mathcal{M}} : \mathcal{M} \models T\} = \inf\{r \in \mathbb{Q}^{>0} : T \vdash \sigma \mathbin{\dot-} r\}.$$

Moreover, when $\mathcal{L}$ is a computable continuous language and $T$ is effectively enumerable, the set $\{\sigma : T \vdash \sigma\}$ of restricted $\mathcal{L}$-sentences provable from $T$ is effectively enumerable.

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Computable universal theory, upper computable enumerability, and computable presentations](computable-universal-theory-and-presentations.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

None.

## Sources

- I. Ben Yaacov and A. P. Pedersen, "A proof of completeness for continuous first-order logic", *Journal of Symbolic Logic* 75(1):168-190, 2010, doi:10.2178/jsl/1264433914 (not read; unverified); read as arXiv:0903.4051v1, <https://arxiv.org/abs/0903.4051v1>: Section 9, Theorem 9.5 (p. 23), Definition 9.7 and Corollary 9.8 (p. 24).
- I. Goldbring and B. Hart, "Computability and the Connes Embedding Problem", *Bulletin of Symbolic Logic* 22(2):238-248, 2016, doi:10.1017/bsl.2016.5 (not read; unverified); read as arXiv:1308.2638v1, <https://arxiv.org/abs/1308.2638v1>: Section 2, Facts 2.4 and 2.5, p. 4.
- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 2, Fact 2.5, p. 5.
