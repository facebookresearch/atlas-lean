# Existence and universal theory of locally universal tracial von Neumann algebras

**Theorem (Farah, Hart, and Sherman).**

1. *Ultrapower embedding criterion.* A tracial von Neumann algebra $\mathcal{M}$ embeds (via a unital trace-preserving $*$-algebra homomorphism) into an ultrapower of a tracial von Neumann algebra $\mathcal{N}$ if and only if $\sigma^{\mathcal{M}} \le \sigma^{\mathcal{N}}$ for every universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\sigma$; when $\mathcal{M}$ and $\mathcal{N}$ are separable, embedding into some ultrapower of $\mathcal{N}$ is equivalent to embedding into $\mathcal{N}^{\mathcal{U}}$ for every nonprincipal ultrafilter $\mathcal{U}$ on $\mathbb{N}$ (Farah, Hart, and Sherman II, Section 4.1, Propositions 4.1 and 4.3, pp. 9-10, and Section 4.4, Corollary 4.15(1), p. 13; Farah, Hart, and Sherman III, Section 6.1, equation (6.1), p. 11, citing Henson and Iovino, Proposition 13.1 (not read; unverified)).
2. *Existence.* There exists a separable locally universal $\mathrm{II}_1$ factor $\mathcal{S}$; in particular, a separable locally universal tracial von Neumann algebra exists (Farah, Hart, and Sherman III, Example 6.4(2), pp. 11-12; Arulseelan and Manzoor, Section 4.1, p. 7).
3. *Common universal theory.* All locally universal tracial von Neumann algebras have the same universal theory: for every locally universal tracial von Neumann algebra $\mathcal{S}$ and every universal $\mathcal{L}_{\mathrm{Tr}}$-sentence $\sigma$,

$$\sigma^{\mathcal{S}} = \sup_{\mathcal{N}} \sigma^{\mathcal{N}},$$

where the supremum takes the same value whether $\mathcal{N}$ ranges over all tracial von Neumann algebras, over all separable tracial von Neumann algebras, or over all separable $\mathrm{II}_1$ factors.

## Proof sketch

The proof combines three steps:

1. *Ultrapower embedding criterion and Łoś's theorem.* Tracial ultrapowers agree with continuous-logic ultrapowers and satisfy Łoś's theorem (Farah, Hart, and Sherman II, Section 4.1, Propositions 4.1 and 4.3, pp. 9-10), yielding the criterion $\mathcal{M} \hookrightarrow \mathcal{N}^{\mathcal{U}} \iff \mathrm{Th}_\forall(\mathcal{M}) \le \mathrm{Th}_\forall(\mathcal{N})$ of item 1 (Farah, Hart, and Sherman III, Section 6.1, equation (6.1), p. 11) and ensuring that ultraproducts of tracial von Neumann algebras (respectively, $\mathrm{II}_1$ factors) remain models of $T_{\mathrm{Tr}}$ (respectively, $T_{\mathrm{II}_1}$).
2. *Downward Löwenheim-Skolem theorem for continuous logic.* Because the language $\mathcal{L}_{\mathrm{Tr}}$ is separable, every tracial von Neumann algebra (respectively, $\mathrm{II}_1$ factor) $\mathcal{N}$ contains a separable elementary submodel $\mathcal{N}_0 \prec \mathcal{N}$ with the same theory and universal theory, still modeling $T_{\mathrm{Tr}}$ (respectively, $T_{\mathrm{II}_1}$; Farah, Hart, and Sherman II, Section 4.2, Theorem 4.6 and Corollary 4.7, pp. 10-11; Goldbring and Hart 2016, Section 2, Remark 2.6, p. 5). Applied to the compact upward-directed class of universal theories of $\mathrm{II}_1$ factors (or to an infinite tensor or free product $\mathcal{S}_0$ containing copies of all separable $\mathrm{II}_1$ factors), this yields a separable $\mathrm{II}_1$ factor $\mathcal{S}$ realizing $\sup_{\mathcal{N}} \sigma^{\mathcal{N}}$ over all separable $\mathrm{II}_1$ factors and reduces $\sup_{\mathcal{N}} \sigma^{\mathcal{N}}$ over all tracial von Neumann algebras (or $\mathrm{II}_1$ factors) to separable models (Farah, Hart, and Sherman III, Lemma 6.2 and Example 6.4(2), pp. 11-12; Arulseelan and Manzoor, Section 4.1, p. 7).
3. *Embedding separable tracial von Neumann algebras into separable $\mathrm{II}_1$ factors.* Every separable tracial von Neumann algebra $\mathcal{N}$ embeds via a unital trace-preserving $*$-algebra homomorphism into a separable $\mathrm{II}_1$ factor, for example via its free product with the hyperfinite $\mathrm{II}_1$ factor $\mathcal{R}$ (Arulseelan and Manzoor, Section 4.1, p. 7, citing Ueda, Theorem 3.4, pp. 5-6 of arXiv:1011.5017v3). Combining this with steps 1 and 2 shows that $\mathcal{S}$ is locally universal for all tracial von Neumann algebras and that $\sigma^{\mathcal{S}} = \sup_{\mathcal{N}} \sigma^{\mathcal{N}}$ coincides across all three classes in item 3.

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Locally universal tracial von Neumann algebra](locally-universal-tracial-von-neumann-algebra.md)

## Proof depends on

- [Recursive axiomatizability of tracial von Neumann algebras and II₁ factors](recursive-axiomatizability-of-tracial-von-neumann-algebras.md)

## Sources

- I. Farah, B. Hart, and D. Sherman, "Model theory of operator algebras III: Elementary equivalence and $\mathrm{II}_1$ factors", *Bulletin of the London Mathematical Society* 46(4):609-628, 2014, doi:10.1112/blms/bdu012 (not read; unverified); read as arXiv:1111.0998v1, <https://arxiv.org/abs/1111.0998v1>: Sections 6.1-6.2, equation (6.1), Lemma 6.2, Definition 6.3, and Example 6.4(2), pp. 11-12.
- I. Farah, B. Hart, and D. Sherman, "Model theory of operator algebras II: Model theory", *Israel Journal of Mathematics* 201:477-505, 2014, doi:10.1007/s11856-014-1046-7 (not read; unverified); read as arXiv:1004.0741v5, <https://arxiv.org/abs/1004.0741v5>: Sections 4.1-4.2 and 4.4, Propositions 4.1 and 4.3, Theorem 4.6, Corollary 4.7, and Corollary 4.15(1) (cited as Corollary 4.14 in part III), pp. 9-13.
- Y. Ueda, "Factoriality, type classification and fullness for free product von Neumann algebras", *Advances in Mathematics* 228(5):2647-2671, 2011, doi:10.1016/j.aim.2011.07.013 (not read; unverified); read as arXiv:1011.5017v3, <https://arxiv.org/abs/1011.5017v3>: Theorem 3.4, pp. 5-6.
- I. Goldbring and B. Hart, "Computability and the Connes Embedding Problem", *Bulletin of Symbolic Logic* 22(2):238-248, 2016, doi:10.1017/bsl.2016.5 (not read; unverified); read as arXiv:1308.2638v1, <https://arxiv.org/abs/1308.2638v1>: Section 2, Remark 2.6, p. 5.
- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 4.1, p. 7.
