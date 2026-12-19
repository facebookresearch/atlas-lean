# Upper computable enumerability of the universal theory of a locally universal tracial von Neumann algebra

**Theorem (Goldbring and Hart).**

1. *General embedding-problem criterion.* Let $\mathcal{L}$ be a computable continuous first-order language and $\mathcal{M}$ a metric $\mathcal{L}$-structure. Say that the *$\mathcal{M}$-embedding problem* ($\mathcal{M}\mathrm{EP}$) has a positive solution if there is an effectively enumerable subset $T$ of the restricted theory of $\mathcal{M}$ ($\mathcal{M} \models T$) such that every $\mathcal{L}$-structure $\mathcal{N} \models T$ embeds into an ultrapower of $\mathcal{M}$ (Goldbring and Hart, Definition 5.1, p. 10). If the $\mathcal{M}\mathrm{EP}$ has a positive solution, then for every nonnegative restricted universal $\mathcal{L}$-sentence $\sigma$,

$$\sigma^{\mathcal{M}} = \sup\{\sigma^{\mathcal{N}} : \mathcal{N} \models T\} = \inf\{r \in \mathbb{Q}^{>0} : T \vdash \sigma \mathbin{\dot-} r\},$$

and consequently the universal theory $\mathrm{Th}_\forall(\mathcal{M})$ is upper computably enumerable: there is an algorithm enumerating all pairs $(\sigma, r)$ with $\sigma$ nonnegative restricted universal, $r \in \mathbb{Q}^{>0}$, and $\sigma^{\mathcal{M}} < r$ (Goldbring and Hart, Theorem 5.2, p. 10).

2. *Locally universal tracial von Neumann algebras.* If $\mathcal{S}$ is any locally universal tracial von Neumann algebra, then $T_{\mathrm{Tr}}$ witnesses a positive solution to the $\mathcal{S}\mathrm{EP}$ (Goldbring and Hart, Theorem 5.6, p. 11), and hence $\mathrm{Th}_\forall(\mathcal{S})$ is upper computably enumerable.

## Remarks

The source's claims beyond the statement above. Goldbring and Hart (arXiv:2006.05629v3, Definition 2.6, p. 6, and Theorem 5.2, p. 10) and Arulseelan and Manzoor (arXiv:2508.21709v2, Definition 2.2, p. 3, and Section 4.2, p. 7) state the conclusion as "weakly effectively enumerable" with $\sigma^{\mathcal{M}} \le r$ in their definition; this page states the strict form (upper computable enumerability as in Goldbring and Hart, arXiv:1308.2638v1, Section 5, p. 8).

## Depends on

- [Continuous logic of tracial von Neumann algebras](tracial-von-neumann-algebras-and-continuous-logic.md)
- [Computable universal theory, upper computable enumerability, and computable presentations](computable-universal-theory-and-presentations.md)
- [Locally universal tracial von Neumann algebra](locally-universal-tracial-von-neumann-algebra.md)

## Proof depends on

- [Pavelka-style completeness for continuous first-order logic](pavelka-completeness-for-continuous-logic.md)
- [Recursive axiomatizability of tracial von Neumann algebras and II₁ factors](recursive-axiomatizability-of-tracial-von-neumann-algebras.md)
- [Existence and universal theory of locally universal tracial von Neumann algebras](existence-and-universal-theory-of-locally-universal-tracial-vnas.md)

## Sources

- I. Goldbring and B. Hart, "The universal theory of the hyperfinite $\mathrm{II}_1$ factor is not computable", *Bulletin of Symbolic Logic* 30(2):181-198, 2024, doi:10.1017/bsl.2024.7 (not read; unverified); read as arXiv:2006.05629v3, <https://arxiv.org/abs/2006.05629v3>: Section 5, Definition 5.1, Theorem 5.2, and Theorem 5.6, pp. 10-11.
- I. Goldbring and B. Hart, "Computability and the Connes Embedding Problem", *Bulletin of Symbolic Logic* 22(2):238-248, 2016, doi:10.1017/bsl.2016.5 (not read; unverified); read as arXiv:1308.2638v1, <https://arxiv.org/abs/1308.2638v1>: Section 5, p. 8.
- J. Arulseelan and A. Manzoor, "The universal theory of locally universal tracial von Neumann algebras is not computable", *International Mathematics Research Notices* 2026(7), article rnag060, 2026, doi:10.1093/imrn/rnag060 (not read; unverified); read as arXiv:2508.21709v2, <https://arxiv.org/abs/2508.21709v2>: Section 4.2, p. 7.
