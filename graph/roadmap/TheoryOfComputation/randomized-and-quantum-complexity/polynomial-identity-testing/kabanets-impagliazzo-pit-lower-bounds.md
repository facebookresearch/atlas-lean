# Derandomizing ACIT implies circuit lower bounds (Kabanets–Impagliazzo)

The following three assumptions cannot hold simultaneously:

1. $\mathsf{NEXP} \subseteq \mathsf{P}/\mathrm{poly}$,
2. the permanent $\mathrm{Perm}$ of integer matrices is computable by polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions,
3. $\mathrm{ACIT}$ over $\mathbb{Z}$ belongs to $\mathsf{NSUBEXP} = \bigcap_{\epsilon > 0} \mathrm{NTIME}(\lceil 2^{n^\epsilon} \rceil)$.

Equivalently, if $\mathrm{ACIT}$ over $\mathbb{Z}$ belongs to $\mathsf{NSUBEXP}$ (in particular, if $\mathrm{ACIT}$ over $\mathbb{Z}$ is in $\mathsf{P}$ or $\mathsf{NP}$), then either $\mathsf{NEXP} \not\subseteq \mathsf{P}/\mathrm{poly}$ or $\mathrm{Perm}$ is not computable by polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [Subexponential time classes and infinitely-often classes](subexponential-and-infinitely-often-classes.md)
- [The complexity class NEXP](../../complexity-classes/time-and-space-complexity-classes/nexp.md)
- [Polynomial time with polynomial advice](../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [Permanent of an encoded 0-1 matrix](../../counting-complexity/complexity-of-the-permanent/perm-fun.md)

## Proof depends on

- [Impagliazzo–Kabanets–Wigderson easy witness lemma for NEXP](../../circuit-complexity/algorithmic-method-nqp-and-almost-everywhere-bounds/easy-witness-ikw.md): gives $\mathsf{NEXP} = \mathsf{MA}$ from assumption (1) (Kabanets and Impagliazzo, Theorem 2.9, p. 10)
- [MA is contained in PH](../arthur-merlin-and-merlin-arthur-classes/ma-subset-ph.md)
- [The polynomial hierarchy is contained in PSPACE](../../complexity-classes/polynomial-hierarchy/ph-subset-pspace.md)
- [PSPACE is contained in EXP](../../complexity-classes/containments-between-time-and-space-classes/pspace-subset-exp.md): together with the two preceding inclusions, yields $\mathsf{MA} \subseteq \mathsf{EXP}$, hence $\mathsf{NEXP} = \mathsf{MA} = \mathsf{EXP} = \mathsf{coNEXP}$
- [Toda's theorem: PH is contained in P^#P](../../counting-complexity/toda.md): together with $\mathsf{coNEXP} = \mathsf{MA} \subseteq \mathsf{PH}$, yields $\mathsf{coNEXP} \subseteq \mathsf{P}^{\#\mathsf{P}}$ (Corollary 2.10 and equation (4.2), pp. 11, 23)
- [Graph of 0-1 permanent from arithmetic circuits and ACIT](permanent-graph-from-acit.md): places the graph of 0-1 Permanent in $\mathsf{NSUBEXP}$ from assumptions (2) and (3)
- [Collapsing P^#P from the graph of 0-1 permanent](permanent-graph-collapses-p-sharp-p.md): yields $\mathsf{P}^{\#\mathsf{P}} \subseteq \mathsf{NSUBEXP}$ (equation (4.3), p. 23)
- [coNEXP is not contained in io-NTIME(2^n)](conexp-not-in-io-ntime-exp.md): contradicts $\mathsf{coNEXP} \subseteq \mathsf{NSUBEXP}$

## Remarks

The source's claims beyond the statement above. In Kabanets and Impagliazzo (author's copy): Remark 4.4 (p. 23) notes that strengthening assumption (3) to $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\mathsf{NP}$ allows weakening assumption (2) to $2^{n^\epsilon}$-size arithmetic circuits for $\mathrm{Perm}$ for every $\epsilon > 0$; Theorem 4.5 (pp. 23–24) strengthens the impossibility to $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\bigcap_{\epsilon > 0} \mathrm{io}\text{-}\mathrm{NTIME}(2^{n^\epsilon})$ using Lemma 2.14 (p. 12); Theorem 4.7 (p. 24) and Corollary 4.8 (p. 25) show that $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\mathsf{NP}$ (which follows from $\mathsf{BPP} = \mathsf{P}$ or $\mathsf{RP} = \mathsf{ZPP}$ via [Arithmetic circuit identity testing over the integers is in coRP](acit-in-corp.md)) implies either $\mathsf{NEXP} \cap \mathsf{coNEXP} \not\subseteq \mathsf{P}/\mathrm{poly}$ or that $\mathrm{Perm}$ has no polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions; Theorems 4.9 and 4.12 (pp. 25–26) prove analogous impossibilities for $\mathrm{AFIT}$ and $\mathrm{SDIT}$ over $\mathbb{Z}$ against polynomial-size division-free arithmetic formulas for $\mathrm{Perm}$ via Valiant's determinant universality (Theorem 4.10, p. 25, citing Valiant 1979a (not read; unverified)); Theorem 5.2 (p. 27) proves unconditionally that either $\mathrm{Perm}$ over $\mathbb{Z}$ has no polynomial-size arithmetic circuits or $\mathsf{NEXP}^{\mathsf{RP}} \not\subseteq \mathsf{P}/\mathrm{poly}$; and Theorem 7.7 (pp. 36–38) proves a partial converse deriving deterministic subexponential-time (or, from $2^{m^{\Omega(1)}}$ lower bounds, quasipolynomial-time $2^{\mathrm{polylog}(n)}$) identity testing for polynomial-size, polynomial-degree circuits from superpolynomial arithmetic circuit lower bounds for an exponential-time computable multilinear polynomial family, using [Combinatorial designs for the Nisan–Wigderson generator](../../pseudorandomness-and-one-way-functions/derandomization/combinatorial-designs-for-the-nisanwigderson.md) (Lemma 2.23, p. 17) and Kaltofen's multivariate factoring algorithm (Theorem 7.2, p. 33, citing Kaltofen 1989 (not read; unverified)).

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §4.1, Theorem 4.1, pp. 22–23 (with §2.1, Corollary 2.10, p. 11; Remark 4.4, p. 23; Theorem 4.5, pp. 23–24; Theorem 4.7, p. 24; Corollary 4.8, p. 25; Theorems 4.9, 4.10, and 4.12, pp. 25–26; Theorem 5.2, p. 27; Theorem 7.7, pp. 36–38). Note on notation: Kabanets and Impagliazzo write $\subset$ for non-strict inclusion $\subseteq$.
- A. Shpilka and A. Yehudayoff, "Arithmetic Circuits: A Survey of Recent Results and Open Questions", *Foundations and Trends in Theoretical Computer Science* 5(3–4) (2010), 207–388, <https://doi.org/10.1561/0400000039> (not read; unverified), read as the authors' copy dated 10 March 2011 (<https://www.cs.tau.ac.il/~shpilka/publications/SY10.pdf>), whose page numbers are used: §4.3, Theorem 4.5, pp. 60–61 (stated for division-free arithmetic circuits over $\mathbb{Z}$).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007 (<https://theory.cs.princeton.edu/complexity/book.pdf>): §16.3, Theorems 16.21 and 16.23, pp. 293–296 (PDF pp. 309–312, for $\mathrm{ZEROP} \in \mathsf{P}$).
