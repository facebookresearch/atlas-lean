# Planar Laughlin gap on homogeneous occupation blocks, as a statement

For fixed $N\geq0$, an input is a sequence of vectors $\psi_L$ ($L\geq0$) in exterior algebras on orbitals $0,\ldots,L$, written in increasing occupation order. At block $L$, coefficients vanish unless the subset has size $N$ and its orbitals sum to $L$. Let $P_{L,p}=\sum_{i,j=0}^{L} c_{pij}a_ja_i$, with signed exterior annihilation $a_i$ and real $c_{pij}=0$ unless $i+j=p+1$, in which case $c_{pij}=\tfrac12(i-j)\sqrt{p!/(2^p i!j!)}$. Put $H_L=\sum_{p=0}^{2L}P_{L,p}^*P_{L,p}$. This is the statement that, with extended nonnegative sums,

$$
\frac{4616733319001}{10^{14}}\sum_{L\geq0}\sum_{p=0}^{2L}\|P_{L,p}\psi_L\|^2\leq \sum_{L\geq0}\|H_L\psi_L\|^2.
$$

There is no assumed global square summability and the constant is the endpoint itself.

Lemm, Nachtergaele, Warzel and Young (2026, Section 1) called the question "to prove the positivity of the excitation gap above the ground state uniformly in the system size" a famous open problem for fractional quantum Hall systems, known as Haldane's conjecture. They recalled that a uniform spectral gap had been proved for truncated pseudopotential Hamiltonians and wrote that "establishing the full conjecture even with the new methods presented here would require considerable further work". The statement here is a uniform bound of this kind for the coefficient-one pair interaction in relative degree one in the planar lowest Landau level, on every homogeneous occupation block. A proof of the statement here has been claimed in an OpenAI preprint, "A Fock-space inequality and the Laughlin spectral gap" (24 September 2026), as a planar corollary of its spherical estimate.

## Expansion

- Add pages, each with its source (the OpenAI preprint cited below), for: the identification of the planar lowest Landau level used there and the convergence of the spherical matrix entries to the planar ones (Section 7); the planar spectral gap (Corollary 7.1).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Laughlin.planar_gap` in the challenge file [lean/ComparatorChallenges/LaughlinPlanar.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LaughlinPlanar.lean#L75-L78), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/LaughlinPlanar.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/269.md)
- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>: abstract and Section 1; read in the arXiv version, <https://arxiv.org/abs/2507.18814v1>.
- OpenAI, *A Fock-space inequality and the Laughlin spectral gap* (24 September 2026, released in the openai/math repository), Section 7 ("A planar corollary"), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
