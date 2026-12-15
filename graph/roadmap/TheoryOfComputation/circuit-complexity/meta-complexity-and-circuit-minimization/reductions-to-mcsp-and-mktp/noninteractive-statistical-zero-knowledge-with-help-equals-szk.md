# Non-interactive statistical zero knowledge with help equals SZK

Non-interactive statistical zero knowledge with input-dependent help has exactly the power of interactive statistical zero knowledge:

$$
\mathsf{NISZK}_h=\mathsf{SZK}.
$$

## Expansion

Known unstated proof prerequisites needed before this page is ready for formalization:

- Statistical Difference $\mathrm{SD}^{2/3,1/3}$ is complete for $\mathsf{HVSZK}$ (Sahai–Vadhan), as recalled on the Promise-SZK page.
- The fact of Goldreich, Sahai and Vadhan recalled as Fact 40 of Chailloux, Ciocan, Kerenidis and Vadhan: with $X'=X^{\otimes3}$ and $Y'=Y^{\otimes3}$ and $n$ their output length, if a pair $(X,Y)$ is a yes-instance of Entropy Difference then, for every $t\in\{1,\dots,n\}$, $(X',t)$ is a yes-instance of Entropy Approximation or $(Y',t)$ is a yes-instance of its complement, and if it is a no-instance then, for some $t$, $(X',t)$ is a no-instance of Entropy Approximation and $(Y',t)$ a no-instance of its complement.
- The complement of Entropy Approximation is in $\mathsf{NISZK}_h$, by a reduction to Image Intersection Density (Chailloux, Ciocan, Kerenidis and Vadhan, Section 6.3, Lemma 41).
- Closure of $\mathsf{NISZK}_h$ under the conjunction of polynomially many instances and under the disjunction of two instances (Section 6.4, Definitions 43–44 and Lemmas 45–46), proved on Image Intersection Density.
- Completeness for $\mathsf{NISZK}_h$ of Image Intersection Density with constant thresholds, whose yes-instances are pairs of samplers at statistical distance at most $1/3$ and whose no-instances have mutual disjointness at least $2/3$ (Section 4.1, Theorem 33). Chailloux, Ciocan, Kerenidis and Vadhan derive it from Ben-Or and Gutfreund's completeness result, whose polarized form is $\mathrm{PIID}$, with their polarization lemma (Section 6.1, Lemma 38, with Lemma 12 for passing from disjointness to mutual disjointness).

## Depends on

- [Non-interactive statistical zero knowledge with help](noninteractive-statistical-zero-knowledge-with-help.md)
- [Promise-SZK and HVSZK: statistical zero-knowledge proofs for promise problems](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/promise-szk-and-hvszk.md)

## Proof depends on

- [Polarized Image Intersection Density is complete for non-interactive statistical zero knowledge with help](polarized-image-intersection-density-is-complete-for-niszk-h.md)
- [Okamoto: SZK is closed under complement](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/okamoto-szk-closed-under-complement.md)
- [Goldreich–Sahai–Vadhan: honest-verifier SZK equals general SZK](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/honest-verifier-szk-equals-general-szk.md)
- [The Entropy Difference problem ED](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/entropy-difference-problem.md)
- [Goldreich–Vadhan: every HVSZK problem Karp-reduces to Entropy Difference](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/every-hvszk-problem-reduces-to-ed.md)
- [Non-interactive statistical zero knowledge NISZK in the common random string model](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/niszk-common-random-string.md)
- [Goldreich–Sahai–Vadhan: Statistical Difference from Uniform and Entropy Approximation are NISZK-complete](../../../randomized-and-quantum-complexity/interactive-proofs/statistical-zero-knowledge-structure/sdu-and-ea-niszk-complete.md)

## Proof outline

For $\mathsf{NISZK}_h\subseteq\mathsf{SZK}$, use Image Intersection Density with constant thresholds, which is complete for $\mathsf{NISZK}_h$. Its yes-instances are pairs of samplers at statistical distance at most $1/3$. Its no-instances have mutual disjointness at least $2/3$, which forces statistical distance at least $2/3$. The identity map therefore reduces Image Intersection Density to the complement of $\mathrm{SD}^{2/3,1/3}$. Since $\mathrm{SD}^{2/3,1/3}$ is in $\mathsf{HVSZK}=\mathsf{SZK}$ and $\mathsf{SZK}$ is closed under complement, every problem in $\mathsf{NISZK}_h$ is in $\mathsf{SZK}$. Ben-Or and Gutfreund obtain this inclusion differently: a non-interactive proof with help is a proof with help whose only message comes from the prover, and they show that statistical zero knowledge with help equals $\mathsf{SZK}$.

For $\mathsf{SZK}\subseteq\mathsf{NISZK}_h$, every problem in $\mathsf{SZK}=\mathsf{HVSZK}$ reduces to Entropy Difference, so it suffices to put Entropy Difference in $\mathsf{NISZK}_h$. By the Goldreich–Sahai–Vadhan fact above, Entropy Difference reduces to a conjunction, over $t$, of disjunctions of an instance of Entropy Approximation and an instance of its complement. Entropy Approximation is in $\mathsf{NISZK}$, which is contained in $\mathsf{NISZK}_h$ because a uniform reference string is a special case of help; its complement is in $\mathsf{NISZK}_h$ by the reduction to Image Intersection Density. Closure of $\mathsf{NISZK}_h$ under these conjunctions and disjunctions, proved by polarizing instances of Image Intersection Density and combining them by products and by an XOR construction, puts Entropy Difference in $\mathsf{NISZK}_h$.

## Sources

- A. Chailloux, D. F. Ciocan, I. Kerenidis and S. Vadhan, "Interactive and Noninteractive Zero Knowledge are Equivalent in the Help Model", *Theory of Cryptography Conference (TCC 2008)*, Lecture Notes in Computer Science 4948, pp. 501–534, 2008, https://doi.org/10.1007/978-3-540-78524-8_28, Section 6: Theorem 39 ($\mathsf{SZK}=\mathsf{NISZK}_h$), p. 519, and its proof in Sections 6.1–6.5, pp. 518–522, with Lemma 38 (polarization), Fact 40, Lemma 41, Definitions 43–44, Lemmas 45–46 and Corollary 47; Theorem 33 (Image Intersection Density with constant thresholds), p. 515; Definition 11, the remark after it that disjointness $\alpha$ forces statistical difference at least $\alpha$, and Lemma 12, p. 509; Theorem 24, pp. 512–513, on the $\mathsf{SZK}$-completeness of Statistical Difference, stated there with the close pairs as yes-instances.
- M. Ben-Or and D. Gutfreund, "Trading Help for Interaction in Statistical Zero-Knowledge Proofs", *Journal of Cryptology* 16(2):95–116, 2003, https://doi.org/10.1007/s00145-002-0113-0, Section 3, Theorem 11 ($\mathsf{SZK}|_h=\mathsf{SZK}$), p. 101, the route by which they obtain $\mathsf{NISZK}|_h\subseteq\mathsf{SZK}$.
