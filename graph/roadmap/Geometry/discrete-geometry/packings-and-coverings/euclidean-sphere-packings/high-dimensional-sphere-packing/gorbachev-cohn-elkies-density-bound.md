# The Gorbachev–Cohn–Elkies density bound

Let $d$ be a positive integer, let $\Delta_d$ be the supremum of the upper densities of packings in $\mathbb R^d$, as the page [upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md) defines them, and let $B_d$ be the [full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md), with its admissible functions, its Fourier convention with kernel $e^{-2\pi i x\cdot\xi}$ and $V_d=\pi^{d/2}/\Gamma(d/2+1)$. Then

$$\Delta_d\ \le\ B_d .$$

Cohn and Elkies state this for the center density, under their own notion of admissibility: a continuous function $f:\mathbb R^n\to\mathbb R$ is admissible in their sense when, for some $\delta>0$, both $|f(x)|$ and $|\widehat f(x)|$ are bounded above by a constant times $(1+\|x\|)^{-n-\delta}$. Their theorem says that such an $f$, not identically zero, with $f(x)\le0$ for $\|x\|\ge1$ and $\widehat f\ge0$ everywhere, bounds the center density of $n$-dimensional sphere packings by $f(0)/(2^n\widehat f(0))$. The quotient is an ordinary one when $\widehat f(0)>0$; if $\widehat f(0)=0$, as for $(1-2x^2)e^{-x^2}$ in dimension $1$, it is read as $+\infty$ and the bound says nothing. Continuity cannot be dropped: in dimension $1$, resetting $(1-x^2)e^{-x^2}$ to $0$ at the origin leaves its Fourier transform unchanged and would give the bound $0$. The full bound above asks for $\widehat f(0)>0$.

Four steps bridge their statement and the one above. A real Schwartz function is continuous and decays faster than any power, with its transform, and so satisfies their conditions, so the admissible functions of the full bound are admissible in their sense. Their Fourier convention carries the opposite sign in the kernel, which replaces $\widehat f$ by $\xi\mapsto\widehat f(-\xi)$ and so changes neither the hypotheses nor $\widehat f(0)$ for a real $f$. And the density of a packing is $V_d$ times its center density, so multiplying their bound by $V_d$ and taking the infimum over admissible functions gives the bound for their density. The folder's upper density takes the ratio on balls about the origin, so it is at most Cohn and Elkies' upper density, which takes the supremum over all centers (their Appendix A); and both are unchanged by scaling, so the separation may be taken to be $1$. Hence $\Delta_d\le B_d$.

## Depends on

- [Upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md)
- [Full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md)

## Proof depends on

- [Periodic packings approach the greatest packing density](periodic-packings-approach-the-density.md), which reduces the bound to periodic packings; the folder's upper density is at most the source's supremum over centers, so $\Delta_d$ is at most the maximum density the source's appendix works with.
- [Poisson summation formula in Euclidean space](../../../../../Analysis/harmonic-analysis/fourier-series/tsum-eq-tsum-fourier-euclidean-space.md), which is stated for $\mathbb Z^\iota$ and carried to the period lattice of such a packing by the linear change of variables taking that lattice to $\mathbb Z^d$.

## Sources

- H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, read in [arXiv:math/0110009v3](https://arxiv.org/abs/math/0110009v3) of 3 September 2003, which carries the pagination of the published version: §2, Definition 2.2 (admissibility) and the Fourier convention $\widehat f(t)=\int_{\mathbb R^n}f(x)e^{2\pi i\langle x,t\rangle}\,dx$ on p. 693; §3, Theorem 3.1; and Appendix A. Published as *Annals of Mathematics* 157 (2003), 689–714, <https://doi.org/10.4007/annals.2003.157.689>. Cohn and Elkies credit Gorbachev with an independent proof, just before that theorem; the name of this page follows that remark.
- D. V. Gorbachev, *Extremal problem for entire functions of exponential spherical type, connected with the Levenshtein bound on the sphere packing density in $\mathbb R^n$* (Russian), *Izvestiya of the Tula State University, Ser. Mathematics Mechanics Informatics* 6 (2000), 71–78, as Cohn and Elkies' reference [Go]; not consulted.
- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §1, p. 2, where the bound appears as (4) with the definitions (2) and (3) and is attributed to Gorbachev and to Cohn and Elkies (not read; unverified).
