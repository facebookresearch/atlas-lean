# The Gorbachev–Cohn–Elkies density bound

Let $\Delta_d$ be the supremum of the upper densities of packings in $\mathbb R^d$, as the page [upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md) defines them, and let $B_d$ be the [full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md), with its admissible functions, its Fourier convention with kernel $e^{-2\pi i x\cdot\xi}$ and $V_d=\pi^{d/2}/\Gamma(d/2+1)$. Then

$$\Delta_d\ \le\ B_d .$$

Cohn and Elkies state this for the center density, under their own notion of admissibility: a function $f:\mathbb R^n\to\mathbb R$ is admissible in their sense when, for some $\delta>0$, both $|f(x)|$ and $|\widehat f(x)|$ are bounded above by a constant times $(1+|x|)^{-n-\delta}$. Their theorem says that such an $f$, not identically zero, with $f(x)\le0$ for $|x|\ge1$ and $\widehat f\ge0$ everywhere, bounds the center density of $n$-dimensional sphere packings by $f(0)/(2^n\widehat f(0))$.

Three steps bridge their statement and the one above. A real Schwartz function decays faster than any power and so satisfies their decay condition, so the admissible functions of the full bound are admissible in their sense. Their Fourier convention carries the opposite sign in the kernel, which replaces $\widehat f$ by $\xi\mapsto\widehat f(-\xi)$ and so changes neither the hypotheses nor $\widehat f(0)$ for a real $f$. And the density of a packing is $V_d$ times its center density, so multiplying their bound by $V_d$ and taking the infimum over admissible functions gives the bound for their density. The folder's upper density takes the ratio on balls about the origin, so it is at most Cohn and Elkies' upper density, which takes the supremum over all centres (their Appendix A); and both are unchanged by scaling, so the separation may be taken to be $1$. Hence $\Delta_d\le B_d$.

## Depends on

- [Upper density of a Euclidean sphere packing](upper-density-of-a-sphere-packing.md)
- [Full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md)

## Sources

- H. Cohn and N. Elkies, "New upper bounds on sphere packings I", *Annals of Mathematics* 157 (2003), 689–714, <https://doi.org/10.4007/annals.2003.157.689>; read in [arXiv:math/0110009](https://arxiv.org/abs/math/0110009): §2, Definition 2.2 (admissibility) and the conventions of p. 693, §3, Theorem 3.1, and Appendix A. Of Gorbachev's independent work the paper writes, just before that theorem, that "Gorbachev [Go] has independently discovered essentially the same result, with a slightly different proof". The published version's numbering and text were not checked.
- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): §1, p. 2, where the bound appears as (4) with the definitions (2) and (3) and is attributed to Gorbachev and to Cohn and Elkies.
