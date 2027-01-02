# Spherical Laughlin gap bound with coefficient one hundredth, as a statement

At flux $Q=3(N-1)$, use tensors $\psi(a)$ indexed by $a\in\{0,\dots,Q\}^N$ that change sign under swaps of distinct particle positions. Put $[Q]_k=Q(Q-1)\cdots(Q-k+1)$ with $[Q]_0=1$. Define $b_{Qp}(x,y)=0$ unless $x+y=p+1$, in which case

$$
b_{Qp}(x,y)=\frac{x-y}{\sqrt2}\sqrt{\frac{[Q]_x[Q]_y p!}{Q[2Q-2]_p x!y!}}.
$$

The energy $\mathcal E_Q$ is the sum over $i<j$, $0\leq p<2Q-1$, and assignments of the other particles, of the squared modulus of $\sum_{x,y} b_{Qp}(x,y)\psi(a_{i\gets x,j\gets y})$. Define $L_Q(a)$ by taking the coefficient of $\prod_i u_i^{Q-a_i}v_i^{a_i}$ in $\prod_{i<j}(u_iv_j-u_jv_i)^3$ and dividing it by $\prod_i\sqrt{\binom Q{a_i}}$. This is the statement that there exists $N_0\geq2$ such that for every $N\geq N_0$ and all antisymmetric $\psi$, $\mathcal E_Q(\psi)\geq(1/100)\inf_{c\in\mathbb C}\sum_a|\psi(a)-cL_Q(a)|^2$.

Lemm, Nachtergaele, Warzel and Young (2026, Section 1) called the question "to prove the positivity of the excitation gap above the ground state uniformly in the system size" a famous open problem for fractional quantum Hall systems, known as Haldane's conjecture. They recalled that a uniform spectral gap had been proved for truncated pseudopotential Hamiltonians and wrote that "establishing the full conjecture even with the new methods presented here would require considerable further work". The statement here is a gap bound of this kind for the coefficient-one $V_1$ interaction above the Laughlin state at filling $1/3$ on the sphere. A proof of a stronger form of the statement here, with coefficient $1/25$, has been claimed in an OpenAI preprint, "A Fock-space inequality and the Laughlin spectral gap" (24 September 2026).

## Proof depends on

- [Spherical Laughlin gap bound with coefficient one twenty-fifth, as a statement](spherical-laughlin-gap-one-twenty-fifth.md).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Laughlin.mainTarget_proved` in the challenge file [lean/ComparatorChallenges/Laughlin.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Laughlin.lean#L56-L62), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Laughlin.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/269.md)
- M. Lemm, B. Nachtergaele, S. Warzel and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics 67 (2026), 011901, <https://doi.org/10.1063/5.0292975>: abstract and Section 1; read in the arXiv version, <https://arxiv.org/abs/2507.18814v1>.
- OpenAI, *A Fock-space inequality and the Laughlin spectral gap* (24 September 2026, released in the openai/math repository), Corollary 1.2 (with coefficient $1/25$), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
