# Banaszczyk's conjectures on Euclidean signed series and rearrangements

For $d\ge1$ let $B_2^d$ be the closed Euclidean unit ball of $\mathbb R^d$. For $m\ge1$ let $\mathrm{ss}(B_2^d;m)$ be the smallest $t>0$ such that for each sequence $x_1,\dots,x_m\in B_2^d$ there are signs $\varepsilon_1,\dots,\varepsilon_m=\pm1$ with $\varepsilon_1x_1+\dots+\varepsilon_kx_k\in tB_2^d$ for $k=1,\dots,m$, and let $\mathrm{st}(B_2^d;m)$ be the smallest $t>0$ such that for each sequence $x_1,\dots,x_m\in B_2^d$ with $x_1+\dots+x_m=0$ there is a permutation $\pi$ of $\{1,\dots,m\}$ with $x_{\pi(1)}+\dots+x_{\pi(k)}\in tB_2^d$ for $k=1,\dots,m$. The *signed-series constant* and the *Steinitz constant* of $B_2^d$ are $\mathrm{ss}(B_2^d)=\sup_m\mathrm{ss}(B_2^d;m)$ and $\mathrm{st}(B_2^d)=\sup_m\mathrm{st}(B_2^d;m)$.

Banaszczyk states the conjectures that

$$\mathrm{ss}(B_2^d)=O(d^{1/2})\quad\text{and}\quad\mathrm{st}(B_2^d)=O(d^{1/2})\qquad\text{as }d\to\infty.$$

## Depends on
Finite vector sequences, the Euclidean norm and its unit ball, signs, permutations and prefix sums.

## Remarks

Bárány and the preprint below call only the second the conjecture. Bárány states it for the Steinitz constant $S(B)$: "It has been conjectured that S(B₂ᵈ) = O(d^{1/2}). But even the much weaker S(B₂ᵈ) = o(d) estimate seems to be out of reach though quite a few mathematicians have tried." (Section 3, "The story of the Steinitz lemma"). The preprint writes, for the Euclidean Steinitz constant $S_2(d)$: "The Euclidean Steinitz–Bergström conjecture asks whether S₂(d) = O(√d)." (Section 1, p. 2).

**Known bounds.** The Steinitz lemma goes back to Steinitz: "The first complete proof, from 1913, is due to Steinitz" (Bárány, Section 2). For the unit ball $B$ of any norm on $\mathbb R^d$ and a finite set $V\subset B$ with sum zero, "there is an ordering $v_1, v_2, \dots, v_n$ of the elements of $V$ such that for all $k\in[n]$, $\sum_{i=1}^k v_i\in dB$" (Bárány, Theorem 2.1, whose proof is "due to Grinberg and Sevastyanov"). In the plane, "In 1931 Bergström [9] proved that S(B₂) = √5/2 for d = 2" (Bárány, Section 3).

**A claimed resolution.** OpenAI's preprint "The Euclidean Steinitz–Bergström theorem" (September 24, 2026) states both parts with one absolute constant, for every sequence in the Euclidean unit ball of $\mathbb R^d$ and every zero-sum family there (its Theorems 1.1 and 1.2), and says that this "determines the Euclidean Steinitz constant up to absolute factors, S₂(d) = Θ(√d), and resolves the Euclidean Steinitz–Bergström conjecture" (abstract). The source is an unrefereed preprint.

## Sources

- W. Banaszczyk, "On series of signed vectors and their rearrangements", Random Structures & Algorithms 40(3) (2012), 301–316, <https://doi.org/10.1002/rsa.20373>.
- I. Bárány, "On the power of linear dependencies", in *Building Bridges*, Bolyai Society Mathematical Studies, Springer (2008), 31–45, <https://doi.org/10.1007/978-3-540-85221-6_1>: Theorem 2.1 and Section 3 ("The story of the Steinitz lemma").
- V. S. Grinberg and S. V. Sevast'yanov, "Value of the Steinitz constant", Functional Analysis and Its Applications 14 (1980), 125–126, <https://doi.org/10.1007/BF01086559>, as Bárány cites it.
- OpenAI, "The Euclidean Steinitz–Bergström theorem", preprint, September 24, 2026, abstract, Section 1 (p. 2) and Theorems 1.1 and 1.2, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026/The-Euclidean-Steinitz-Bergstrom-theorem-September-24-2026.pdf>.
