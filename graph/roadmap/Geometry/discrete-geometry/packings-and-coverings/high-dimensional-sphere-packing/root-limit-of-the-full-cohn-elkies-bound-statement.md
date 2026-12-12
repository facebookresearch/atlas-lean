# Root limit of the full Cohn–Elkies bound, as a statement

This is the statement that, as the integer dimension $d$ tends to infinity, the positive-dimensional real roots satisfy $B_d^{1/d}\to\sqrt{e/(2\pi)}$; equivalently, for some real sequence $e_d\to0$, eventually $B_d=(\sqrt{e/(2\pi)}+e_d)^d$. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, as Theorem 1.1 (p. 2; version of 6 August 2026). The source is a preprint; no published version is listed.

Afkhami-Jeddi, Cohn, Hartman, de Laat and Tajdini write that their extrapolation of this linear program "indicates an exponential improvement for sphere packing density bounds in high dimensions" (*Journal of High Energy Physics*, 2020, abstract). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978", and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Full Cohn–Elkies linear-programming bound](full-cohn-elkies-linear-program.md)

## Proof depends on

- [Asymptotic infimum of rooted Cohn–Elkies quotients, as a statement](asymptotic-quotient-root.md)
- [Stirling root of the unit ball volume, as a statement](stirling-root-of-the-unit-ball-volume.md)
- The bound $B_d\ge 2^d v_d^{-1}(\sqrt{e/(2\pi)}-\epsilon_d)^d$ of Theorem 3.8 combines with those two to give the root limit (§3, p. 10).

## Sources

- OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): Theorem 1.1, p. 2, with §3, Theorem 3.8 and its proof, p. 10.
- N. Afkhami-Jeddi, H. Cohn, T. Hartman, D. de Laat and A. Tajdini, ["High-dimensional sphere packing and the modular bootstrap"](https://arxiv.org/abs/2006.02560), *Journal of High Energy Physics* 2020, no. 12, 66: abstract, read 9 December 2026.
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- [Claimed statement: `PackingBounds.FullMain.exact_limit`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/A_SpherePacking.lean#L145-L151)
