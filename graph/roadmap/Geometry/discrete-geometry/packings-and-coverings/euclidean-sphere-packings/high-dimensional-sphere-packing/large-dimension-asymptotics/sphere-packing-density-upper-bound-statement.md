# Sphere packing density upper bound from the full program, as a statement

This is the statement that there is a real sequence $e_d=o(1)$ for which, for **every** positive integer $d$,

$$\Delta_d\le \max\bigl(0,(\sqrt{e/(2\pi)}+e_d)^d\bigr),$$

where the right side is viewed in the extended nonnegative reals. The error can absorb finitely many small dimensions. This is an upper bound for the packing density, not a claim that the packing density attains the program asymptotic. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, which states $\limsup_{d\to\infty}\Delta_d^{1/d}\le\sqrt{e/(2\pi)}$ (abstract, p. 1) as a consequence of Theorem 1.1 and the [Gorbachev–Cohn–Elkies bound](../gorbachev-cohn-elkies-density-bound.md) (4) (p. 2; version of 6 August 2026), and which states that this is the first improvement since 1978 to the general sphere-packing exponent (p. 2). The form for every positive dimension is a claimed statement of OpenAI's formal development accompanying that work (not read; unverified). The source is a preprint; no published version is listed. The Gorbachev–Cohn–Elkies bound and the root limit of the full program together give $\limsup_d\Delta_d^{1/d}\le\sqrt{e/(2\pi)}$, and the form for every positive $d$ follows by enlarging the error sequence over the finitely many remaining dimensions, where the density is at most one.

Afkhami-Jeddi, Cohn, Hartman, de Laat and Tajdini write that their extrapolation of this linear program "indicates an exponential improvement for sphere packing density bounds in high dimensions" (*Journal of High Energy Physics*, 2020, abstract). Cohn and Zhao state that "the current best upper bound in all sufficiently high dimensions is due to Kabatiansky and Levenshtein in 1978", and that they "revisit their argument and improve their bound by a constant factor" (*Duke Mathematical Journal*, 2014, abstract).

## Depends on

- [Upper density of a Euclidean sphere packing](../upper-density-of-a-sphere-packing.md)

## Proof depends on

- [Full Cohn–Elkies linear-programming bound](../full-cohn-elkies-linear-program.md)
- [The Gorbachev–Cohn–Elkies density bound](../gorbachev-cohn-elkies-density-bound.md)
- [Root limit of the full Cohn–Elkies bound, as a statement](root-limit-of-the-full-cohn-elkies-bound.md)
- [Upper density is at most one](../packing-centres-and-observed-density/upper-density-le-one.md)
- [Upper bounds on the Euclidean sphere-packing constant](../packing-centres-and-observed-density/euclidean-packing-density-le-iff.md)

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 1, "Exponential Growth Rate of the Cohn–Elkies Sphere Packing Linear Program" (version of 6 August 2026; a preprint): abstract (p. 1), (4) and Theorem 1.1, p. 2 (not read; unverified).
- N. Afkhami-Jeddi, H. Cohn, T. Hartman, D. de Laat and A. Tajdini, ["High-dimensional sphere packing and the modular bootstrap"](https://arxiv.org/abs/2006.02560), *Journal of High Energy Physics* 2020, no. 12, 66: abstract, read 9 December 2026.
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: abstract, read 9 December 2026.
- OpenAI, formal development accompanying *Ten Advances in Mathematics and Theoretical Computer Science*: claimed statement of the form above (not read; unverified).
- One of the sources given here is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read, so we have not checked the statement against it.
