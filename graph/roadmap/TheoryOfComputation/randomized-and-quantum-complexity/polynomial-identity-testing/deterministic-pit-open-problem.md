# Deterministic polynomial identity testing (open problem)

This page records the open derandomization problem for general commutative polynomial identity testing, distinguishing the white-box and black-box formulations.

- **White-box problem:** Is $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\mathsf{P}$? More broadly, is there a deterministic polynomial-time algorithm (or even a deterministic or nondeterministic subexponential-time algorithm, placing $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\mathsf{SUBEXP}$ or $\mathsf{NSUBEXP}$) that decides whether an input division-free arithmetic circuit over $\mathbb{Z}$ computes the identically zero polynomial?
- **Black-box problem:** Fix a field $\mathbb{F}$. For general arithmetic circuits of size at most $s$ (number of edges, as in Shpilka and Yehudayoff Definition 1.1) computing $n$-variate polynomials of total degree at most $d$ over $\mathbb{F}$, can one deterministically construct in time $\mathrm{poly}(s, d, n)$ (or subexponential time, measured in arithmetic operations over $\mathbb{E}$, or in time polynomial in $s, d, n, \log |\mathbb{F}|$ when $\mathbb{F}$ is finite) a hitting set $H \subseteq \mathbb{E}^n$ of size $\mathrm{poly}(s, d, n)$, where $\mathbb{E} = \mathbb{F}$ when $\mathbb{F}$ is infinite or $|\mathbb{F}| \ge \max(d^2, s)$, and $\mathbb{E}$ is a finite extension of $\mathbb{F}$ of size at least $\max(d^2, s)$ and polynomial in $s, d, n$ (for fixed $\mathbb{F}$) when $\mathbb{F}$ is finite with $|\mathbb{F}| < \max(d^2, s)$?

In the randomized setting, [$\mathrm{ACIT}$ over $\mathbb{Z}$ is in $\mathsf{coRP}$](acit-in-corp.md); non-explicit polynomial-size hitting sets exist over sufficiently large finite fields by counting and the [Schwartz–Zippel lemma](schwartz-zippel-lemma.md), and over infinite fields such as $\mathbb{Q}$ by a dimension argument (Shpilka and Yehudayoff, §4.2.1, Theorem 4.1, p. 57, where the degree of a circuit is the maximum total degree over all its gates per Definition 1.1, p. 2, which matches bounding the output degree up to polynomial size overhead $O(d^2 s)$ via homogenization in §2.2, Theorem 2.2, p. 13). By [the Kabanets–Impagliazzo theorem](kabanets-impagliazzo-pit-lower-bounds.md), even placing $\mathrm{ACIT}$ over $\mathbb{Z}$ in $\mathsf{NSUBEXP}$ implies either $\mathsf{NEXP} \not\subseteq \mathsf{P}/\mathrm{poly}$ or that the permanent is not computable by polynomial-size arithmetic circuits over $\mathbb{Q}$ with divisions.

This page states the open questions and asserts neither a deterministic algorithm nor an impossibility result.

## Depends on

- [Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)](polynomial-identity-testing-problems.md)
- [Subexponential time classes and infinitely-often classes](subexponential-and-infinitely-often-classes.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Status

The following sources were read on 18 December 2026; this page does not certify any later status.

- Kabanets and Impagliazzo (2004, §1.2, p. 3 of the author's copy) pose as a major open problem finding a deterministic polynomial-time, or even nondeterministic subexponential-time, algorithm for general polynomial identity testing, and establish its lower-bound consequences in Theorem 4.1 (pp. 22–23; see [Derandomizing ACIT implies circuit lower bounds](kabanets-impagliazzo-pit-lower-bounds.md)).
- Shpilka and Yehudayoff (2010, Chapter 4, pp. 53–54 of the authors' copy) note that general polynomial identity testing has $\mathsf{coRP}$ algorithms ([Arithmetic circuit identity testing over the integers is in coRP](acit-in-corp.md)) while no deterministic subexponential-time algorithm is known in either the white-box or black-box model, and note the existence of non-explicit polynomial-size hitting sets (Theorem 4.1, p. 57) alongside deterministic algorithms for restricted models such as sparse polynomials (§4.4, pp. 65–67) and noncommutative formulas (§4.5, pp. 67–71).
- Arora and Barak (2007, §7.2.2, p. 118) state that no deterministic polynomial-time algorithm is known for $\mathrm{ZEROP}$.
- In an unrefereed preprint, Chukhin, Gajulapalli, Golovnev, and Mihajlin (arXiv:2611.07972v1, submitted 5 November 2026, §1, p. 3) report that the best known deterministic algorithms for general polynomial identity testing remain exponential-time, while studying fine-grained lower-bound consequences of low-degree and syntactically set-multilinear identity testing (abstract and §1, pp. 3–4). This preprint is unrefereed and is cited for status context only.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §1.2, p. 3; §2.4, Lemma 2.20, p. 16; §4.1, Theorem 4.1, pp. 22–23.
- A. Shpilka and A. Yehudayoff, "Arithmetic Circuits: A Survey of Recent Results and Open Questions", *Foundations and Trends in Theoretical Computer Science* 5(3–4) (2010), 207–388, <https://doi.org/10.1561/0400000039> (not read; unverified), read as the authors' copy dated 10 March 2011 (<https://www.cs.tau.ac.il/~shpilka/publications/SY10.pdf>), whose page numbers are used: §1.1, Definition 1.1, p. 2; §2.2, Theorem 2.2, p. 13; Chapter 4, pp. 53–55; §4.2.1, Theorem 4.1, p. 57; §4.3, Theorem 4.5, pp. 60–61; §4.4–4.5, pp. 65–71.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 8 January 2007 (<https://theory.cs.princeton.edu/complexity/book.pdf>): §7.2.2, pp. 118–119; §16.3, pp. 293–296.
- N. Chukhin, K. Gajulapalli, A. Golovnev, and I. Mihajlin, "A Little Derandomization Goes a Long Way: Unconditional Circuit Lower Bounds using Low-Degree PIT", arXiv:2611.07972v1 (5 November 2026; unrefereed preprint, cited for status context only), <https://arxiv.org/abs/2611.07972v1>: abstract and §1, printed pp. 3–4.
