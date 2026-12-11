# Riemann hypothesis

The statement that every nontrivial zero of the Riemann zeta function has real part $1/2$: if $\zeta(s) = 0$ and $s$
is not one of the trivial zeros $-2, -4, -6, \dots$, then $\operatorname{Re} s = 1/2$.

Here $\zeta$ is the meromorphic continuation of $\sum_{n \ge 1} n^{-s}$ to the complex plane; its
only pole is at $s = 1$. Equivalently, every zero of the Riemann $\xi$ function lies on the line
$\operatorname{Re} s = 1/2$; this is Riemann's formulation, that all zeros of
$t \mapsto \xi(1/2 + it)$ are real. Here $\xi(s) = \tfrac12 s (s - 1) \Lambda(s)$, where
$\Lambda(s) = \pi^{-s/2} \Gamma(s/2) \zeta(s)$ is the completed zeta function: as a meromorphic
function its only poles are simple poles at $s = 0$ and $s = 1$, since the poles of $\Gamma(s/2)$
at $-2, -4, \dots$ cancel the trivial zeros of $\zeta$. So $\xi$ is entire, with $\xi(0) = \xi(1) = 1/2$,
and its zeros are the nontrivial zeros of $\zeta$.

As of 7 December 2026, this statement is not proved in this library; Mathlib's `RiemannHypothesis` has a Lean proof
outside it, the theorem `riemannHypothesis` of Levent Alpöge's Lean library of 20 November 2026 (see the Remarks and
the Sources).

## Remarks

**The source's claims beyond the statement above.** Bombieri (2006, p. 108) writes: "In the opinion of many mathematicians, the Riemann hypothesis, and its extension to general classes of L-functions, is probably the most important open problem in pure mathematics today." In an untitled, undated announcement (unrefereed; PDF created 20 November 2026), Levent Alpöge writes: "I believe I have, working with Claude, discovered a proof of the Riemann Hypothesis". He adds: "I decided to only present Lean." In a joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." They write that "the theorem proved in Alpöge’s library is exactly Mathlib’s statement of the Riemann Hypothesis." These checks are reported by those sources and were not run here.

## Depends on

- [Statement of the Riemann hypothesis](../riemann-hypothesis-statement.md)

## Proof depends on

- [Generalized Riemann hypothesis for Dirichlet L-functions, half-plane form](../../dirichlet-l-functions/grh-dirichlet-half-plane.md)

## Sources

- E. Bombieri, *Problems of the Millennium: the Riemann Hypothesis*, official problem description, Clay Mathematics Institute, §I, <https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf>: the statement "The nontrivial zeros of $\zeta(s)$ have real part equal to $1/2$", with the trivial zeros $-2, -4, \dots$, and B. Riemann's original formulation (1859) that all zeros of $\xi(t)$, $s = 1/2 + it$, are real, quoted there.
- E. Bombieri, The Riemann Hypothesis, in The Millennium Prize Problems (J. Carlson, A. Jaffe and A. Wiles, eds.), Clay Mathematics Institute and American Mathematical Society, 2006, §1, p. 108, quoted from the Clay Mathematics Institute's PDF of the book, https://www.claymath.org/library/monographs/MPPc.pdf.
- L. Alpöge, untitled, undated announcement (unrefereed), [alpo.ge/remark.pdf](https://alpo.ge/remark.pdf), archived at [web.archive.org/web/20261120141958/…/remark.pdf](https://web.archive.org/web/20261120141958/https://alpo.ge/remark.pdf) (PDF created 20 November 2026; SHA-256 3fc97784b71ddd44ff8aa0a177e99622a1c61b13cfa843a0989ee4a7a0cfeb8d).
- Lean FRO and Mathlib Initiative, Lean verification of the Riemann Hypothesis, joint statement, 21 November 2026 (byline as revised on 23 November 2026), https://github.com/leanprover-community/blog/blob/d01066fd27759b7abae93e1b137090f3b5996a0f/posts/riemann_hypothesis.md.
- Formal proof: L. Alpöge, Lean library of 20 November 2026, `src/Main.lean`, theorem `riemannHypothesis`, at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (archive hash 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, the sha256 of its source archive `lean.tar.gz`), as mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis (read on 7 December 2026); the archive hash as A. Sutherland's verification record, https://math.mit.edu/~drew/grh/ (page last updated 27 November 2026), gives it in its Source archive row.
