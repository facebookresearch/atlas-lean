# The special circular word problem reduces to the conjugate PCP

For every pair $(T_M,w_{0,M})$ produced by the phase-deterministic semi-Thue construction, one can effectively construct a finite alphabet $X_M$ and morphisms

$$
h_M,g_M:X_M^*\longrightarrow C^*,
$$

where the target alphabet is the fixed eight-symbol alphabet `C = {a, b, d, e, f, #, $, £}`, such that

$$
w_{0,M}\mathrel{\to_{T_M}^+}w_{0,M}
\quad\Longleftrightarrow\quad
\text{$(h_M,g_M)$ has a nonempty conjugate-PCP solution.}
$$

The domain alphabet $X_M$ contains one letter for every rewriting rule of $T_M$, besides fixed control letters. Its size therefore varies with the input machine: the construction supplies no fixed bound on $|X_M|$, equivalently on the number of word pairs in the domino presentation.

## Depends on

- [Blank-tape halting reduces to a phase-deterministic circular derivation](conjugate-pcp-phase-circular-undecidable.md)
- [The conjugate Post correspondence problem](conjugate-pcp-definition.md)

## Proof depends on

- [Conjugate morphism images are stable under cyclic shifts of the preimage](conjugate-pcp-cyclic-shift-invariance.md)

## Expansion

The proof occupies most of Section 4. A further expansion should separate Lemma 4.3, which encodes a circular derivation as a conjugate solution, from Lemma 4.4, which uses the desynchronizing letters and the two border markers to recover a circular derivation from every conjugate solution.

## Remarks

In the proof of Lemma 4.4 on p. 7, the sentence “$h(g)$ must contain both $d$ and $e$” is a typographical error: the surrounding argument and the next sentence require “$h(w)$”.

## Sources

- O. Finkel, V. Halava, T. Harju and E. Sahla, "On bi-infinite and conjugate post correspondence problems", *RAIRO – Theoretical Informatics and Applications* 57 (2023), article 7, doi:10.1051/ita/2023008: the morphism table and alphabet in Section 4 on p. 6, Lemma 4.2 on pp. 6–7, Lemma 4.3 on pp. 7–8, and Lemma 4.4 on pp. 8–9 of the published version.
