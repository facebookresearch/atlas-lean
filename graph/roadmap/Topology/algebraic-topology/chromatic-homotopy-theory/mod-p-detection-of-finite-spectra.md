# Mod-p homology detects nonzero finite p-local spectra

Fix a prime $p$. For every finite $p$-local spectrum $X$, ordinary homology $H_*(X;\mathbb F_p)=\pi_*(H\mathbb F_p\wedge X)$ vanishes in all degrees if and only if $X\simeq 0$.

## Proof sketch

The zero spectrum has zero homology. Conversely, if $X\not\simeq 0$, its homotopy is bounded below, so there is a least integer $m$ with $\pi_mX\ne 0$. The stable Hurewicz theorem in this bottom degree identifies $\pi_mX$ with $H_m(X;\mathbb Z_{(p)})$. This ordinary homology group is a finitely generated $\mathbb Z_{(p)}$-module by finite cell induction and retracts. Because it is nonzero, Nakayama's lemma gives $H_m(X;\mathbb Z_{(p)})/pH_m(X;\mathbb Z_{(p)})\ne 0$. The cofiber sequence for multiplication by $p$ on $H\mathbb Z_{(p)}$, smashed with $X$, gives an injection of this quotient into $H_m(X;\mathbb F_p)$. Thus mod-$p$ homology is nonzero.

## Depends on

- [Finite spectra](../stable-homotopy-theory/finite-spectra.md)

## Proof depends on

- [Finite spectra](../stable-homotopy-theory/finite-spectra.md), for boundedness below and finite generation of ordinary homology.
- The bottom-degree stable Hurewicz theorem, the coefficient cofiber sequence, and Nakayama's lemma over $\mathbb Z_{(p)}$.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Math 252x Lecture 26 (2010), Remark 5, p. 2.
- Douglas C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press (1992), Appendix A, §A.2, p. 132, the stable Hurewicz discussion following Proposition A.2.13.
