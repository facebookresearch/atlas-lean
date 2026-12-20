# Equivalence of NBI and LBI

This node covers the bunch-level correspondence between the [natural deduction system NBI](../natural-deduction-for-bi.md) and the [sequent calculus LBI](../sequent-calculus-lbi.md): that NBI and LBI derive the same sequents $\Gamma \vdash \varphi$ for every bunch $\Gamma$ and BI proposition $\varphi$.

O'Hearn and Pym refer to Pym's sequent calculus presentation of BI, in which elimination rules are replaced by left rules, for the connection to NBI (Section 2, p. 5 of the author copy); Pym's 2022 errata describe his 2002 monograph as of historical interest only (abstract, p. 1). Current published sources settle the single-formula entailment correspondences via the [Hilbert-type system HBI](hilbert-system-hbi.md) and [BI-algebras](../bi-algebras.md): Pym, O'Hearn and Yang state the [equivalence of NBI and HBI](equivalence-of-nbi-and-hbi.md) (Section 3.1, Lemma 1, p. 7 of the author copy) and [soundness and completeness of HBI for BI-algebras](soundness-and-completeness-of-hbi-for-bi-algebras.md) (Section 3.1, Theorems 2 and 4, pp. 7-8; also Biering, Section 6.1, Theorems 6.1.2 and 6.1.3, pp. 87-88); Galatos, Jipsen, Knudstorp and Ramanayake state [soundness and completeness of LBI for BI-algebras](../soundness-and-completeness-for-bi-algebras.md), including that $\Gamma \vdash \psi$ is provable in LBI if and only if $\Phi_\Gamma \vdash \psi$ is (Section 2, pp. 46:3-46:4); and Brotherston proves the equivalence of LBI, the display calculus $\mathrm{DL}_{\mathrm{BI}}$ and the Hilbert presentation BI = IL + LM via soundness and completeness (Section 3, Theorems 3.5 and 3.9, pp. 12 and 15) and cut-preserving translations (Section 6, Lemmas 6.1 and 6.3, pp. 26-28 of the author copy), with the calculi in Section 2, Figures 3 and 4, pp. 5-6.

## Depends on

- [Formulas and bunches of BI](../formulas-and-bunches-of-bi.md)
- [Natural deduction for BI](../natural-deduction-for-bi.md)
- [The sequent calculus LBI](../sequent-calculus-lbi.md)

## Proof depends on

None.

## Expansion

This node is still to expand. The single-formula bridge between NBI, HBI and LBI is covered by [Equivalence of NBI and HBI](equivalence-of-nbi-and-hbi.md), [Soundness and completeness of HBI for BI-algebras](soundness-and-completeness-of-hbi-for-bi-algebras.md) and [Soundness and completeness of BI for BI-algebras](../soundness-and-completeness-for-bi-algebras.md). A good expansion settles the full bunch-level equivalence $\Gamma \vdash_{\mathrm{NBI}} \varphi \iff \Gamma \vdash_{\mathrm{LBI}} \varphi$ (or the bunch-to-formula reduction $\Gamma \vdash_{\mathrm{NBI}} \varphi \iff \Phi_\Gamma \vdash_{\mathrm{NBI}} \varphi$ in NBI) from a current published source beyond Pym's 2002 monograph.

## Sources

- P. W. O'Hearn and D. J. Pym, "The Logic of Bunched Implications", *The Bulletin of Symbolic Logic* 5(2) (1999), 215-244, <https://doi.org/10.2307/421090>; author copy read from the first author's publication page, <http://www0.cs.ucl.ac.uk/staff/p.ohearn/papers/BI.pdf> (21 pp.): Section 2 (paragraph after Lemma 1, p. 5).
- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257-305, <https://doi.org/10.1016/j.tcs.2003.11.020>; author copy read (dated 29 November 2002, 39 pp.), <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Section 3.1, Lemma 1 and Theorems 2 and 4 (pp. 7-8).
- B. Biering, *On the Logic of Bunched Implications - and its relation to separation logic*, Master's Thesis (Cand.Scient. in mathematics), University of Copenhagen, June 2004, <https://ncatlab.org/nlab/files/Biering-BunchedLogic.pdf>: Section 6.1, Theorems 6.1.2 and 6.1.3 (pp. 87-88).
- J. Brotherston, "Bunched Logics Displayed", *Studia Logica* 100(6) (2012), 1223-1254, <https://doi.org/10.1007/s11225-012-9449-0>; author copy read (31 pp.), <http://www0.cs.ucl.ac.uk/staff/J.Brotherston/StudiaLogica12/BL_display_SL_final.pdf>: Section 2 (Figures 3 and 4, pp. 5-6), Section 3 (Theorems 3.5 and 3.9, pp. 12 and 15) and Section 6 (Lemmas 6.1 and 6.3, pp. 26-28).
- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The Logic of Bunched Implications Is Undecidable", in *41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026)*, LIPIcs 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1-46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>: Section 2 (pp. 46:3-46:4).
- D. J. Pym, "Errata and Remarks for *The Semantics and Proof Theory of the Logic of Bunched Implications*", dated 1 January 2022, <https://www.cantab.net/users/david.pym/BI-monograph-errata.pdf>: abstract (p. 1).
