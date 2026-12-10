# Decidability of properties of tense logics

A property of tense logics is decidable in the lattice $\mathrm{NExt}\,L_0$ of normal extensions of a tense logic $L_0$ when some algorithm decides, given a formula $\varphi$, whether $L_0 \oplus \varphi$ has the property. Chen and Takahashi show that Kripke completeness, canonicity, first-order definability, the finite model property, local tabularity, tabularity, decidability, coincidence with a fixed tabular transitive tense logic and consistency are undecidable in $\mathrm{NExt}\,\mathsf{K4}_t$, the lattice of transitive tense logics, and in $\mathrm{NExt}\,\mathsf{K}_t$.

- [General frames for tense logic](general-frames-for-tense-logic.md)
- [The general frame of the configurations a Minsky program reaches](general-frame-of-minsky-reachability.md)
- [Undecidability of a property passes from a finitely axiomatized extension to its base](undecidability-passes-to-weaker-base-logics.md)
- [A sufficient condition for a property to be undecidable in NExt K4ₜ](criterion-for-undecidable-properties-over-k4t.md)
- [Kripke completeness, canonicity, first-order definability, the finite model property, local tabularity, tabularity and decidability are undecidable in NExt K4ₜ](completeness-fmp-and-decidability-undecidable-over-k4t.md)
- [Coincidence with a fixed tabular transitive tense logic is undecidable in NExt K4ₜ](coincidence-with-tabular-logic-undecidable-over-k4t.md)
- [Consistency is undecidable in NExt K4ₜ](consistency-undecidable-over-k4t.md)
- [Undecidable properties of logics in NExt Kₜ](properties-undecidable-over-kt.md)

The proof adapts the method of Chagrov and of Chagrov and Shehtman. It fixes a deterministic two-register Minsky program and a configuration from which reachability is undecidable. In the general frame of the program and the configuration, each of the points $a_k$, $b_k$ and $c_k$ is the only point at which a fixed variable-free formula holds. Given a formula $\alpha$ that this general frame does not validate, each configuration $\langle t, k, l\rangle$ is mapped computably to a finitely axiomatized logic $L(t, k, l)$ in $\mathrm{NExt}\,\mathsf{K4}_t$ such that $L(t, k, l) = \mathsf{K4}_t \oplus \alpha$ when the configuration is reachable, and otherwise the general frame validates $L(t, k, l)$, which is then Kripke incomplete and undecidable. Deciding a property that $\mathsf{K4}_t \oplus \alpha$ has and that only Kripke complete or decidable logics have would therefore decide reachability.

For the first seven properties the source takes $\alpha = \Box\bot \wedge \blacksquare\bot$: $\mathsf{K4}_t \oplus \alpha$ is the logic of the one-point irreflexive frame, which is tabular and has all seven properties, and the general frame does not validate $\alpha$. For consistency it takes $\alpha = \bot$ and treats inconsistency. The results carry over to $\mathrm{NExt}\,\mathsf{K}_t$ because $\mathsf{K4}_t = \mathsf{K}_t \oplus (\Diamond\Diamond p \to \Diamond p)$.

The source's introduction recalls that Chagrov and Shehtman had shown tabularity, coincidence with a fixed tabular tense logic and consistency to be undecidable in $\mathrm{NExt}\,\mathsf{K4}_t$; that consistency is decidable in $\mathrm{NExt}\,\mathsf{K}$; and that consistency, Kripke completeness, the finite model property and decidability are decidable in the lattice of extensions of the tense logic $\mathsf{Lin}_t$ of linear time flows, by results of Wolter.

## Sources

Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in M. Bílková, M. Gattinger, I. van der Giessen, M. Girlando and Y. Wang (eds.), *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, [doi:10.4204/EPTCS.447.11](https://doi.org/10.4204/EPTCS.447.11); read as [arXiv:2606.31863v1](https://arxiv.org/abs/2606.31863v1), the copy the DOI resolves to, which carries the EPTCS page numbers used here: Section 1, pp. 189–191 (the results recalled, Table 1 and the outline of the method), Section 2, pp. 191–193, and Section 3, pp. 193–199 (Definition 3.1, Theorem 3.5, the logics $L(t, k, l)$ and Lemmas 3.11 and 3.12, Corollary 3.13 and Remark 3.14).
