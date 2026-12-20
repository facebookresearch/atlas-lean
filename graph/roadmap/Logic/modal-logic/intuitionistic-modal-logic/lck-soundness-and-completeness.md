# LCK is sound and complete for CK

For every finite set $\Gamma$ of formulas of $\mathcal L$ and every formula $A$ of $\mathcal L$, the sequent $\Gamma\Rightarrow A$ is derivable in LCK if and only if its formula translation $\bigwedge\Gamma\to A$ is a theorem of CK. In particular, $\varnothing\vdash_{\mathrm{CK}}A$ if and only if $\Rightarrow A$ is derivable in LCK.

## Depends on

- [The sequent calculus LCK](lck-sequent-calculus.md)
- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)

## Expansion

The source states this result and only outlines its proof: soundness checks that every rule of LCK preserves CK-provability of formula translations; completeness adds a cut rule, shows that the calculus with cut derives every theorem of CK (simulating the axioms $K_\Box$, $K_\Diamond$, the intuitionistic axioms, modus ponens and necessitation), and eliminates cut. A good expansion follows Wijesekera's proof: the calculus with cut, its equivalence with the Hilbert system for CK, and the cut-elimination theorem, each as its own page.

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Theorem 5 and the paragraph after it (p. 287), which outlines the syntactic proof.
- D. Wijesekera, *Constructive modal logics I*, Annals of Pure and Applied Logic 50(3) (1990), 271–301, as cited by Das and Marin for Theorem 5.
