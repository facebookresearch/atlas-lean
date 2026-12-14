# TOT is Π⁰₂-complete and FIN is Σ⁰₂-complete

The set of indices of programs that halt on every input is $\Pi^0_2$-complete, and the set of indices of programs that halt on only finitely many inputs is $\Sigma^0_2$-complete, both under many-one reductions.

Fix the standard numbering $(\varphi_e)_{e\in\mathbb N}$ of codes of the partial computable functions, as on the linked definition pages, write $W_e=\mathrm{dom}(\varphi_e)$, and use many-one reductions $\le_m$ and $\Gamma$-m-completeness as on the page on the [emptiness index set](emptiness-index-set-is-pi01-complete.md).

**Theorem.**
1. The [totality index set](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md) $\mathrm{TOT}=\{e : W_e=\mathbb N\}$ is $\Pi^0_2$-m-complete.
2. The [finiteness index set](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md) $\mathrm{FIN}=\{e : W_e\text{ is finite}\}$ is $\Sigma^0_2$-m-complete.

(Proposition 40.2 of the notes.)

Neither set is recognizable nor co-recognizable ([totality is not recognizable](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/not-tm2-recognizable-total.md), [totality is not co-recognizable](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/not-tm2-co-recognizable-total.md), [finiteness is not recognizable](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/not-tm2-recognizable-finite.md), [finiteness is not co-recognizable](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/not-tm2-co-recognizable-finite.md)); the theorem locates both exactly in the hierarchy.

## Depends on

- [The arithmetical class $\Pi_n$](is-pi.md)
- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [Total codes](../../computability/undecidable-properties-of-programs/totality-problem-for-programs/total-code.md)
- [Codes with finite domain](../../computability/undecidable-properties-of-programs/finiteness-problem-for-programs/finite-code.md)

## Proof depends on

- [TOT is Π⁰₂ and FIN is Σ⁰₂](totality-index-set-is-pi02-and-finiteness-index-set-is-sigma02.md)
- [Π⁰₂ sets reduce to TOT, and their complements to FIN, by one function](pi02-sets-reduce-to-tot-and-their-complements-to-fin.md)
- [A set is Σₙ iff its complement is Πₙ](sigma-iff-complement-pi.md)

## Sources

- Arnold W. Miller, *Lecture Notes in Computability Theory*, lecture notes for Math 773, University of Wisconsin–Madison, version of December 3, 2008; read in the [open-access copy](https://people.math.wisc.edu/~awmille1/old/m773-07/cmpthy.pdf): Section 40 ("EMP, TOT, FIN, and REC"), Proposition 40.2 and its proof.
- Hartley Rogers Jr., *Theory of Recursive Functions and Effective Computability*, McGraw-Hill, 1967 (reprinted by MIT Press, 1987), the standard reference for index sets in the arithmetical hierarchy; not read, cited beside the notes above.
