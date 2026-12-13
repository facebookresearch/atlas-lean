# The degree-guarded grid sentence Γ

In the [first-order language of frames](../../standard-translation-of-modal-logic/frame-language.md), with equality and one binary relation symbol $R$, write $xRy$ for $R(x, y)$, and let $\deg_{\ge n}(w)$ be the quantifier-free [degree abbreviation](../elementary-modal-logics/degree-guarded-frame-clauses.md) saying that $w$ has at least $n$ distinct $R$-successors, each occurrence with its own fresh witness variables. The sentence $\Gamma$ is the universal closure, over all its free variables, the witness variables included, of

$$
\big(xRy \wedge xRu \wedge uRz \wedge \deg_{\ge 2}(x) \wedge \deg_{\ge 4}(u) \wedge \deg_{\ge 2}(z)\big) \to yRz.
$$

Unfolded, a [frame](../../standard-translation-of-modal-logic/frame-structure.md) $(W, R)$ satisfies $\Gamma$ exactly when, for all worlds $x, y, u, z \in W$, not necessarily distinct, such that $xRy$, $xRu$ and $uRz$, the worlds $x$ and $z$ each have at least two distinct $R$-successors, and $u$ has at least four, also $yRz$. Equality occurs in $\Gamma$ only inside the degree abbreviations.

## Remarks

The source states: "We define Γ as $xRy \wedge xRu \wedge uRz \wedge deg_{\geq 2}(x) \wedge deg_{\geq 4}(u) \wedge deg_{\geq 2}(z) \Rightarrow yRz$" (Michaliszyn, Otop and Witkowski, p. 145), after "As we work only with universally quantified formulas, we often skip the quantifier prefix, e.g., write $xRx$ instead of $\forall x.xRx$." (p. 144).

## Depends on

- [First-order language of Kripke frames](../../standard-translation-of-modal-logic/frame-language.md)
- [A frame as a first-order structure](../../standard-translation-of-modal-logic/frame-structure.md)
- [Degree-guarded transitivity and grid clauses](../elementary-modal-logics/degree-guarded-frame-clauses.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn and J. Otop, "Decidable Elementary Modal Logics", in *2012 27th Annual IEEE Symposium on Logic in Computer Science (LICS 2012)*, IEEE, 2012, pp. 491–500, <https://doi.org/10.1109/LICS.2012.59>; read in the authors' copy (10 unnumbered pages): Section VIII, p. 9 of that copy, the abbreviation $\deg_{\ge k}$ and the formula $\Gamma$.
- J. Michaliszyn, J. Otop and P. Witkowski, "Satisfiability vs. Finite Satisfiability in Elementary Modal Logics", in *Proceedings of the Third International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2012)*, Electronic Proceedings in Theoretical Computer Science 96, 2012, pp. 141–154, <https://doi.org/10.4204/EPTCS.96.11>; read in the published version, which arXiv:1210.2481v1 reproduces with the same page numbers: Section 2, p. 144, universal sentences and the abbreviation $deg_{\geq m}$; Section 3, p. 145, the formula $\Gamma$.
