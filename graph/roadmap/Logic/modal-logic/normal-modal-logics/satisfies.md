# Local soundness

Let $M$ be a Kripke model and $\Lambda$ a set of modal formulas each of which is valid in $M$. If a
formula $\varphi$ is a local consequence of a set $\Gamma$ of formulas in
[$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, then $\varphi$ holds
at every world of $M$ at which every formula of $\Gamma$ holds.

## Sources

- [`Cslib.Modal.Deduces.satisfies`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L335-L341)
