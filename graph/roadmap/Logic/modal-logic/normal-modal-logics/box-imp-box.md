# The monotonicity rule for necessity

Let $\Lambda$ be a set of modal formulas and let $\varphi$, $\psi$ be modal formulas. If
$\varphi \to \psi$ is a theorem of [$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra
axioms $\Lambda$, then so is $\Box\varphi \to \Box\psi$.

## Sources

- [`Cslib.Modal.Derivable.box_imp_box`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L301-L302)
