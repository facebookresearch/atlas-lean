# The deduction theorem for local modal consequence

Let $\Lambda$ and $\Gamma$ be sets of modal formulas and let $\varphi$, $\psi$ be modal formulas. In
[$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, $\varphi$ is a local
consequence of $\Gamma \cup \{\psi\}$ if and only if $\psi \to \varphi$ is a local consequence of
$\Gamma$.

## Sources

- [`Cslib.Modal.deduces_insert_iff`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L208-L210)
