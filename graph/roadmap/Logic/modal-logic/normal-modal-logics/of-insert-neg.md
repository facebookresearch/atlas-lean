# Proof by contradiction

Let $\Lambda$ be a set of modal formulas, $\Gamma$ a set of hypotheses and $\varphi$ a formula. If
$\bot$ is a local consequence of $\Gamma \cup \{\neg\varphi\}$ in
[$\mathbf{K} \oplus \Lambda$](derivable.md), K with the extra axioms $\Lambda$, then $\varphi$ is a
local consequence of $\Gamma$ in $\mathbf{K} \oplus \Lambda$.

## Sources

- [`Cslib.Modal.Deduces.of_insert_neg`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Hilbert.lean#L258-L259)
