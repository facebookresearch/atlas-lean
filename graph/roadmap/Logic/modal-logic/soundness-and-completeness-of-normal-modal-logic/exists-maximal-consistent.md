# Lindenbaum's lemma for K with extra axioms

Let $\Lambda$ be a set of modal formulas and
[$\mathrm{K} \oplus \Lambda$](../normal-modal-logics/derivable.md) the Hilbert system of K extended
by the extra axioms $\Lambda$. Every set $\Gamma$ of modal formulas that is consistent relative to
$\mathrm{K} \oplus \Lambda$ is contained in a set $M$ of modal formulas that is maximal among the
sets consistent relative to $\mathrm{K} \oplus \Lambda$.

The proof applies the Teichmüller–Tukey lemma: consistency is a property of finite character.

## Sources

- [`Cslib.Modal.exists_maximal_consistent`](https://github.com/facebookresearch/atlas-lean/blob/077e6dfdc99c12bae27742c6ac9323f006a9b25a/CSLibExt/Logics/Modal/Canonical.lean#L80-L82)
