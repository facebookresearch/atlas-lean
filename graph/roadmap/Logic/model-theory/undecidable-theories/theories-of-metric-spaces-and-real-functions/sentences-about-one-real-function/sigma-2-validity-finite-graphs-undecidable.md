# Validity of Σ₂ sentences of finite graph theory is undecidable

No algorithm decides whether a given prenex $\Sigma_2$ sentence holds in every finite antireflexive and symmetrical binary relation.

**Theorem (Gurevich).** In [finite graph theory](finite-graph-theory-gsf.md) ($\mathrm{GSF}$), the validity problem for $\Sigma_2$ sentences is undecidable: there is no algorithm which, given a $\Sigma_2$ sentence $\varphi_R$ of $\mathrm{GSF}$, [decides](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) whether $(\forall R)\,\varphi_R$ is true (Cantone, Omodeo and Spartà, 2012, Section 1.2, p. 325, citing Gurevich, 1982).

## Depends on

- [First-order theory of finite symmetric irreflexive relations](finite-graph-theory-gsf.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The theory of equality and one irreflexive symmetric predicate is 5-inseparable](irreflexive-symmetric-predicate-5-inseparable.md)

## Expansion

Cantone, Omodeo and Spartà (2012, Section 1.2, p. 325) state this undecidability without proof, citing Gurevich (1982). Gurevich (1982, Section 8, Theorem 1, pp. 116–117) proves $5$-inseparability of the first-order theory $T_0$ of equality and one irreflexive symmetrical predicate, which together with Section 2, Corollary 1 (p. 109) yields recursive inseparability of finitely satisfiable and unsatisfiable $\forall^5\exists\dots\exists$ sentences of $T_0$ (over nonempty first-order models) and thus undecidability of finite satisfiability for $\forall^5\exists\dots\exists$ sentences. A complete expansion supplies the passage from undecidability of $FS(T_0)$ to undecidability of $\Sigma_2$ validity in $\mathrm{GSF}$, covering negation from $\forall^5\exists\dots\exists$ to $\exists^5\forall^*$ ($\Sigma_2$) sentences.

## Sources

- D. Cantone, E. G. Omodeo and G. T. Spartà, "Solvable (and unsolvable) cases of the decision problem for fragments of analysis", *Rendiconti dell'Istituto di Matematica dell'Università di Trieste* 44, pp. 313–348, 2012, <https://rendiconti.dmi.units.it/volumi/44/170.pdf>: Section 1.2, p. 325 (undecidability of $\Sigma_2$ validity in $\mathrm{GSF}$, citing Gurevich, 1982).
- Y. Gurevich, "Existential interpretation. II", *Archiv für mathematische Logik und Grundlagenforschung* 22, pp. 103–120, 1982, read in a scan of the published article posted on the author's web page, <https://web.eecs.umich.edu/~gurevich/Opera/36.pdf>: Section 2, Corollary 1, p. 109; Section 8, Theorem 1, pp. 116–117.
