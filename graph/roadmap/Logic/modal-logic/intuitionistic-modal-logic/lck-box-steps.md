# Diamond-free LCK inferences in the box-only system

Consider a cut-free LCK derivation of $\Rightarrow A$ in which **every** formula at **every** node belongs to $\mathcal L_\Box$. Its inference steps can be simulated in the box-only calculus, giving a proof of $A$ in $\mathrm{CK}_\Box$. The hypothesis concerns the whole derivation, not just its conclusion.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Cut-free derivations in LCK](lck-derivations.md)
- [The box-only Hilbert system](ck-box-derivability.md)

## Proof depends on

- [Derivability from hypotheses in the box-only system](ck-box-derivability-from-hypotheses.md), which interprets a sequent $\Gamma\Rightarrow A$ as $\Gamma\vdash_\Box A$, with $\Gamma$ taken as a set
- [The box-only system is closed under the intuitionistic sequent rules](ck-box-sequent-rules.md), for the initial sequents and for the propositional and structural rules
- [Boxing the hypotheses and the conclusion in the box-only system](ck-box-boxed-hypotheses.md), for the rule that introduces $\Box$ under local hypotheses
- [Deduction theorem for the box-only system](ck-box-deduction-theorem.md), which gives the Hilbert theorem at the empty antecedent

## Expansion

What is left depends on the list of rules on the page on [LCK derivations](lck-derivations.md). Once that page states the rules, check that each instance without $\Diamond$ is one of those under Proof depends on, up to weakening, and that every rule for $\Diamond$ has a formula with $\Diamond$ in its premise or conclusion, so that it cannot occur here. The proof is then an induction over the derivation. No appeal to conservativity belongs in it.

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Figure 3 (p. 286) and Corollary 6 (p. 287) (not read; unverified).
