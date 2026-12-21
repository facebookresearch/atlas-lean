# Diamond-freeness in cut-free LCK derivations

The proof obligation is to show that a cut-free LCK derivation of a diamond-free sequent contains only diamond-free formulas. A sequent $\Gamma\Rightarrow A$ is diamond-free when $A$ and every formula in the antecedent $\Gamma$ belong to $\mathcal L_\Box$. The restriction on the derivation concerns both sides of every sequent in the tree.

## Depends on

- [Intuitionistic modal formulas](formula.md)
- [Cut-free derivations in LCK](lck-derivations.md)

## Proof depends on

The rule-specific prerequisites remain to be identified in the expansion.

## Expansion

Determine the precise form of the subformula property used for the box fragment, including any restrictions on antecedents. Check which LCK rules require separate lemmas to pass diamond-freeness from a conclusion to its premises. Link those lemmas and account explicitly for the case $\Rightarrow A$ with empty antecedent needed for conservativity.

## Sources

- A. Das and S. Marin, [*On Intuitionistic Diamonds (and Lack Thereof)*](https://doi.org/10.1007/978-3-031-43513-3_16), TABLEAUX 2023, Figure 3 (p. 286) and Corollary 6 (p. 287) (not read; unverified).
