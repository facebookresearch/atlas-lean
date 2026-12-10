# IDerivable

Intuitionistic natural deduction with equality: `IDerivable T Γ φ` says that the formula `φ`
in `n` free variables is derivable from the hypotheses `Γ` and the closed axioms `T`. It is the
least relation closed under the assumption rule, the use of an axiom of `T`, ex falso,
introduction and elimination of `→`, `∧` and `∨`, `∀`-introduction from a derivation in the
context weakened by a fresh last variable, `∀`-elimination and `∃`-introduction at any term,
`∃`-elimination (from `∃φ`, and the weakened `ψ` derived from `φ` and the context weakened by a
fresh last variable, infer `ψ`), `t = t`, and `s = t ∧ φ[s] → φ[t]`; it has no other rule, in
particular no reductio ad absurdum.
