# Recognizing extensions of a propositional calculus is undecidable

For every fixed propositional calculus with implication and at least one axiom, no algorithm decides whether a given calculus derives all of its theorems; if the fixed calculus derives $x \to (y \to x)$, recognizing its axiomatizations and the completeness of its subcalculi is undecidable as well.

**Theorem (Bokov, 2016).** Fix a signature $\Sigma \supseteq \{\to\}$ and a [$\Sigma$-calculus](propositional-calculi-with-modus-ponens-and.md) $P_0$ with at least one axiom. Then (Theorem 2.10):

1. recognizing extensions (Ext: given a $\Sigma$-calculus $P$, is $P_0 \leq P$?) is undecidable;
2. recognizing completeness (Cmpl: given $P$ with $P \leq P_0$, is $P_0 \leq P$?) is undecidable if $P_0 \geq \{x \to (y \to x)\}$.

The source states clause 1 for every fixed calculus; for the calculus with no axioms every $P$ is an extension, so Ext is trivially decidable there, and the construction in the proof needs an axiom of $P_0$. Consequently, recognizing axiomatizations (Axm: given $P$, is $P \sim P_0$?) is undecidable whenever $P_0 \geq \{x \to (y \to x)\}$ (Corollary 2.11), and for every fixed $\Sigma$-formula $A$ the derivability problem "given a $\Sigma$-calculus $P$, does $P \vdash A$?" is undecidable (Corollary 2.12, the case $P_0 = \{A\}$ of clause 1), even when $A$ has the form $B \to B$.

## Depends on

- [Propositional calculi with modus ponens and substitution](propositional-calculi-with-modus-ponens-and.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Tag systems emulate Turing machines](../../../../TheoryOfComputation/equivalence-of-models/tag-systems/tag-systems-emulate-turing-machines.md)
- [Bokov’s calculus for a tag-system input](tag-system-input-calculus.md)
- [Word codes follow from the weakening axiom](word-codes-follow-from-weakening.md)
- [The tag-system simulation axioms follow from weakening](tag-simulation-axioms-follow-from-weakening.md)

## Expansion

As in Bokov’s 2015 construction, the reduction uses a fixed Post tag system $T$ with an undecidable halting problem, as in Theorem 3.2 and the restriction to nonempty appended words discussed there. The input calculus $P_{T,P_0,\xi}$ is defined. To obtain clause 1, establish the equivalence in Lemma 3.17: for each nonempty input $\xi$ and each $P_0$ with at least one axiom, $T$ halts on $\xi$ if and only if $P_0\le P_{T,P_0,\xi}$. This requires proving that tag productions yield derivations of word codes and that derivations cannot trigger the halting axioms before a halting word is reached. The converse also requires choosing the coding formula so that a nonhalting derivation cannot yield an axiom of $P_0$. Applying the equivalence to fixed-system halting gives the extension reduction in Section 4.1.

For clause 2, the word-code and simulation lemmas cover the input axioms and the production and rebracketing axioms. The remaining step in Section 4.2 is to account for the halting axioms and conclude $P_{T,P_0,\xi}\le P_0$ whenever $P_0$ derives $x\to(y\to x)$, so the same instances satisfy the completeness promise.

Clause 2 weakens the hypothesis of the earlier completeness result for extensions of intuitionistic implicational logic (Theorem 2.7). Clause 1 goes beyond Marcinkowski’s result for single-axiom calculi whose axiom is an implicational tautology not of the form $B\to B$ (Theorem 2.4). Theorem 5.1 separately states that recognizing axiomatizations and recognizing completeness are undecidable if $P_0$ derives $x\to(F\to x)$ and $x$ does not occur in $F$. Bokov describes a modified encoding but leaves the proof of this variant to the reader.

## Sources

- Grigoriy V. Bokov, "Undecidable problems for propositional calculi with implication", *Logic Journal of the IGPL* 24(5):792–806, 2016, doi:10.1093/jigpal/jzw013; read as arXiv:1502.00978v1, <https://arxiv.org/abs/1502.00978v1>: Theorem 2.10, Corollaries 2.11 and 2.12, Theorems 2.4, 2.7, 3.2 and 5.1, and Section 4 of arXiv:1502.00978v1.
