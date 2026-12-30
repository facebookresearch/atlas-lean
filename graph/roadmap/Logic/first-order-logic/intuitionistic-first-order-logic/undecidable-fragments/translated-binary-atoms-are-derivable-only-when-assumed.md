# Translated binary atoms are derivable only when assumed

Let the relation symbols have arity at most two and let $\psi \mapsto \overline\psi$ be the [monadic translation](monadic-translation-of-easy-formulas.md). Let $\Gamma$ be a finite set of formulas whose [targets](monadic-translation-of-easy-formulas.md) are unary or nullary relation symbols, and let $\Sigma$ be a finite set of atoms whose relation symbols are binary. If $P$ is a binary relation symbol and $\overline{P(x, y)}$ is derivable from $\overline\Gamma \cup \overline\Sigma$ in [natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md), then $P(x, y) \in \Sigma$.

## Depends on

- [Easy formulas and their monadic translation](monadic-translation-of-easy-formulas.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)

## Proof depends on

- [Every derivable formula has a long normal proof](every-derivable-formula-has-a-long-normal-proof.md)
- [Proof terms for implication and universal quantification](proof-terms-for-implication-and-universal-quantification.md)
- [Long normal forms of proof terms](long-normal-forms-of-proof-terms.md)
- [Long normal proofs of atoms begin with a matching assumption](long-normal-proofs-of-atoms.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Lemma 4.7 and its proof in Section 4.1 (p. 14 of arXiv:1610.02675v3).
