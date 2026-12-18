# Linear-time μ-calculus

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Dual negation of linear μ-calculus formulas](neg.md)
- [Negation of linear μ-calculus formulas is an involution](neg-neg.md)
- [Closedness of a μ-calculus formula at a binder depth](closed-at.md)
- [Closed linear μ-calculus formula](closed.md)
- [Depth of a linear μ-calculus formula](depth.md)
- [Extending an environment under a binder](extend-env.md)

## Satisfaction

- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Satisfaction is monotone in the environment](sat-mono-env.md)
- [Satisfaction is monotone in the bound variable](sat-mono-extend.md)
- [Least fixed point is a pre-fixed point](mu-pre-fixed.md)
- [Least fixed point is a fixed point: lower inclusion](mu-le-fixed.md)
- [The μ unfolding](sat-mu-unfold.md)
- [Greatest fixed point is a post-fixed point](nu-post-fixed.md)
- [Greatest fixed point is a fixed point: upper inclusion](nu-le-post-fixed.md)
- [The ν unfolding](sat-nu-unfold.md)
- [Park induction](mu-induction.md)
- [Coinduction](nu-coinduction.md)
- [The μ operator as a monotone operator on predicates](mu-op.md)
- [μ-formulas denote least fixed points](sat-mu-eq-lfp.md)
- [ν-formulas denote greatest fixed points](sat-nu-eq-gfp.md)
- [Closed formulas do not depend on the environment](sat-closed-env.md)

## Duality

- [Complementing an environment commutes with extension](extend-env-compl.md)
- [Double complement of a predicate](compl-compl.md)
- [Duality](sat-neg.md)

## Eventually Always

- [Eventually operator in the linear μ-calculus](f.md)
- [Always operator in the linear μ-calculus](g.md)
- [The linear μ-calculus `F` is eventuality](f-iff.md)
- [The linear μ-calculus `G` is universality over the future](g-iff.md)

## Encoding

- [Pairing code of linear μ-calculus formulas](linear-mu-code.md)
- [Injectivity of the linear μ-calculus code](linear-mu-code-injective.md)
- [Fuelled decoding of linear μ-calculus codes](linear-mu-decode-fuel.md)
- [Decoding linear μ-calculus codes](linear-mu-decode.md)
- [Formula depth is bounded by its code](linear-depth-le-code.md)
- [Fuelled decoding inverts encoding](linear-mu-decode-fuel-linear-mu-code.md)
- [Decoding inverts the linear μ-calculus encoding](linear-mu-decode-linear-mu-code.md)
- [Token-list encoding of linear μ-calculus formulas](linear-mu-tokens.md)
- [Fuelled parser for linear μ-calculus token lists](linear-mu-parse-fuel.md)
- [Decoding a linear μ-calculus token list to a formula](linear-mu-decode-list.md)
- [Fuelled parsing inverts linear μ-calculus token encoding](linear-mu-parse-fuel-tokens.md)
- [Token-list decoding inverts linear μ-calculus token encoding](linear-mu-decode-list-tokens.md)

## Expressive power and decision problems

The linear-time μ-calculus (νTL) extends linear temporal logic with least and greatest fixpoint operators over infinite words. It captures the full class of ω-regular languages (Dam, FSTTCS 1992 and TCS 1994; Bradfield and Stirling, 2007), and its satisfiability and finite-state model-checking problems admit automata-theoretic and local tableau decision procedures, with co-NLOGSPACE-completeness in transition-system size and PSPACE-completeness in specification size for Vardi's μTL and the corresponding upper bounds for future-only νTL (Vardi, POPL 1988; Bradfield, Esparza and Mader, ICALP 1996; background survey in the unrefereed preprint [Liu, Duan and Tian, arXiv:1507.05513v1](https://arxiv.org/abs/1507.05513v1), Section 1).

- [Every finite-state Büchi automaton translates to a linear-time μ-calculus formula](buchi-automaton-to-linear-mu-formula.md)
- [Greatest and least fixed points of Büchi automata](fixed-point-buchi-automata.md)
- [Every closed linear-time μ-calculus formula translates to a finite-state Büchi automaton](linear-mu-formula-to-buchi-automaton.md)
- [The linear-time μ-calculus captures the ω-regular languages](linear-mu-calculus-captures-omega-regular-languages.md)
- [Adorned pre-models and well-foundedness for the linear-time μ-calculus](adorned-pre-model.md)
- [Linear-time μ-calculus satisfiability via well-founded adorned pre-models](satisfiability-iff-well-founded-adorned-pre-model.md)
- [Exponential-size Büchi automaton for a linear-time μ-calculus formula](exponential-buchi-automaton-for-linear-mu-formula.md)
- [Automata-theoretic decision procedure for linear-time μ-calculus satisfiability](automata-decision-procedure-for-linear-mu-satisfiability.md)
- [Automata-theoretic model checking of finite transition systems for the linear-time μ-calculus](automata-model-checking-for-linear-mu-calculus.md)
- [Tableau system for local model checking of the linear-time μ-calculus](tableau-system-for-linear-mu-model-checking.md)
- [Soundness, completeness and complexity of tableau model checking for the linear-time μ-calculus](tableau-model-checking-for-linear-mu-calculus.md)
