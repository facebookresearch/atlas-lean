# Blumensath–Grädel decidability of automatic structures

Every structure with an automatic presentation has a decidable first-order theory, even with the quantifiers 'there are infinitely many' and modular counting over finite sets of witnesses, and the automatic structures are exactly those interpretable in a universal structure on words.

**Theorem (Blumensath and Grädel, 2000).** A structure over a finite relational signature is automatic if it has an isomorphic copy whose universe is a regular language $D \subseteq \Sigma^*$ and whose relations, including equality, are recognized by synchronous multi-tape finite automata reading tuples of words padded to equal length; such a list of automata is an automatic presentation. Extend first-order logic by the quantifiers $\exists^{\infty} x\, \varphi$ (the set of witnesses is infinite) and, for integers $m > 0$ and $0 \le k < m$, $\exists^{(k, m)} x\, \varphi$, which holds if and only if the set of witnesses is finite and its cardinality is congruent to $k$ modulo $m$. There is an algorithm that, given an automatic presentation of a structure $\mathfrak A$ and a sentence $\varphi$ of this extended logic, decides whether $\mathfrak A \models \varphi$. Moreover a structure is automatic if and only if it is first-order interpretable in $\mathfrak S = (\{0, 1\}^*, \sigma_0, \sigma_1, \preceq, \mathrm{el})$, with the two successor functions, the prefix order and the equal-length relation.

## Expansion

By induction on formulas, every formula defines, in the presentation, a relation recognized by a synchronous automaton computable from the formula: Boolean connectives use product and complementation, and existential quantification uses projection. For $\exists^{\infty}$, a set of words accepted along a fixed choice of the other coordinates is infinite iff it contains words of unbounded length, which reduces to an automata-definable pumping condition. The modular counting quantifiers need an additional construction: for a finite set of witnesses the automaton must count accepted words modulo $m$, which is done by a determinization-and-counting construction on the projection rather than by Boolean closure and projection alone. The interpretation characterization codes automata runs inside $\mathfrak S$ using the prefix order and equal length.

Key unstated prerequisites needed before this node is ready for formalization:

- Synchronous multi-tape automata and their closure under Boolean operations and projection
- Pumping criteria for infinitude of definable sets in automatic presentations
- Modular counting of finite sets of accepted words by automata

## Depends on

None.

## Proof depends on

- [Kleene's theorem: DFA languages are regex-denoted](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/exists-regex-of-dfa.md)

## Sources

- A. Blumensath and E. Grädel, "Automatic structures", in *Proceedings of the 15th Annual IEEE Symposium on Logic in Computer Science* (2000), 51–62, [doi:10.1109/LICS.2000.855755](https://doi.org/10.1109/LICS.2000.855755) (main theorems).
