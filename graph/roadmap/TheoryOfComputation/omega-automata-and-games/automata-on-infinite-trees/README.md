# Automata on infinite trees

Finite automata running top-down on infinite binary trees, with Muller, Rabin, Streett, parity or Büchi conditions on
every path of a run. Muller, Rabin and parity tree automata recognize the same tree languages, which are closed under
complementation by the positional determinacy of parity games; Büchi tree automata are weaker. Emptiness is decidable and
every nonempty recognizable set contains a regular tree, and monadic second-order logic over the binary tree defines exactly
the recognizable tree languages, so its theory S2S is decidable (Rabin's tree theorem).

The pages on qualitative semantics distinguish two other tests: almost every branch must pass in
**every** run for universal acceptance, but only in **almost every** run for almost-sure probabilistic
acceptance (Berthon et al., [*Alternating Tree Automata with Qualitative Semantics*](https://arxiv.org/abs/2002.03664v2),
*ACM Transactions on Computational Logic* 22(1), 2020, arXiv:2002.03664v2, §§2.5 and 2.7).

- [Tree automata on infinite trees](tree-automata-on-infinite-trees.md)
- [Infinite-tree automata model](infinite-tree-automata-model/README.md)
- [Muller, Rabin and Streett tree automata recognize the same sets](muller-rabin-streett-tree-equivalence.md)
- [Muller tree automata convert to parity tree automata](muller-tree-automata-convert-to-parity-tree-automata.md)
- [Büchi tree automata are weaker than Muller tree automata](buchi-tree-automata-are-weaker-than-muller-tree-automata.md)
- [Acceptance of a tree as a game](acceptance-of-a-tree-as-a-game.md)
- [Complementation of parity tree automata](complementation-of-parity-tree-automata.md)
- [Regular infinite trees](regular-infinite-trees.md)
- [Rabin's basis theorem](rabin-s-basis-theorem.md)
- [Nonemptiness of a Rabin tree automaton as a finite Rabin game](nonemptiness-of-a-rabin-tree-automaton-as-a-rabin-game.md)
- [Nonemptiness of Rabin tree automata is NP-complete](nonemptiness-of-rabin-tree-automata-np-complete.md)
- [Nonemptiness of Rabin tree automata in time $(mn)^{O(n)}$](nonemptiness-of-rabin-tree-automata-in-time-mn-to-the-o-n.md)
- [Monadic second-order logic of two successors](monadic-second-order-logic-of-two-successors.md)
- [Monadic second-order formulas over the binary tree and tree automata](mso-formulas-over-the-binary-tree-and-tree-automata.md)
- [Rabin's tree theorem](rabin-s-tree-theorem.md)
- [Weakly definable tree languages](weakly-definable-tree-languages.md)
- [Universal qualitative co-Büchi language](universal-qualitative-language.md)
- [Simple probabilistic word automata](simple-probabilistic-word-automata.md)
- [Strict cut-point emptiness at one half for simple probabilistic automata is undecidable](simple-strict-emptiness.md)
- [The value-1 problem for simple probabilistic word automata is undecidable](simple-value-one.md)
- [Almost-sure co-Büchi language on infinite words](almost-sure-co-buchi-word-language.md)
- [A simple co-Büchi automaton for infinitely many separators](infinitely-many-separators.md)
- [Almost-sure emptiness for simple co-Büchi word automata is undecidable](simple-co-buchi-word-emptiness.md)
- [Almost-sure qualitative co-Büchi language of a probabilistic tree automaton](probabilistic-tree-language.md)
- [Run measure of a probabilistic tree automaton](probabilistic-run-measure.md)
- [Testing qualitative co-Büchi acceptance by the run measure](qualitative-run-measure-criterion.md)
- [Two probabilistic tree automata from a simple word automaton](two-probabilistic-tree-automata.md)
- [Duplicating a successor tests the words on almost every branch](duplicated-successors-and-branch-words.md)
- [Duplicating and randomly ordering successors give the same qualitative language](equal-qualitative-tree-languages.md)
- [The reduction from words to universal trees preserves nonemptiness](word-to-universal-tree-nonemptiness.md)
- [Emptiness of universal co-Büchi tree automata with qualitative semantics is undecidable](universal-co-buchi-tree-automata-with-qualitative.md)
- [Successor iff](successor-iff.md)
- [Direction eq](direction-eq.md)
- [To Labels eq true](to-labels-eq-true.md)
- [Mem of Labels](mem-of-labels.md)
- [Assignment Equiv Labeling apply](assignment-equiv-labeling-apply.md)
- [Assignment Equiv Labeling symm apply](assignment-equiv-labeling-symm-apply.md)
- [Realize eq](realize-eq.md)
- [Realize succ](realize-succ.md)
- [Realize mem](realize-mem.md)
- [Realize bot](realize-bot.md)
- [Realize neg](realize-neg.md)
- [Realize conj](realize-conj.md)
- [Realize all Node](realize-all-node.md)
- [Realize ex Node](realize-ex-node.md)
- [Realize all Set](realize-all-set.md)
- [Realize ex Set](realize-ex-set.md)
- [Mem tree Language](mem-tree-language.md)
- [To Labels mem tree Language](to-labels-mem-tree-language.md)
- [Mem theory](mem-theory.md)
