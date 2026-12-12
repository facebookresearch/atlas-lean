# Tree automata on infinite trees

A [labelled full binary tree](infinite-tree-automata-model/tree.md) has a letter at every node reached by a finite sequence of left and right steps. A top-down tree automaton reads such a tree by assigning states to its nodes. The models below use a finite alphabet and a finite state set. They share the same local rule: the root starts in the initial state, and a transition specifies the ordered pair of child states for the state and input letter at a node. The [Muller run predicate](infinite-tree-automata-model/muller-tree-automata/is-run.md) is one instance of this rule.

Acceptance adds a condition on infinite branches. Following the states on a branch gives a sequence; its [infinitely recurring states](infinite-tree-automata-model/inf-on-path.md) are the input to the branch test. A tree is accepted when **one** run on the whole tree passes the test on **every** branch. Choosing a different run for each branch would be a different requirement.

## Acceptance conditions

- [Muller](infinite-tree-automata-model/muller-tree-automata/muller-tree-automaton.md): the set of infinitely recurring states on the branch must belong to the specified family. See the [branch condition](infinite-tree-automata-model/muller-tree-automata/is-successful.md) and [accepted trees](infinite-tree-automata-model/muller-tree-automata/language.md).
- [Büchi](infinite-tree-automata-model/buchi-tree-automata/buchi-tree-automaton.md): at least one accepting state must recur infinitely often. See the [branch condition](infinite-tree-automata-model/buchi-tree-automata/is-successful.md) and [accepted trees](infinite-tree-automata-model/buchi-tree-automata/language.md).
- [Rabin](infinite-tree-automata-model/rabin-tree-automata/rabin-tree-automaton.md): some pair must have a recurring state in its first set and none in its second. The pair can vary by branch. See the [branch condition](infinite-tree-automata-model/rabin-tree-automata/is-successful.md) and [accepted trees](infinite-tree-automata-model/rabin-tree-automata/language.md).
- [Streett](infinite-tree-automata-model/streett-tree-automata/streett-tree-automaton.md): for every pair, if a state in its first set recurs infinitely often, then so does a state in its second. See the [branch condition](infinite-tree-automata-model/streett-tree-automata/is-successful.md) and [accepted trees](infinite-tree-automata-model/streett-tree-automata/language.md).
- [Parity (Rabin chain)](infinite-tree-automata-model/parity-tree-automata/parity-tree-automaton.md): the [chain condition](infinite-tree-automata-model/parity-tree-automata/is-successful.md) used for [accepted trees](infinite-tree-automata-model/parity-tree-automata/language.md) instead asks for a chain pair with no recurring state in its first set and at least one in its second. The same chain gives [priority cells](infinite-tree-automata-model/parity-tree-automata/parity-cell.md) for the separate [index test](infinite-tree-automata-model/parity-tree-automata/is-index-successful.md): the least priority that recurs infinitely often on the branch must be even.

Thomas lists the two sets in each Rabin and Streett pair in the reverse order from the linked definitions. In the preprint's Rabin pairs the first set supplies the finite-visit requirement; in the Streett pairs recurrence in the second set requires recurrence in the first. The parity chain uses Thomas's order.

## Comparing tree languages

A [recognizable set of trees](infinite-tree-automata-model/is-recognizable.md) is the language of some Muller tree automaton. The [Muller–Rabin–Streett comparison](muller-rabin-streett-tree-equivalence.md) states the equality of their language classes and, separately, the equivalence of the two tests for a run of a parity tree automaton. Equal language classes do not mean that the automata or their tests are the same.

## Sources

- W. Thomas, [“Languages, Automata, and Logic”](https://www.cs.cornell.edu/courses/cs6860/2010fa/Handouts/thomas.pdf), Bericht 9607, Universität Kiel, May 1996 (preprint of the chapter in G. Rozenberg and A. Salomaa (eds.), *Handbook of Formal Languages*, vol. 3, Springer, 1997). All locators use the 1996 preprint's numbering: §2.1 for full binary trees; §5.1, pp. 28–29, for the Büchi, Rabin, and Streett conditions on state sequences; §6.1, especially Definition 6.1 and the ensuing remarks, for their use on branches and the Muller model; and Definition 6.4 and the following paragraph for the parity chain and index test.
