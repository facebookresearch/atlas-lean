# Class automata

A class automaton chooses one relabeling of its input, then checks it once for each data value that occurs. In each check, every position is visible: a bit distinguishes positions carrying the chosen data value from the rest. A data automaton sees only the subsequence at those positions. For example, Bojańczyk and Lasota's Example 2 requires each class in a word over $\{a,b\}$ to consist of two positions with at most one $a$ strictly between them. A class automaton recognizes this language; a data automaton does not.

- [Class automata on data words](class-automata-on-data-words.md)
- [Data automata test the class subsequence](data-automata-on-class-subsequences.md)
- [Encoding two-counter runs in data words](encoding-two-counter-runs-in-data-words.md)
- [Undecidability of class-automaton emptiness on data words](undecidability-of-class-automaton-emptiness-on-data-words.md)

## Two routes to undecidability

The direct route encodes two-counter machine runs in data words. Bojańczyk and Lasota also give a route through XPath. Their model takes finite ordered, unranked trees with an equivalence relation on the nodes; a word is the case in which each node has at most one child. The transducer preserves the tree shape, and the class condition tests a regular tree language with the current class marked.

Theorem 1 of Bojańczyk and Lasota recognizes each unary query $\varphi$ of their Extended Regular XPath: the input is a data tree with an extra bit at every node, and the automaton accepts exactly when the marked set equals the entire answer to $\varphi$. For satisfiability on words, restrict this language to word-shaped inputs with at least one marked position before testing emptiness: an accepted input then witnesses a nonempty answer to the query. The authors cite Benedikt, Fan and Geerts for the undecidability of XPath satisfiability already on data words. Emptiness for unrestricted class automata is undecidable both on words and on trees.

## Decidable restrictions on words

For data automata, Bojańczyk, David, Muscholl, Schwentick and Segoufin obtain decidable emptiness by reduction to reachability in vector addition systems with states. Wu's class automata with a priority class condition also have decidable emptiness: Wu relates their projected languages to the languages of priority multicounter automata, whose zero tests apply to an initial segment of the ordered counters.

## Sources

- M. Bojańczyk and S. Lasota, [“An extension of data automata that captures XPath”](https://doi.org/10.2168/LMCS-8(1:5)2012), *Logical Methods in Computer Science* 8(1:5), 2012 ([arXiv:1201.0597v2](https://arxiv.org/abs/1201.0597v2)). See §1, p. 1 (XPath satisfiability, citing M. Benedikt, W. Fan and F. Geerts, “XPath satisfiability in the presence of DTDs”); §2, pp. 3–5 (trees and queries); and §3, pp. 5–7 (Example 2, the comparison with data automata, the two routes to undecidability, and the marked-answer language in Theorem 1). Their reference [5] is M. Bojańczyk, C. David, A. Muscholl, T. Schwentick and L. Segoufin, “Two-variable logic on data words.”
- Z. Wu, [“A Decidable Extension of Data Automata”](https://doi.org/10.4204/EPTCS.54.9), *EPTCS* 54, 2011, pp. 116–130 ([arXiv:1106.1235v1](https://arxiv.org/abs/1106.1235v1)). See the abstract and introduction, §2 (priority multicounter automata and Theorem 1), §3 (Definition 11), and §4 (Theorem 18 and Corollary 19).
