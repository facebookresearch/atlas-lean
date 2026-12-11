# Testing a regular language on the leaf sequence

Let $\Sigma$ be a finite ranked alphabet and $D$ its set of nullary letters. For a finite ordered $\Sigma$-tree $u$, let $\operatorname{fr}(u)\in D^*$ be the sequence of its leaf labels in left-to-right order. For every regular word language $R\subseteq D^*$ there is a deterministic tree-walking automaton that accepts $u$ exactly when $\operatorname{fr}(u)\in R$. Bojańczyk uses a depth-first traversal to read the leaves in this order.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

None.

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), §3, forward construction following Lemma 3.3. The depth-first traversal it cites is illustrated on binary trees in M. Bojańczyk, [“Tree-walking automata”](https://www.mimuw.edu.pl/~bojan/upload/conflataBojanczyk08.pdf), LATA 2008, §2, Example 1.
