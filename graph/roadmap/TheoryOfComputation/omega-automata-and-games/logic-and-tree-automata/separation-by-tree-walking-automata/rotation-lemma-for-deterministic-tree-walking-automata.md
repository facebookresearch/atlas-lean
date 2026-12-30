# Rotation lemma for deterministic tree-walking automata

For a tree language recognized by a deterministic tree-walking automaton, some binary term built from a binary and a nullary letter gives the same membership whichever way two nested copies of it are bracketed.

**Lemma (Bojańczyk and Colcombet).** Let $\Sigma$ be a finite ranked alphabet that has a letter $a$ of arity $2$ and a nullary letter $c$, and let $L \subseteq \mathrm{trees}\,\Sigma$ be recognized by a [deterministic tree-walking automaton](deterministic-tree-walking-automata.md). Then there is a binary term $t \in \mathrm{trees}_2 \{a, c\}$ such that the ternary terms

$$
t(t(*, *), *) \qquad\text{and}\qquad t(*, t(*, *))
$$

are [$L$-equivalent](terms-and-equivalence-relative-to-a-tree-language.md).

## Remarks

The source's claims beyond the statement above. Bojańczyk and Colcombet prove a variant with a weaker notion of $L$-equivalence, which only considers contexts in which every port is a left child and fillings by trees with at least two nodes; for the term built in their proof the two notions coincide (footnote 1, p. 4).

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Terms over a ranked alphabet and equivalence relative to a tree language](terms-and-equivalence-relative-to-a-tree-language.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here, which takes the lemma from Bojańczyk and Colcombet, *Tree-walking automata cannot be determinized* (2006): their Lemma 18 proves a variant with a slightly coarser notion of $L$-equivalence, and the source notes that the term built in that proof gives the lemma as stated (Lemma 3.2 and footnote 1, p. 4).

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: Lemma 3.2 (the Rotation Lemma) and footnote 1 (Section 3, p. 4).
- Mikołaj Bojańczyk and Thomas Colcombet, *Tree-walking automata cannot be determinized*, Theoretical Computer Science 350(2–3), 2006, pp. 164–173, Lemma 18 (not read; unverified); cited in the paper above.
