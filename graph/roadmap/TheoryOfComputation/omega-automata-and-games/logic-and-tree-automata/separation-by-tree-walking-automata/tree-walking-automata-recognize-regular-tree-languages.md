# Deterministic tree-walking automata recognize only regular tree languages

Every tree language that a deterministic tree-walking automaton recognizes is regular, that is, recognized by a bottom-up finite tree automaton.

**Lemma.** Let $\Sigma$ be a finite ranked alphabet. For every [deterministic tree-walking automaton](deterministic-tree-walking-automata.md) over $\Sigma$, the set of trees over $\Sigma$ that it accepts is a [regular tree language](../bottom-up-runs-and-languages/is-recognizable.md).

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Recognizable tree language](../bottom-up-runs-and-languages/is-recognizable.md)

## Proof depends on

Dependencies not recorded.

## Expansion

This node is still to be broken down. Its proof is not in the source read here, which uses the statement as known in the proof of Lemma 3.4 (p. 6) and refers to Fact 1 of Bojańczyk, *Tree-walking automata* (LATA 2008).

## Sources

- Mikołaj Bojańczyk, *It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton*, Fundamenta Informaticae 154(1–4), 2017, pp. 37–46, doi:10.3233/FI-2017-1551; read in arXiv:1703.04997v2, whose numbering and pages are used here: the proof of Lemma 3.4 (p. 6), which uses the statement as known and refers to Fact 1 of the work below.
- Mikołaj Bojańczyk, *Tree-walking automata*, in *Language and Automata Theory and Applications (LATA 2008)*, revised papers, 2008, pp. 1–2, Fact 1 (not read; unverified); cited in the paper above.
