# Minimal true inputs give a smallest DNF for a monotone Boolean property

Represent an input by the set of its positive bits and a conjunction by two disjoint sets
of required positive and negative bits. For an upward-closed property, the minimal true
inputs generate the whole property as positive conjunctions. Moreover every DNF for it
contains each of those inputs as the positive part of some term; dropping all negative
literals changes no output. Thus even signed terms cannot reduce the minimum term count.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 4.3, p. 107, which asks about monotone DNF representations and about monotone functions computed using negative literals. The minimum term count, its description by minimal accepting inputs and the removal of negative literals from consistent terms are proved here.
