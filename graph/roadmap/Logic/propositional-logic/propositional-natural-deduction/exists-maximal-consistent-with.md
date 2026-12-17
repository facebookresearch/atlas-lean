# Lindenbaum's lemma for propositional natural deduction

Let $T$ be a theory. Every set
$S$ of propositions that is consistent relative to $T$ is contained in a set $M$ that is
consistent relative to $T$ and not properly contained in any other set consistent relative to
$T$.

## Remarks

The order is inclusion and consistency is relative to the same $T$ throughout. Maximality says that no proper consistent extension of $M$ exists; it does not require $M$ to contain all other consistent sets.

See [The consistency predicate](consistent-with.md).

[Formal statement](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/Propositional/NaturalDeduction/Completeness.lean#L94-L101).

## Sources

- D. van Dalen, [*Logic and Structure*](https://web-wp.archive.org/web/20250814075039/https://www.cin.ufpe.br/~mlogica/livros/Logic%20and%20Structure%20-%20Van%20Dalen.pdf), fourth edition, corrected second printing (2008), §1.5, Definition 1.5.6 and Lemma 1.5.7, p. 44 (existence of a maximal consistent extension for the textbook’s countable language).
