# Turning a three-query verifier into exact three-literal clauses

For each seed from
a finite family, a Boolean proof verifier queries three
distinct positions, then applies an arbitrary predicate to those three answers. There is a
CNF with at most eight clauses per seed, each containing literals on three distinct variables.
For every proof assignment the number of clauses it violates is
exactly the number of seeds that reject it. Consequently, when some seed rejects, the fraction
of failed clauses is at least one eighth of the rejection probability under a uniform seed.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, The proof of Theorem 7.35, p. 189, uses three-literal constraints; Exercise 7.12, p. 197, asks for a three-query PCPP conversion. The direct finite encoding of each three-bit predicate with at most eight clauses and the exact violation count is proved here.
