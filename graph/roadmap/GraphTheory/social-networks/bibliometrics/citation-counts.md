# From reference rows to citation counts

The observed work-level citation count assigns every target in the finite corpus `P` the
number of distinct eligible sources in `S` with an incoming pair in `citationPairs`. Multiple
supporting rows give one unit-weight pair. Sources may lie outside `P`; distinct works by the same
creator remain eligible. A target with no observed eligible incoming pair has count zero.

When reporting `P`, `S`, and the admitted rows, specify database coverage, document types,
snapshot, and citing-publication window. Zero describes absence of observed eligible citations
under that policy, without asserting absence of citations elsewhere or complete database coverage.
Finiteness of `P` and `S` and exclusion of self-links are the counting policy of this definition.

## A database exercise

An invented citing work U contains two mentions of A. One index records `U → print-17`; another records `U → scan-42`. Under the [catalog crosswalk](records-and-works.md) both observations map to `(U,A)`. They give A one citing work even if more mention or provenance rows arrive. Counting rows before and after deduplication answers different questions.

Use [set projection](../../../ComputerScience/databases/relational-algebra/project.md) on the resolved rows to keep only source and target keys. Start the count from the target list, not just the resulting pairs, or uncited works will disappear. Compare [document frequency](../../../ComputerScience/databases/information-retrieval/df.md): it counts *documents containing a term*, not the number of times the term occurs. Here the distinct objects are *works citing a target*, not search results.

## Expansion

Statement prerequisites:

None beyond finite sets and cardinality.

## Sources

- *The OpenCitations Index: description of a database providing open citation data*, [“Representing citation data,” Fig. 1 and the citing/cited entity descriptions; “Provenance, change tracking, and dataset metadata”](https://doi.org/10.1007/s11192-024-05160-7).
