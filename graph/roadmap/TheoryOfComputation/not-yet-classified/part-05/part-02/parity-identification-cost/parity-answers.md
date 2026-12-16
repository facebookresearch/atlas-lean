# Answer history of a parity learner

A deterministic learner chooses its next query
vector from the answers already seen. For a hidden binary vector $a$, the oracle's answer to
$q$ is their inner product modulo two. After $d$ steps the transcript consists of $d$ bits.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 1.27, p. 38, asks for the number of queries needed to determine a binary linear function. The adaptive answer-history representation is defined here.
