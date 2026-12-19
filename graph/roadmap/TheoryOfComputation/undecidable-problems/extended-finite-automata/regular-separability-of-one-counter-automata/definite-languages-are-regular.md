# Definite languages are regular

For every finite alphabet $\Sigma$, every [definite language](definite-languages.md) over $\Sigma$ is regular. That is, if $D\subseteq\Sigma^*$ is a finite Boolean combination of prefix tests $w\Sigma^*$, then a finite automaton accepts exactly $D$.

## Depends on

- [Definite languages](definite-languages.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Single-word languages are regular](../../../automata-and-formal-languages/regular-languages-and-finite-automata/finite-languages/singleton-word.md)

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §1, pp. 20:2–20:3 (definition and the inclusion just before Theorem 2), and §2, pp. 20:3–20:4 (regular languages).
