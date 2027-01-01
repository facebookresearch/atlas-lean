# Definite languages

Fix a finite alphabet $\Sigma$. For each word $w\in\Sigma^*$ the prefix test for $w$ accepts the language

$$
w\Sigma^*=\{wv:v\in\Sigma^*\}.
$$

A language over $\Sigma$ is **definite** if it is a finite Boolean combination of these languages, using union, intersection and complement relative to $\Sigma^*$. The tests concern prefixes, not suffixes. The empty word is allowed as $w$, so the test for it accepts every word.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §1, p. 20:2, and §6, p. 20:21 (definition before Theorem 27).
