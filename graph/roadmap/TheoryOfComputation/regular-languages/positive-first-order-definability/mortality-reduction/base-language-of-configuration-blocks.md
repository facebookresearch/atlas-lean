# The base language of typed configuration blocks

Let $C_i$ be the configuration words of type $i\in\{1,2,3\}$ for a machine with cyclic state types, and let $\#$ separate successive words. The base language $L_{\mathrm{base}}$ consists of nonempty sequences of these blocks whose types follow the cycle $1\to2\to3\to1$ and include type $1$ at least once. No separator follows the last block. In regular-expression notation ($+$ is union and $\varepsilon$ is the empty word), this is

$$
(\varepsilon+C_3\#+C_2\#C_3\#)(C_1\#C_2\#C_3\#)^*(C_1+C_1\#C_2+C_1\#C_2\#C_3).
$$

The condition between successive blocks is on their types, not on whether they encode successive configurations of a single run.

## Depends on

- [Typed configuration words](../typed-configuration-words.md)

## Proof depends on

None.

## Sources

- Denis Kuperberg, [“Positive First-order Logic on Words and Graphs”](https://arxiv.org/pdf/2201.11619v5), *Logical Methods in Computer Science* 19(3):7 (2023), §6.3, p. 7:25, formula for the base language.
