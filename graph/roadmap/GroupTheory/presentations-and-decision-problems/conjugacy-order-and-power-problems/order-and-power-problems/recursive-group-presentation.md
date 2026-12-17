# Recursive presentation of a group

Let $S$ be a set of generator symbols with distinct codes in $\mathbb N=\{0,1,2,\ldots\}$. The free group $F(S)$ consists of reduced finite words in the symbols and their formal inverses, with multiplication by concatenation followed by cancellation of adjacent inverse pairs. A presentation $(S\mid R)$ of a group $G$ identifies $G$ with $F(S)/N$, where $R$ is a set of relator words in $F(S)$ and $N$ is the smallest normal subgroup of $F(S)$ containing $R$.

To code a reduced word, use letter code $2s$ for a generator with code $s$ and $2s+1$ for its inverse. Encode a sequence of letter codes $a_1,\ldots,a_k$ by $\prod_{i=1}^{k}p_i^{a_i+1}$, where $p_i$ is the $i$-th prime; the empty word has code $1$. A set of codes is computably enumerable if it is empty or is the range of a total computable function $\mathbb N\to\mathbb N$, meaning a function computed by an algorithm that halts on every input. The presentation is recursive if both the set of generator codes and the set of reduced relator-word codes are computably enumerable.

## Depends on

- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. McCool, "Unsolvable problems in groups with solvable word problem", Canadian Journal of Mathematics 22 (1970), no. 4, 836–838, doi:10.4153/CJM-1970-094-6, Section 2, p. 836.
