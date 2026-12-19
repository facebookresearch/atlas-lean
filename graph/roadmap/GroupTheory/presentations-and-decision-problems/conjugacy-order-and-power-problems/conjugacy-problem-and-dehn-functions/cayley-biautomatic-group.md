# Cayley biautomatic group

**Definition (Miasnikov and Šunić, Definition 2).** Let $G$ be a group with a finite generating set $S$. A Cayley biautomatic presentation consists of a regular language $L$ over a finite alphabet and a bijection $\psi:L\to G$ such that, for each $s\in S$, both relations

$$
\{(u,v)\in L^2:\psi(v)=\psi(u)s\},\qquad
\{(u,v)\in L^2:\psi(v)=s\psi(u)\}
$$

are regular. Here a relation on pairs of words is regular if a finite automaton recognizes the language of their convolutions: the letters are read in pairs, padding the shorter word on the right with a fresh symbol. The group is Cayley biautomatic if it admits such a presentation. Both multiplication relations must use the same language and naming bijection.

## Depends on

- [Group](../../../group-basics/group.md)

## Sources

- A. Miasnikov and Z. Šunić, “Cayley graph automatic groups are not necessarily Cayley graph biautomatic”, LATA 2012, Lecture Notes in Computer Science 7183 (2012), 401–407, https://doi.org/10.1007/978-3-642-28332-1_34. Read in [arXiv:1108.2759v1](https://arxiv.org/pdf/1108.2759v1), §2, p. 3 (convolution and regular relations) and p. 4 (Definition 2).
