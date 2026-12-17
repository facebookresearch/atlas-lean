# Separating set and set-separator code

Let $U$ be a finite universe. For subsets $A, B \subseteq U$, a set $S \subseteq U$ is a *separating set* for $(A, B)$ if $A \subseteq S$ and $S \cap B = \emptyset$. A *set-separator code* on $U$ is a pair consisting of an encoder $\mathrm{enc}$, sending each pair $(A, B)$ of disjoint subsets of $U$ to a finite binary string, possibly empty, and a decoder $\mathrm{sep} : \{0,1\}^* \times U \to \{0,1\}$, such that for every disjoint pair the decoded set $\{x \in U : \mathrm{sep}(\mathrm{enc}(A,B), x) = 1\}$ is a separating set for $(A, B)$. Neither injectivity of $\mathrm{enc}$ nor any condition on the decoder away from its emitted strings is required.

The code is **prefix-free** if the set of strings it emits is prefix-free: for any two distinct strings in the image of $\mathrm{enc}$, neither is a prefix of the other. Different pairs may share a string, and the empty string can be emitted only if it is the only emitted string.

## Sources

- T. Li, J. Liang, H. Yu and R. Zhou, "Tight Cell-Probe Lower Bounds for Dynamic Succinct Dictionaries", 64th IEEE Symposium on Foundations of Computer Science (FOCS), 2023.
- B. Chazelle, J. Kilian, R. Rubinfeld and A. Tal, "The Bloomier Filter: An Efficient Data Structure for Static Support Lookup Tables", Proceedings of the 15th ACM-SIAM Symposium on Discrete Algorithms (SODA), 2004.
