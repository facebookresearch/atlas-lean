# Polite and strongly polite theories

A many-sorted theory $T$ is polite (respectively strongly polite) on sorts $S$ if $T$ is $S$-smooth and $S$-finitely witnessable (respectively strongly $S$-finitely witnessable); strong politeness is preserved under disjoint combination on reduced sort sets and under merging two sorts in $S$ into a fresh sort.

Let $\Sigma = (\Sigma_S, \Sigma_F, \Sigma_P)$ be a many-sorted signature and let $S \subseteq \Sigma_S$ be a set of sorts.

**Definition (Ranise–Ringeissen–Zarba; Jovanović–Barrett; Casal–Rasga).**

1. A $\Sigma$-theory $T$ is *polite with respect to $S$* (Ranise–Ringeissen–Zarba 2005, Definition 9) if $T$ is smooth with respect to $S$ and finitely witnessable with respect to $S$.
2. A $\Sigma$-theory $T$ is *strongly polite with respect to $S$* (Jovanović–Barrett 2010, Definition 7, where the strengthened notion is called "polite"; named "strongly polite" in Casal–Rasga 2018 and Sheng et al. 2021) if $T$ is smooth with respect to $S$ and strongly finitely witnessable with respect to $S$.

Strong politeness is closed under disjoint combination in the following sense (Jovanović–Barrett 2010, Theorem 1): if $T_1$ is strongly polite with respect to $S_1$ and $T_2$ is strongly polite with respect to $S_2$ with $\Sigma_{1,S} \cap \Sigma_{2,S} \subseteq S_2$, then $T_1 \oplus T_2$ is strongly polite with respect to $S_1 \cup (S_2 \setminus \Sigma_{1,S})$. For sort instantiation (Jovanović–Barrett 2010, Theorem 4), if $T$ is strongly polite with respect to $S$, $\sigma_1, \sigma_2 \in S$, and $s \notin \Sigma_S$ is a fresh sort, then the theory $T^{\sigma_1 = \sigma_2}_s$ obtained by merging $\sigma_1$ and $\sigma_2$ into $s$ is strongly polite with respect to $(S \setminus \{\sigma_1, \sigma_2\}) \cup \{s\}$. Strong politeness is strictly stronger than politeness: Sheng et al. (2021, Section 3.2, Lemmas 1–3) exhibit an empty-signature two-sorted theory $T_{2,3}$ that is smooth and finitely witnessable, hence polite, yet not strongly finitely witnessable, hence not strongly polite. Examples of strongly polite theories include the empty theory of equality over any finite set of sorts $S$ (Ranise–Ringeissen–Zarba 2005; Sheng et al. 2022, Section 3) and inductive algebraic datatypes with respect to their element sorts (Sheng et al. 2022); Jovanović and Barrett (2010, Example 2) also sketch a witness construction for extensional arrays.

## Depends on

- [Smooth and strongly finitely witnessable many-sorted theories](smooth-and-finitely-witnessable-theories.md)

## Proof depends on

- [Smooth and strongly finitely witnessable many-sorted theories](smooth-and-finitely-witnessable-theories.md)

## Sources

- S. Ranise, C. Ringeissen, and C. G. Zarba, "Combining data structures with nonstably infinite theories using many-sorted logic", in *FroCoS 2005*, LNCS 3717, Springer, 2005, pp. 48–64, [doi:10.1007/11559306_3](https://doi.org/10.1007/11559306_3) (Definition 9: polite theories).
- D. Jovanović and C. Barrett, "Polite theories revisited", in *LPAR-17*, LNCS 6397, Springer, 2010, pp. 402–416, [doi:10.1007/978-3-642-16242-8_29](https://doi.org/10.1007/978-3-642-16242-8_29), author's copy [https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf](https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf) (Definition 7, Example 2, Theorem 1: combination closure on $S_1 \cup (S_2 \setminus \Sigma_{1,S})$; Theorem 4: merging two sorts $\sigma_1, \sigma_2 \in S$ into a fresh sort $s$ with polite sort set $(S \setminus \{\sigma_1, \sigma_2\}) \cup \{s\}$).
- F. Casal and J. Rasga, "Many-sorted equivalence of shiny and strongly polite theories", *Journal of Automated Reasoning* 60(2):221–236, 2018, [doi:10.1007/s10817-017-9411-y](https://doi.org/10.1007/s10817-017-9411-y) (Section 2: "strongly polite" terminology).
- Y. Sheng, Y. Zohar, C. Ringeissen, J. Lange, P. Fontaine, and C. Barrett, "Polite combination of algebraic datatypes", *Journal of Automated Reasoning* 66(3):331–355, 2022, [doi:10.1007/s10817-022-09625-3](https://doi.org/10.1007/s10817-022-09625-3) (Sections 3–4: strong politeness of equality and algebraic datatypes).
- Y. Sheng, Y. Zohar, C. Ringeissen, A. Reynolds, C. Barrett, and C. Tinelli, "Politeness and stable infiniteness: stronger together", in *CADE-28*, LNCS 12699, Springer, 2021, pp. 148–165, [doi:10.1007/978-3-030-79876-5_9](https://doi.org/10.1007/978-3-030-79876-5_9), open copy [https://arxiv.org/pdf/2104.11738](https://arxiv.org/pdf/2104.11738) (Section 3.2, Lemmas 1–3: the two-sorted theory $T_{2,3}$ is polite but not strongly polite).
