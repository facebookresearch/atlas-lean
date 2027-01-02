# A hom-initial model for the auxiliary TBox of an enriched abstraction

**Lemma (Lutz and Wolter, proof of Lemma 6.7(4)).** Let $\mathcal T^{\exists}$ be the auxiliary TBox of an enriched abstraction. For each index $B$ of its auxiliary inclusions, those inclusions require every element to have an $r_B$-successor and an $s_B$-successor belonging to $Z_B$, where $r_B,s_B$ are role names and $Z_B$ is a concept name. For a nonempty ABox $\mathcal A$, write $\mathsf{Ind}(\mathcal A)$ for the set of names occurring in its assertions.

A hom-initial model $\mathcal I_{\mathcal A}^{\exists}$ of $\mathcal T^{\exists}$ and $\mathcal A$ is given by the following word construction. Its elements are a name $a\in\mathsf{Ind}(\mathcal A)$ followed by a finite, possibly empty, sequence of auxiliary role labels $r_B$ and $s_B$. Identify the word with empty sequence with $a$ itself. Retain the facts of $\mathcal A$ on those names. For each word $w$ and each index $B$, add an $r_B$-edge from $w$ to $wr_B$ and an $s_B$-edge from $w$ to $ws_B$, and put $ws_B$ in $Z_B$. Here juxtaposition appends one label to a word. There are no other concept or role facts.

Hom-initiality means that for every model $\mathcal M$ of $\mathcal T^{\exists}$ and $\mathcal A$, there is a map from $\mathcal I_{\mathcal A}^{\exists}$ to $\mathcal M$ that fixes the names in $\mathsf{Ind}(\mathcal A)$ and preserves membership in each concept name and preserves every role edge.

## Depends on

- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)

## Sources

- C. Lutz and F. Wolter, “The data complexity of description logic ontologies,” *Logical Methods in Computer Science* 13(4), Paper 7, 2017, doi:10.23638/LMCS-13(4:7)2017, [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), Section 6, p. 35, construction of the hom-initial model in the proof of Lemma 6.7(4), using the word construction from pp. 34–35.
