# Decoding concepts from a Σ-abstraction

**Lemma (Lutz and Wolter, proof of Lemma 6.7(1)).** Let $\mathcal T$ be an $\mathcal{ALCI}$-TBox, let $\Sigma$ be a subset of its signature containing all its role names, and let $\mathcal I$ be a model of its enriched $\Sigma$-abstraction. For each concept name $B$ outside $\Sigma$, write $H_B=\forall r_B.\exists s_B.\neg Z_B$ for its abstraction, where $r_B,s_B$ are fresh role names and $Z_B$ is a fresh concept name. Form $\mathcal J$ from $\mathcal I$ by setting $B^{\mathcal J}=H_B^{\mathcal I}$ for every such $B$, leaving the domain, the role interpretations, and the concept names in $\Sigma$ unchanged.

If an $\mathcal{ALCI}$-concept $D$ contains none of the fresh symbols of the abstraction and $D'$ is obtained by replacing each concept name $B$ outside $\Sigma$ by $H_B$, then

$$
D^{\mathcal J}=(D')^{\mathcal I}.
$$

The source obtains this identity by induction on $D$.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [Abstractions and enriched abstractions of TBoxes](enriched-abstractions.md)

## Sources

- C. Lutz and F. Wolter, “The data complexity of description logic ontologies,” *Logical Methods in Computer Science* 13(4), Paper 7, 2017, doi:10.23638/LMCS-13(4:7)2017, [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), Section 6, p. 34, first direction in the proof of Lemma 6.7(1).
