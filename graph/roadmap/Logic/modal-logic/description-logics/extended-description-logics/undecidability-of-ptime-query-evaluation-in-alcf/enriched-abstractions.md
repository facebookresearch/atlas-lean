# Abstractions and enriched abstractions of TBoxes

Let $\mathcal T$ be an [$\mathcal{ALCI}$-TBox or an $\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ a [signature](aboxes-under-the-standard-name-assumption.md) that contains every role name of $\mathcal T$. For each concept name $B \notin \Sigma$, fix a concept name $Z_B$ and role names $r_B$ and $s_B$ that do not occur in $\mathcal T$, distinct for distinct $B$ and distinct from each other.

- The *abstraction* of $B$ is the $\mathcal{ALC}$-concept $H_B = \forall r_B.\exists s_B.\neg Z_B$.
- The $\Sigma$-*abstraction* $C'$ of a concept $C$ results from $C$ when each concept name $B \notin \Sigma$ in it is replaced with $H_B$.
- The $\Sigma$-*abstraction* $\mathcal T'$ of $\mathcal T$ results from $\mathcal T$ when each concept in it is replaced with its $\Sigma$-abstraction; functionality assertions, which contain no concept, are kept as they are.

The auxiliary TBox of $\mathcal T$ and $\Sigma$ is

$$\mathcal T^{\exists} = \{\top \sqsubseteq \exists r_B.\top,\ \top \sqsubseteq \exists s_B.Z_B \mid B \in \mathsf{sig}(\mathcal T) \setminus \Sigma \text{ a concept name}\},$$

and $\mathcal T' \cup \mathcal T^{\exists}$ is the *enriched* $\Sigma$-*abstraction* of $\mathcal T$ and $\Sigma$.

## Remarks

The source's claims beyond the statement above. The enriched abstraction serves to hide the concept names outside $\Sigma$, and the source's example after the definition shows that $\mathcal T^{\exists}$ cannot be dropped: without it, disjunctions of $\mathcal T$ over concept names from $\Sigma$ may still give rise to disjunctions in the $\Sigma$-abstraction (p. 33). The source indexes $\mathcal T^{\exists}$ by $B \in \Sigma$, concept names for which $r_B$, $s_B$ and $Z_B$ are not introduced; the page takes the concept names of $\mathcal T$ outside $\Sigma$, which keeps $\mathcal T^{\exists}$ finite, and reads the requirement that the new symbols be fresh as not occurring in $\mathcal T$ and pairwise distinct. The source introduces the construction for $\mathcal{ALCI}$-TBoxes and applies it to the $\mathcal{ALCF}$-TBoxes of its Section 7 (pp. 39 and 42); the page states it for both and keeps functionality assertions unchanged.

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 6, p. 33 (abstractions, $\mathcal T^{\exists}$ and enriched abstractions), and Section 7, pp. 39 and 42 (their use for $\mathcal{ALCF}$-TBoxes).
