# Abstractions and enriched abstractions of TBoxes

Let $\mathcal T$ be an [$\mathcal{ALCI}$-TBox or an $\mathcal{ALCF}$-TBox](tboxes-of-alc-alci-alcf-and-alcfi.md) and $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ a [signature](aboxes-under-the-standard-name-assumption.md) that contains every role name of $\mathcal T$. For each concept name $B \notin \Sigma$, fix a concept name $Z_B$ and role names $r_B$ and $s_B$ that do not occur in $\mathcal T$, distinct for distinct $B$ and distinct from each other.

- The *abstraction* of $B$ is the $\mathcal{ALC}$-concept $H_B = \forall r_B.\exists s_B.\neg Z_B$.
- The $\Sigma$-*abstraction* $C'$ of a concept $C$ is obtained from $C$ by replacing every concept name $B \notin \Sigma$ with $H_B$.
- The $\Sigma$-*abstraction* $\mathcal T'$ of $\mathcal T$ is obtained from $\mathcal T$ by replacing every concept in $\mathcal T$ with its $\Sigma$-abstraction; functionality assertions, which contain no concept, are kept as they are.

The auxiliary TBox of $\mathcal T$ and $\Sigma$ is

$$\mathcal T^{\exists} = \{\top \sqsubseteq \exists r_B.\top,\ \top \sqsubseteq \exists s_B.Z_B \mid B \in \mathsf{sig}(\mathcal T) \setminus \Sigma \text{ a concept name}\},$$

and $\mathcal T' \cup \mathcal T^{\exists}$ is the *enriched* $\Sigma$-*abstraction* of $\mathcal T$ and $\Sigma$.

## Remarks

The source states: "Let $\mathcal T$ be an $\mathcal{ALCI}$-TBox and $\Sigma \subseteq \mathsf{sig}(\mathcal T)$ a signature that contains all role names in $\mathcal T$. Our aim is to hide all concept names that are not in $\Sigma$. For $B \in \mathsf{N_C} \setminus \Sigma$, let $Z_B$ be a fresh concept name and let $r_B$ and $s_B$ be fresh role names. The abstraction of $B$ is the $\mathcal{ALC}$-concept $H_B := \forall r_B.\exists s_B.\neg Z_B$. The $\Sigma$-abstraction $C'$ of a (potentially compound) concept $C$ is obtained from $C$ by replacing every $B \in \mathsf{N_C} \setminus \Sigma$ with $H_B$. The $\Sigma$-abstraction of a TBox $\mathcal T$ is obtained from $\mathcal T$ by replacing all concepts in $\mathcal T$ with their $\Sigma$-abstractions. We associate with $\mathcal T$ and $\Sigma$ an auxiliary TBox $\mathcal T^{\exists} = \{\top \sqsubseteq \exists r_B.\top, \top \sqsubseteq \exists s_B.Z_B \mid B \in \Sigma\}$. Finally, $\mathcal T' \cup \mathcal T^{\exists}$ is called the enriched $\Sigma$-abstraction of $\mathcal T$ and $\Sigma$." (p. 33). The printed index set "$B \in \Sigma$" of $\mathcal T^{\exists}$ names concept names for which $r_B$, $s_B$ and $Z_B$ are not introduced; the page takes the concept names of $\mathcal T$ outside $\Sigma$, which keeps $\mathcal T^{\exists}$ finite, and reads "fresh" as not occurring in $\mathcal T$ and pairwise distinct. The source introduces the construction for $\mathcal{ALCI}$-TBoxes and applies it to the $\mathcal{ALCF}$-TBoxes of its Section 7 ("let $\mathcal T' \cup \mathcal T^{\exists}$ be the enriched $\Sigma$-abstraction of $\mathcal T$", pp. 39 and 42); the page states it for both and keeps functionality assertions unchanged.

The source's claims beyond the statement above. "To hide the concept names that are not in $\Sigma$, we can replace a TBox $\mathcal T$ with its enriched abstraction. The following example shows that the TBox $\mathcal T^{\exists}$ is crucial for this: without $\mathcal T^{\exists}$, disjunctions in $\mathcal T$ over concept names from $\Sigma$ can still induce disjunctions in the $\Sigma$-abstraction." (p. 33).

## Depends on

- [TBoxes of ALC, ALCI, ALCF and ALCFI](tboxes-of-alc-alci-alcf-and-alcfi.md)
- [ABoxes and their models under the standard name assumption](aboxes-under-the-standard-name-assumption.md)

## Sources

- C. Lutz and F. Wolter, "The data complexity of description logic ontologies", *Logical Methods in Computer Science* 13(4), Paper 7, pp. 1–46, 2017, doi:10.23638/LMCS-13(4:7)2017; read as [arXiv:1611.02453v3](https://arxiv.org/abs/1611.02453v3), the journal's typeset article with its page numbers: Section 6, p. 33 (abstractions, $\mathcal T^{\exists}$ and enriched abstractions), and Section 7, pp. 39 and 42 (their use for $\mathcal{ALCF}$-TBoxes).
