# The padding code has effectively closed range

For a finite alphabet $\Sigma$ with at least two letters and three distinct fresh symbols $A,B,0$, let $h$ be the alternating padding code into $\Gamma^\omega$, where $\Gamma=\Sigma\cup\{A,B,0\}$. In the prefix topology, $h$ is a computable injection from $\Sigma^\omega$ onto an effectively closed subset of $\Gamma^\omega$: the complement of its range is a computably enumerable union of prefix cylinders.

## Proof idea

Finkel and Skrzypczak first observe that $h$ is continuous. Its range is closed because it is the continuous image of a compact space in the Cantor space $\Gamma^\omega$.

## Depends on

- [Alternating padding code for infinite words](alternating-padding-code.md)
- [Borel classes of infinite words](borel-classes-of-infinite-words.md)

## Proof depends on

- [The continuous image of a compact space is compact](../../../../Topology/compactness/compact-image.md)
- [A compact subset of a Hausdorff space is closed](../../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), §4, the coding before Lemma 4.2, the paragraph after Lemma 4.5 (closed range), and the proof of Theorem 5.4 (effectivity).
