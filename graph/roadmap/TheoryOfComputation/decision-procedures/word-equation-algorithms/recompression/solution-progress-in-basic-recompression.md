# Proof obligation: progress along an accepting recompression run

This node concerns the solution-word estimate used in Jeż’s proof of Lemma 10. The target of that lemma is an accepting run with $O(\log N)$ phases, where $N$ is the length of a length-minimal nonerasing solution of the input equation.

An expansion must specify the solutions tracked through successive phases and justify the progress estimate for those choices. In Algorithm 7 the two pair-compression rounds partition the letters **present in the equation after block compression**. Account for this choice of alphabet when applying the three-letter-segment argument to the evaluated solution word. Counting letters written explicitly in the equation is a different estimate.

## Depends on

- [Recompression algorithm for word equations](recompression.md)
- [One phase of recompression](phase.md)
- [Length-minimal solution of a word equation](../minimal-solutions/length-minimal-solution.md)

## Proof depends on

- [Block compression after cutting variable boundaries](block-compression-after-cutting.md)
- [Pair compression for an alphabet partition](partition-pair-compression.md)

## Sources

- Artur Jeż, [“Recompression: A Simple and Powerful Technique for Word Equations”](https://doi.org/10.1145/2743014), *Journal of the ACM* 63(1), article 4 (2016). Numbering from [arXiv:1203.3705v3](https://arxiv.org/abs/1203.3705v3), §3, Algorithm 7, the first item of Claim 1 and its use in the proof of Lemma 10.
