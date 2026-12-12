# Pre-images of partial functions distribute over intersections of regular languages

For a partial string function the pre-image of an intersection of two regular languages is the intersection of their pre-images.

Let $\Sigma$ be a finite alphabet, $r \ge 1$ and $f : (\Sigma^*)^r \to \Sigma^*$ a partial function, with graph $R_f = \{(\vec u, f(\vec u)) : \vec u \in \operatorname{dom} f\} \subseteq (\Sigma^*)^r \times \Sigma^*$. As in [backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md), the pre-image of $L \subseteq \Sigma^*$ is $\mathrm{Pre}_{R_f}(L) = \{\vec u : \exists w \in L,\ (\vec u, w) \in R_f\}$. For all regular languages $L_1, L_2 \subseteq \Sigma^*$,

$$
\mathrm{Pre}_{R_f}(L_1 \cap L_2) = \mathrm{Pre}_{R_f}(L_1) \cap \mathrm{Pre}_{R_f}(L_2).
$$

## Remarks

The source's claims beyond the statement above. "This equality does not hold in general if f is not functional" (Section 5.1, after Fact 1, with Example 5.2).

## Depends on

- [Backward propagation decides path feasibility](backward-propagation-decides-path-feasibility.md)

## Proof depends on

None.

## Sources

- T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, "Decision procedures for path feasibility of string-manipulating programs with complex operations", Proceedings of the ACM on Programming Languages 3 (POPL), Article 49, 2019, doi:[10.1145/3290362](https://doi.org/10.1145/3290362); full version arXiv:1811.03167v1, <https://arxiv.org/abs/1811.03167v1>: Section 5.1, Fact 1 with the argument after it, and Example 5.2.
