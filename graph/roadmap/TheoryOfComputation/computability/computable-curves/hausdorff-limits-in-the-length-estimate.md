# Hausdorff limits in the shrinking-neighborhood length estimate

This node collects the compactness, connectedness and length estimates used in the proof of Lemma 4.8 of Gu, Lutz and Mayordomo. Here convergence of compact sets means convergence in Hausdorff distance.

## Expansion

- For a compact metric space $X$, its space of nonempty compact subsets, with the Hausdorff metric, is compact (Theorem 4.2). The proof of Lemma 4.8 uses this to obtain a cluster point of approximating curves.
- If a convergent sequence of compact sets in a compact metric space is eventually connected, its limit is connected (Lemma 4.7). Separate this fact from the use of Lemmas 4.5–4.6 to identify the cluster set within the given curve.
- If simple rectifiable curves $\Gamma_j$ converge in Hausdorff distance to a simple rectifiable curve $\Gamma$, then $\mathcal H^1(\Gamma)\le\liminf_{j\to\infty}\mathcal H^1(\Gamma_j)$ (Theorem 4.3). The proof of Lemma 4.8 uses this lower semicontinuity of length and its neighborhood form, Theorem 4.4.

## Depends on

- [Intrinsic length of a simple curve](intrinsic-length-of-a-simple-curve.md)

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [§4, Theorems 4.2–4.4, Lemmas 4.5–4.7, and the proof of Lemma 4.8](https://arxiv.org/abs/0802.4312v2).
