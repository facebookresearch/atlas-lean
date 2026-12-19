# Low-occupancy box estimate for charged bosons

**Lemma (Conlon–Lieb–Yau, §II, paragraph following (2.19)).** Fix $C>0$ and $0<p<3/5$. For every integer $M\ge1$, let $(n_\sigma)_{\sigma\in\mathbb Z^3}$ be any family of nonnegative integers with $\sum_\sigma n_\sigma=M$, and let $(E_\sigma)_{\sigma\in\mathbb Z^3}$ be any family of real numbers satisfying $E_\sigma\ge-Cn_\sigma^{5/3}$. Then

$$
\sum_{\sigma:\,0<n_\sigma<M^p}E_\sigma\ge-CM^{1+2p/3}.
$$

For fixed $C$ and $p$, this lower bound limits the possible loss to $o(M^{7/5})$ as $M\to\infty$, uniformly over the two families.

**Proof.** For each occupancy in the sum, $n_\sigma^{5/3}=n_\sigma n_\sigma^{2/3}\le n_\sigma M^{2p/3}$. Summing these upper bounds on $n_\sigma^{5/3}$ and using $\sum_\sigma n_\sigma=M$ gives the claimed lower bound on the sum of the $E_\sigma$. The loss is of lower order because $1+2p/3<7/5$.

**Role in localization.** In (2.15), $n_\sigma$ counts particles in a localized box and $E_\sigma$ is the corresponding energy with Yukawa screening. The paragraph after (2.19) uses the coarser $-Cn_\sigma^{5/3}$ bound in sparsely occupied boxes, where the sharp estimate for boxes with many particles need not apply.

## Sources

- J. G. Conlon, E. H. Lieb, and H.-T. Yau, “The $N^{7/5}$ law for charged bosons,” *Communications in Mathematical Physics* 116 (1988), 417–448, §II, pp. 424–425, box energies in (2.15) and the small-occupancy estimate immediately after (2.19), [doi:10.1007/BF01229202](https://doi.org/10.1007/BF01229202).
