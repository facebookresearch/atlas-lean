# The sorted-prefix rejection set controls the false discovery rate

Let $\mu$ be a
probability measure on a space of outcomes $\omega$, let the data $Z$ be a measurable map from the
outcomes to a measurable space, whose points we write $z$, and let
$H_0(\omega) \subseteq \{1, \dots, L\}$ be the set of true null hypotheses among $L$ hypotheses
$H_1, \dots, H_L$, with every event $\{j \in H_0\}$ measurable. Let the local indices of
significance $\mathrm{LIS}(z) = (\mathrm{LIS}_1(z), \dots, \mathrm{LIS}_L(z)) \in \mathbb R^L$
depend measurably on $z$, with $\mathrm{LIS}_j(Z)$ a version of the conditional probability
$\mu(j \in H_0 \mid Z)$ for every $j$. For a level $\alpha \ge 0$, let $R(\omega)$ be the
sorted-prefix rejection set of $\mathrm{LIS}(Z(\omega))$: rank the indices increasingly,
$\mathrm{LIS}_{(1)} \le \dots \le \mathrm{LIS}_{(L)}$, tied values in increasing order of their
index, with hypotheses $H_{(1)}, \dots, H_{(L)}$, and reject $H_{(1)}, \dots, H_{(l)}$, where $l$ is
the largest $i$ with $1 \le i \le L$ and $\frac1i \sum_{k=1}^{i} \mathrm{LIS}_{(k)} \le \alpha$, or
nothing when there is no such $i$. Then the false discovery rate is at most $\alpha$:
$\mathbb E_\mu\big[|R \cap H_0| / \max(|R|, 1)\big] \le \alpha$, where $\mathbb E_\mu$ is the
expectation under $\mu$ and $|\cdot|$ counts elements.

## Sources

- J. Xiao, W. Zhu and J. Guo, *BMC Bioinformatics* 14 (2013), 282, Methods, Theorem 1, which states that the pooled procedure controls the global FDR at level $\alpha$ for its multi-region hidden Markov model with known change points and numbers of components, and Additional file 1, the proof of the validity part of Theorem 1, which conditions on all z-values. Here the law of the hypotheses and the data is any law. Not stated here: the procedure applied to the indices of significance of each region given only the z-values of that region, as in the source's Step 1.
