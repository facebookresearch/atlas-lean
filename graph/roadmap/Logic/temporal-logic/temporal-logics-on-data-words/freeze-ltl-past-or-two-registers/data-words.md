# Data words

Let $\Sigma$ be a finite alphabet. A *data word* $\sigma$ over $\Sigma$ is a pair $(\mathrm{str}(\sigma), {\sim^\sigma})$ formed by a nonempty finite or infinite string $\mathrm{str}(\sigma)$ over $\Sigma$ and an equivalence relation $\sim^\sigma$ partitioning its positions.

Write $|\sigma|$ for the length of $\sigma$, so that $|\sigma| \in \mathbb N_{>0}$ when $\sigma$ is a *finite data word* (with position set $\{i \in \mathbb N : 0 \le i < |\sigma|\}$) and $|\sigma| = \omega$ when $\sigma$ is an *infinite data word* (with position set $\mathbb N$, written $\{i : 0 \le i < \omega\}$). For each position $0 \le i < |\sigma|$, write $\sigma(i) \in \Sigma$ for the letter of $\mathrm{str}(\sigma)$ at position $i$, and write $[i]_{\sim^\sigma}$ for the equivalence class of $i$ under $\sim^\sigma$. The equivalence classes of $\sim^\sigma$ are called *data*; when $\sigma$ is clear from context, $\sim^\sigma$ is abbreviated to $\sim$.

Equivalently, each position may be thought of as holding a letter from $\Sigma$ paired with a value drawn from an infinite domain on which only equality tests are available, with $i \sim^\sigma j$ recording that positions $i$ and $j$ hold the same value.

Degenerate cases: if $\Sigma = \emptyset$, there are no data words over $\Sigma$ (since $\mathrm{str}(\sigma)$ is required to be nonempty); a finite data word may have length $|\sigma| = 1$, in which case $\sim^\sigma$ is the unique equivalence relation on $\{0\}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Stéphane Demri and Ranko Lazić, "LTL with the freeze quantifier and register automata", *ACM Transactions on Computational Logic* 10(3), article 16, pp. 1–30, 2009, doi:10.1145/1507244.1507246 (not read; unverified); arXiv:cs/0610027v3 (<https://arxiv.org/abs/cs/0610027v3>, dated 3 April 2008, 29 pp., accepted April 2008): Section 1 (pp. 1–2) and Section 2.1 (p. 4).
