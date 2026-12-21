# Selecting from the golden-ratio weighted uncovered set gives distortion $2 + \sqrt 5$

Let $V$ be a finite set of $n$ voters and $C$ a finite nonempty set of candidates. A ranking profile
$\sigma$ gives each voter $v$ a strict total ranking $\succ_v$ of $C$, and $|ab|$ is the number of
voters $v$ with $a \succ_v b$. For a real number $\lambda$, the $\lambda$-weighted uncovered set
$W_\lambda(\sigma)$ consists of the candidates $a$ such that for every candidate $b \ne a$, either
$|ab| \ge (1 - \lambda) n$, or some candidate $c \notin \{a, b\}$ has $|ac| \ge (1 - \lambda) n$ and
$|cb| \ge \lambda n$. A pseudometric $d$ on the voters and the candidates is consistent with
$\sigma$ if $d(v, a) < d(v, b)$ implies $a \succ_v b$. The social cost of a candidate $c$ is
$\mathrm{SC}(c) = \sum_{v \in V} d(v, c)$. A voting rule $f$ picks a candidate $f(\sigma)$ for every
profile $\sigma$, and its metric distortion is the supremum, over all profiles $\sigma$ and all
pseudometrics $d$ consistent with $\sigma$, of
$\mathrm{SC}(f(\sigma)) / \min_{c \in C} \mathrm{SC}(c)$ in $[0, \infty]$, with $0/0 = 1$ and
$x/0 = \infty$ for $x > 0$. Let $\varphi = (\sqrt 5 - 1)/2$. Then:

1. $W_\lambda(\sigma)$ is nonempty for every profile $\sigma$ and every $\lambda \in [1/2, 1]$;
2. every rule $f$ with $f(\sigma) \in W_\varphi(\sigma)$ for every profile $\sigma$ has metric
   distortion at most $2 + \sqrt 5$;
3. such a rule exists, and $2 + \sqrt 5 < 5$;
4. the bound is tight for this family of rules: for every $\lambda \in [1/2, 1]$ and every real
   number $r < 2 + \sqrt 5$, there are a finite set of voters and a rule $f$ on three candidates
   with $f(\sigma) \in W_\lambda(\sigma)$ for every profile $\sigma$ and with metric distortion
   above $r$.

## Sources

- derived here, for Lemma 3.2 (p. 6), Theorem 3.4 (p. 6) and Theorem 3.10 (p. 9) of K. Munagala and K. Wang, *Improved metric distortion for deterministic social choice rules*, EC 2019, arXiv:1905.01401v1 (the version read), with the weighted uncovered set of Definition 3.1 (p. 5), which are stated there for metrics, for the rule WeightedUncovered that picks the alphabetically smallest candidate of $W_\varphi$ (Definition 3.3, p. 6), and, in Theorem 3.10, for the alphabetically smallest candidate of the $\lambda$-weighted uncovered set at every $\lambda \in [0, 1]$, which for $\lambda < 1/2$ is that of its Definition 3.9 (p. 9).
