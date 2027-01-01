# Switching lemma for small restrictions, normal form

Under a stretched-exponential upper bound on the failure probability of satisfying $k$-DNFs of given covering number, every $k$-DNF has representation height at most $2s$ after a random restriction except with stretched-exponential failure probability.

Terms, DNFs, consistent terms, variables of a DNF, $k$-DNFs, restrictions $G\upharpoonright_{\rho}$, covering number $c(G)$, strong representation, representation height $h(F\upharpoonright_{\rho})$, and discrete outer-measure probabilities follow the conventions on [Switching lemma for small restrictions](small-restriction-switching-lemma.md): a term is a finite set of literals in $\mathbb{N} \times \{0, 1\}$, a DNF is a finite set of terms with constant $1 = \{\emptyset\}$, consistent terms contain no literal together with its negation, and the infimum of the empty set of natural numbers is $0$ (so $c(G) = 0$ if $\emptyset \in G$). Real powers $a^x$ with $a \ge 0$ and $x \in \mathbb{R}$ take $0^x = 0$ for $x \ne 0$.

**Normal form.** Let $V \subseteq \mathbb{N}$ be a finite set of variables, let $k, s, d$ be positive natural numbers, and let $\gamma, \delta \in (0, 1]$ be real numbers. Let $\mathcal{D}$ be a discrete probability distribution (probability mass function) on $\mathbb{N} \to \{0, 1, \ast\}$ such that for every $k$-DNF $G$ with variables in $V$ and consistent terms,

$$
\Pr_{\rho \sim \mathcal{D}}\bigl[G\upharpoonright_{\rho} \ne \{\emptyset\}\bigr] \le d\, 2^{-\delta\, c(G)^{\gamma}} .
$$

Then for every $k$-DNF $F$ with variables in $V$ and consistent terms,

$$
\Pr_{\rho \sim \mathcal{D}}\bigl[h(F\upharpoonright_{\rho}) > 2s\bigr] \le d\, k\, 2^{-\delta' s^{\gamma'}}, \qquad \delta' = 2(\delta / 4)^k, \quad \gamma' = \gamma^k .
$$

## Remarks

The source's claims beyond the statement above.

- The source states Corollary 3.4 for all $k$-DNFs $G$ and $F$ with no fixed variable set, under the convention that a set of literals containing a variable and its negation stands for the constant $0$ (Section 2, p. 3; Corollary 3.4, p. 6); the statement above restricts both the hypothesis and the conclusion to $k$-DNFs with consistent terms and variables in $V$.

## Expansion

Apply the [switching lemma](small-restriction-switching-lemma.md) with $s_i = (\delta/4)^i s^{\gamma^i}$ for $0 \le i < k$ and $p_i = d\,2^{-4 s_i}$ for $1 \le i \le k$, where $s_k$ is given by the same formula. If $c(G) > s_{i-1}$, then $\delta\,c(G)^{\gamma} \ge \delta\,s_{i-1}^{\gamma} \ge 4 s_i$, so the hypothesis of the lemma holds. Since $s_{j+1} \le s_j/4$, the heights add up to at most $2s$, and each of the $k$ summands is at most $d\,2^{-2 s_k}$, where $2 s_k = \delta' s^{\gamma'}$.

## Sources

- Nathan Segerlind, Sam Buss, and Russell Impagliazzo, [*A Switching Lemma for Small Restrictions and Lower Bounds for $k$-DNF Resolution*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf) (authors' copy posted on Sam Buss's web page: Section 2, pp. 3-4; Definitions 3.1 and 3.2, p. 5; Corollary 3.4, p. 6); published in *SIAM Journal on Computing* 33(5) (2004), 1171-1200, doi:10.1137/S0097539703428555 (not read; unverified).
