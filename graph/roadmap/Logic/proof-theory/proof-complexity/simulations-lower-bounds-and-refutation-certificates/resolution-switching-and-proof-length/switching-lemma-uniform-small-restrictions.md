# Switching lemma for uniform small restrictions

Under the uniform random restriction $\mathcal{D}_p$ on $n$ variables with $p \in [0, 1]$ and $p \ge n^{-1/(2k^2)}$, every $k$-DNF on those variables with consistent terms has representation height at most $w$ after restriction except with probability at most $k\, 2^{-\gamma w n^{-1/2}}$, for every $k \ge 1$, every $w > 0$, and a constant $\gamma > 0$ depending only on $k$.

Terms, DNFs, consistent terms, variables of a DNF, $k$-DNFs, restrictions $F\upharpoonright_{\rho}$, strong representation, representation height $h(F\upharpoonright_{\rho})$, and discrete outer-measure probabilities follow the conventions on [Switching lemma for small restrictions](small-restriction-switching-lemma.md): a term is a finite set of literals in $\mathbb{N} \times \{0, 1\}$, a DNF is a finite set of terms with constant $1 = \{\emptyset\}$, consistent terms contain no literal together with its negation, and the infimum of the empty set of natural numbers is $0$. Real powers $a^x$ with $a \ge 0$ and $x \in \mathbb{R}$ take $0^x = 0$ for $x \ne 0$, so for $n = 0$ both $n^{-1/(2k^2)}$ and $n^{-1/2}$ equal $0$.

For $n \in \mathbb{N}$ and $p \in [0, 1]$, let $\mathcal{D}_p$ be the discrete probability distribution (probability mass function) on $\mathbb{N} \to \{0, 1, \ast\}$ that independently assigns each variable $x \in \{0, \dots, n - 1\}$ the value $\ast$ with probability $1 - p$ and each of $0$ and $1$ with probability $p / 2$, and leaves every variable $x \ge n$ unset ($\ast$).

**Uniform small restrictions.** For every natural number $k \ge 1$, there exists a real number $\gamma > 0$ (depending only on $k$) such that for every natural number $n \in \mathbb{N}$, every $k$-DNF $F$ with variables in $\{0, \dots, n - 1\}$ and consistent terms, every real number $w > 0$, and every real number $p \in [0, 1]$ with $p \ge n^{-1/(2k^2)}$,

$$
\Pr_{\rho \sim \mathcal{D}_p}\bigl[h(F\upharpoonright_{\rho}) > w\bigr] \le k\, 2^{-\gamma w n^{-1/2}} .
$$

## Remarks

The source's claims beyond the statement above.

- Definition 3.5 of the source fixes the $n$-variable universe with $n > 0$ (Section 3.1, p. 7); the statement above additionally includes $n = 0$ (under the convention $0^x = 0$ for $x \ne 0$).
- The source allows terms containing both a variable and its negation under the convention that such a term stands for the constant $0$ (Section 2, p. 3; Corollary 3.7, p. 7); the statement above restricts to $k$-DNFs with consistent terms.
- The source's proof of Corollary 3.7 takes $\gamma = (\log_2 e)^k / (4^k k^k 2^{k^2})$ (Section 3.1, p. 7).

## Expansion

Let $G$ be an $i$-DNF with $1 \le i \le k$, consistent terms, variables below $n$ and covering number $c$. If $\emptyset \in G$, then $G\upharpoonright_{\rho} = \{\emptyset\}$ for every $\rho$ and the probability below is $0$. Otherwise $G$ has at least $c/i$ terms with pairwise disjoint variables, because the variables of a maximal family of such terms form a cover. Under $\mathcal{D}_p$ these terms are satisfied independently, each with probability at least $(p/2)^i$. Hence

$$
\Pr_{\rho \sim \mathcal{D}_p}\bigl[G\upharpoonright_{\rho} \ne \{\emptyset\}\bigr] \le e^{-c\,p^i/(i 2^i)} ,
$$

and the statement follows from the [switching lemma](small-restriction-switching-lemma.md) with thresholds chosen for this bound.

## Sources

- Nathan Segerlind, Sam Buss, and Russell Impagliazzo, [*A Switching Lemma for Small Restrictions and Lower Bounds for $k$-DNF Resolution*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/resK/resKSIAM.pdf) (authors' copy posted on Sam Buss's web page: Section 2, pp. 3-4; Definitions 3.1 and 3.2, p. 5; Section 3.1, Definition 3.5, and Corollary 3.7, p. 7); published in *SIAM Journal on Computing* 33(5) (2004), 1171-1200, doi:10.1137/S0097539703428555 (not read; unverified).
