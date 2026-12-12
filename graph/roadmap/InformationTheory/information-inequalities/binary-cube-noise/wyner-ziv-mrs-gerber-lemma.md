# Wyner–Ziv Mrs. Gerber's lemma

If a binary sequence of entropy at least n times v is sent through a binary symmetric channel, the output entropy is at least n times the binary entropy of p convolved with the inverse binary entropy of v.

**Theorem (Wyner–Ziv, 1973).** Let $h(u) = -u\log_2 u - (1-u)\log_2(1-u)$ for $u \in [0, 1]$, with $0 \log_2 0 = 0$, and let $h^{-1} : [0, 1] \to [0, \tfrac12]$ be the inverse of the restriction of $h$ to $[0, \tfrac12]$. Let $a \star b = a(1 - b) + b(1 - a)$ for $a, b \in [0, 1]$. Let $n \ge 1$, let $X^n$ be any random vector in $\{0,1\}^n$, and let $Y^n = X^n \oplus Z^n$ with $Z^n$ i.i.d. Bernoulli$(p)$, $0 \le p \le 1$, independent of $X^n$. Then

$$
\frac1n H(Y^n) \ge h\Bigl(p \star h^{-1}\bigl(\tfrac1n H(X^n)\bigr)\Bigr).
$$

The same holds conditionally: for any random variable $U$ on a finite set such that $Z^n$ is independent of $(U, X^n)$, $\frac1n H(Y^n \mid U) \ge h(p \star h^{-1}(\frac1n H(X^n \mid U)))$.

## Expansion

Let $\phi(v) = h(p \star h^{-1}(v))$ for $v \in [0, 1]$. The case $n = 1$ is the statement that $\phi(v)$ is the minimum of $H(Y)$ given $H(X) = v$, which follows from the explicit form of the binary output entropy. The key analytic facts are that $\phi$ is convex and nondecreasing on $[0, 1]$, so the scalar bound also holds conditionally by Jensen's inequality. For general $n$, by the chain rule $H(Y^n) = \sum_i H(Y_i \mid Y^{i-1})$. Since $Z_i$ is independent of $(X_i, Y^{i-1})$, the conditional scalar bound gives $H(Y_i \mid Y^{i-1}) \ge \phi(H(X_i \mid Y^{i-1}))$. Since $Y^{i-1}$ is a function of $(X^{i-1}, Z^{i-1})$ and $Z^{i-1}$ is independent of $(X^n, Z_i)$, conditioning gives $H(X_i \mid Y^{i-1}) \ge H(X_i \mid X^{i-1}, Y^{i-1}) = H(X_i \mid X^{i-1})$, and monotonicity of $\phi$ gives $H(Y_i \mid Y^{i-1}) \ge \phi(H(X_i \mid X^{i-1}))$. Summing and applying convexity of $\phi$ with $\sum_i H(X_i \mid X^{i-1}) = H(X^n)$ gives the claim.

Key unstated prerequisites needed before this node is ready for formalization:

- Binary entropy on $[0, 1]$, its inverse on $[0, \tfrac12]$, and binary convolution.
- Convexity and monotonicity of $v \mapsto h(p \star h^{-1}(v))$.
- The chain rule for entropy and conditioning reduces entropy.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Chain rule for mutual information](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- A. D. Wyner and J. Ziv, "A theorem on the entropy of certain binary sequences and applications: Part I", *IEEE Transactions on Information Theory* 19(6) (1973), 769–772, [doi:10.1109/TIT.1973.1055107](https://doi.org/10.1109/TIT.1973.1055107) (main theorem).
