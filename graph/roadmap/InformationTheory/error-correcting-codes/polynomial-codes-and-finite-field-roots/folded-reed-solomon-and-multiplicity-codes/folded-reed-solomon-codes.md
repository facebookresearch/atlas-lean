# Folded Reed-Solomon codes

Let $F$ be a field, let $\gamma \in F^{\times}$, let $\alpha_0, \dots, \alpha_{n-1} \in F^{\times}$, and let $s, k \in \mathbb{N}$. List the $ns$ points $\gamma^{j}\alpha_i$ ($0 \le i < n$, $0 \le j < s$) by block and then by position, the point $\gamma^{j}\alpha_i$ at position $si + j$. The *folded Reed-Solomon code* $\mathrm{FRS}^{(s)}_k(\gamma, \alpha)$ is the $F$-linear subspace of $(F^{s})^{n}$, the words of $n$ blocks of $s$ elements of $F$, obtained from the Reed-Solomon code of degree bound $k$ at these $ns$ points by cutting each of its words into $n$ consecutive blocks of $s$ entries. It consists of the words

$$
\Big( \big(f(\alpha_i), f(\gamma\alpha_i), \dots, f(\gamma^{s-1}\alpha_i)\big) \Big)_{i=0}^{n-1} \in (F^{s})^{n}
$$

for the polynomials $f \in F[x]$ of degree less than $k$.

## Remarks

In the sources the field is a finite field $\mathbb{F}_q$ and $\gamma$ generates $\mathbb{F}_q^{\times}$. Chen and Zhang (arXiv:2408.15925v3, Section 1) take any $\alpha_1, \dots, \alpha_n \in \mathbb{F}_q$ with $q > sn > k$ and define the code as above, of rate $R = k/(sn)$; their Definition 1.2 calls $(\alpha_1, \dots, \alpha_n)$ appropriate when the $sn$ points $\gamma^{j}\alpha_i$ are distinct. Guruswami and Rudra (arXiv:cs/0511072v2, Definition 2.1) take the block starts $\gamma^{sj}$, $0 \le j < n'/s$, where $n'$ is the largest multiple of $s$ at most $q - 1$, and polynomials of degree at most $k$. The definition above takes the block starts nonzero but asks for none of the other conditions: $F$ may be any field, $\gamma$ any nonzero element, and the points need not be distinct.

When the $ns$ points are distinct and $k \le ns$, the code has dimension $k$ over $F$, and so rate $k/(ns)$ in scalar symbols. The block starts $\alpha_i = \gamma^{si}$ give distinct points when $ns$ is at most the multiplicative order of $\gamma$, as when $\gamma$ generates $\mathbb{F}_q^{\times}$ and $ns \le q - 1$.

## Sources

- Venkatesan Guruswami, Atri Rudra, "Explicit codes achieving list decoding capacity: error-correction with optimal redundancy", IEEE Transactions on Information Theory 54(1) (2008), STOC (2006); arXiv:cs/0511072v2 (Definition 2.1).
- Yeyuan Chen, Zihan Zhang, "Explicit folded Reed-Solomon and multiplicity codes achieve relaxed generalized Singleton bounds", STOC (2025); arXiv:2408.15925v3 (Section 1 and Definition 1.2).
