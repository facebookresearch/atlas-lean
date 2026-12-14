# Kolmogorov–Levin symmetry of information

The complexity of a pair of strings equals the complexity of the first plus the conditional complexity of the second given the first, up to a logarithmic term for plain complexity and a constant for prefix-free complexity with the right condition.

**Theorem (Kolmogorov and Levin, 1970; Chaitin, 1975).** Fix a computable injective pairing $\langle \cdot, \cdot \rangle$ of binary strings and write numbers in binary. Let $C(y \mid z) = \min\{|p| : V(p, z) = y\}$ for a fixed universal (optimal) plain conditional machine $V$, and $C(y) = C(y \mid \text{empty string})$. Let $K(y \mid z) = \min\{|p| : U(p, z) = y\}$ for a fixed universal conditional prefix-free machine $U$ (for each $z$ the set of $p$ with $U(p, z)$ defined is prefix-free), and $K(y) = K(y \mid \text{empty string})$. Then there are constants $c_1, c_2$, depending only on $U$, $V$ and the pairing, such that for all strings $x, y$

$$
\bigl| C(\langle x, y\rangle) - C(x) - C(y \mid x) \bigr| \le c_1 \log_2\bigl(2 + C(\langle x, y \rangle)\bigr),
$$

$$
\bigl| K(\langle x, y \rangle) - K(x) - K\bigl(y \mid \langle x, K(x) \rangle\bigr) \bigr| \le c_2 .
$$

The argument $2 + C(\langle x, y\rangle)$ keeps the logarithm defined and positive for all inputs, including pairs whose plain complexity is $0$ or $1$.

## Expansion

*Plain complexity.* Upper bound: from a shortest program $p$ for $x$ and a shortest conditional program $q$ for $y$ given $x$, the string consisting of a self-delimiting code of $|p|$ (of length $2\log_2(2 + |p|) + O(1)$), then $p$, then $q$, describes $\langle x, y\rangle$; since $C(x) \le C(\langle x, y\rangle) + O(1)$, the overhead is $O(\log(2 + C(\langle x, y\rangle)))$. Lower bound: let $k = C(\langle x, y \rangle)$ and $S_{x'} = \{y' : C(\langle x', y' \rangle) \le k\}$, enumerable uniformly from $(x', k)$; $y \in S_x$. Choose $j$ with $2^{j} \le |S_x| \lt 2^{j+1}$. Given $x$, the string $y$ is determined by $k$, $j$ and its position in the enumeration of $S_x$, so $C(y \mid x) \le j + O(\log(2 + k))$. The set of $x'$ with $|S_{x'}| \ge 2^{j}$ is enumerable from $(k, j)$ and has fewer than $2^{k+1-j}$ elements, because there are fewer than $2^{k+1}$ pairs of complexity at most $k$; so $C(x) \le k - j + O(\log(2 + k))$. Adding the two bounds gives $C(x) + C(y \mid x) \le k + O(\log(2 + k))$.

*Prefix-free complexity, upper bound.* A prefix-free machine reads its input until it has found the unique prefix $p$ on which $U(\cdot, \text{empty string})$ halts (the domain is prefix-free), computes $x = U(p)$, and then runs $U(\cdot, \langle x, |p| \rangle)$ on the rest of the input. Applied to a shortest program $p$ for $x$, so that $|p| = K(x)$, followed by a shortest program for $y$ given $\langle x, K(x)\rangle$, this gives $K(\langle x, y\rangle) \le K(x) + K(y \mid \langle x, K(x)\rangle) + O(1)$.

*Prefix-free complexity, lower bound.* The function $P(x) = \sum_y 2^{-K(\langle x, y\rangle)}$ is a lower semicomputable discrete semimeasure, since $\sum_x P(x) \le \sum_z 2^{-K(z)} \le 1$ by Kraft's inequality. By Levin's coding theorem there is a constant $c$ with $P(x) \le 2^{c - K(x)}$ for all $x$. Now fix a condition $z = \langle x, \ell \rangle$ with $\ell$ a number. Enumerating approximations $K_s(\langle x, y\rangle) \downarrow K(\langle x, y\rangle)$, issue for each $y$ and each new value the request $\bigl(\max(0, K_s(\langle x, y\rangle) - \ell + c + 1),\ y\bigr)$, but accept a request only if the total weight $\sum 2^{-d}$ of accepted requests for this $z$ stays at most $1$. This is uniform in $z$, and the decoder is given only $z$, never the value $K(\langle x, y \rangle)$. For the correct budget $\ell = K(x)$ the requests for each $y$ have total weight at most $2 \cdot 2^{-(K(\langle x, y\rangle) - K(x) + c + 1)}$, so all requests together weigh at most $2^{K(x) - c}\, P(x) \le 1$ and none is rejected. The conditional Kraft–Chaitin theorem (uniform in the condition) yields a conditional prefix-free machine, hence $K(y \mid \langle x, K(x)\rangle) \le K(\langle x, y \rangle) - K(x) + O(1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Plain, conditional plain, prefix-free and conditional prefix-free complexity, with the invariance theorem for each, and $C(x) \le C(\langle x, y\rangle) + O(1)$.
- Counting: fewer than $2^{k+1}$ strings have plain complexity at most $k$; self-delimiting codes of numbers of length $2\log_2(2+n) + O(1)$.
- Levin's coding theorem in the form $\sum_y 2^{-K(\langle x, y\rangle)} \le 2^{c - K(x)}$, obtained from the maximality of $2^{-K}$ among lower semicomputable discrete semimeasures.
- Conditional Kraft–Chaitin theorem: uniformly in a condition $z$, a c.e. request set of total weight at most $1$ is realized by a prefix-free machine with condition $z$.

## Depends on

- [Kolmogorov complexity](../k.md)
- [Optimality (the invariance theorem)](../exists-k-le-of-partrec.md)
- [Pair description](../pair-describe.md)

## Proof depends on

- [Kolmogorov complexity](../k.md)
- [Optimality (the invariance theorem)](../exists-k-le-of-partrec.md)
- [Pair description](../pair-describe.md)
- [Levin's coding theorem](levin-coding-theorem.md)
- [Kraft–Chaitin bounded request theorem](kraft-chaitin-machine-existence.md)

## Sources

- A. K. Zvonkin and L. A. Levin, "The complexity of finite objects and the development of the concepts of information and randomness by means of the theory of algorithms", *Russian Mathematical Surveys* 25(6) (1970), 83–124, [https://doi.org/10.1070/RM1970v025n06ABEH001269](https://doi.org/10.1070/RM1970v025n06ABEH001269) (symmetry of information for plain complexity).
- G. J. Chaitin, "A theory of program size formally identical to information theory", *Journal of the ACM* 22 (1975), 329–340, [https://doi.org/10.1145/321892.321894](https://doi.org/10.1145/321892.321894) (the exact prefix-free version).
