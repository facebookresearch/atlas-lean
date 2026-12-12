# Ashikhmin–Litsyn: linear programming upper bounds on the size of quantum codes

Ashikhmin and Litsyn turned the quantum MacWilliams identities into a linear-programming method for bounding the dimension of a quantum code from its length and distance, proved a polynomial certificate bound, and derived from it an asymptotic quantum Hamming bound valid also for degenerate codes, for relative distances up to about $0.34$.

**Theorem (Ashikhmin–Litsyn, 1999).** Let $Q \subseteq (\mathbb{C}^2)^{\otimes n}$ be a code of dimension $K \ge 1$ with orthogonal projector $P$. Let $\mathcal{E}_i$ be the set of the $3^i \binom{n}{i}$ Pauli products $\sigma_1 \otimes \cdots \otimes \sigma_n$, $\sigma_j \in \{I, X, Y, Z\}$, with exactly $i$ non-identity factors, and define the weight enumerators

$$
A_i = \frac{1}{K^2} \sum_{E \in \mathcal{E}_i} |\operatorname{Tr}(EP)|^2, \qquad B_i = \frac{1}{K} \sum_{E \in \mathcal{E}_i} \operatorname{Tr}(E P E^{\dagger} P), \qquad 0 \le i \le n .
$$

Let $w \ge 1$ be the minimum distance of $Q$, the largest integer such that every error of weight at most $w - 1$ is detectable, and let $P_i(x) = \sum_{j=0}^{i} (-1)^j 3^{i-j} \binom{x}{j}\binom{n - x}{i - j}$ be the quaternary Krawtchouk polynomials.

1. (Linear constraints for fixed $K$.) $A_0 = B_0 = 1$; $0 \le A_i \le B_i$ for all $i$; $A_i = B_i$ for $1 \le i \le w - 1$; $\sum_{j=0}^{n} B_j = 2^n K$; and $A_i = (2^n K)^{-1} \sum_{j=0}^{n} B_j P_i(j)$ for all $i$. For fixed $n$, $K$ and $w$ these are linear constraints on $(A_0, \dots, A_n, B_0, \dots, B_n)$, so a code can exist only if this linear program is feasible.
2. (Dual polynomial certificate.) Let $f(x) = \sum_{i=0}^{n} f_i P_i(x)$ be a real polynomial of degree at most $n$ with all $f_i \ge 0$, $f(x) > 0$ for the integers $0 \le x \le w - 1$, and $f(x) \le 0$ for the integers $w \le x \le n$. Then $2^n K \le \max_{0 \le j \le w-1} f(j)/f_j$, where a quotient with $f_j = 0$ is read as $+\infty$.
3. (Asymptotic Hamming bound.) Let $H(x) = -x\log_2 x - (1-x)\log_2(1-x)$ and $\xi(\tau) = \frac34 - \frac{\tau}{2} - \frac12\sqrt{3\tau(1-\tau)}$. For every sequence of codes with $n \to \infty$ and $w/n \to \delta$, where $0 < \delta < \xi(\delta/2)$ (a range of the form $0 < \delta < a$ with $a \approx 0.34$),

$$
\limsup_{n \to \infty} \frac{1}{n}\log_2 K \le 1 - \frac{\delta}{2}\log_2 3 - H\Bigl(\frac{\delta}{2}\Bigr).
$$

Part 3 holds for all codes, including degenerate ones, whereas the counting proof of the quantum Hamming bound needs nondegeneracy.

## Expansion

Part 1 collects the Shor–Laflamme and Rains facts: nonnegativity and $A_i \le B_i$, the characterization of the distance by $A_i = B_i$ for $i < w$, the trace identity $\sum_j B_j = 2^n K$, and the MacWilliams identity written in its inverse form with the linear coefficient $(2^n K)^{-1}$, which is linear once $K$ is fixed. Part 2 is LP duality made explicit: with $S = \sum_j B_j = 2^n K$, one has $S\sum_{i<w} f_i A_i \le S\sum_i f_i A_i = \sum_j f(j) B_j \le \sum_{j<w} f(j) B_j = \sum_{j<w} f(j) A_j$, using $f_i A_i \ge 0$, $f(j) \le 0$ for $j \ge w$, and $A_j = B_j$ for $j < w$; dividing by $\sum_{j<w} f_j A_j \ge f_0 A_0 = f_0$ and using the mediant inequality gives the bound. Choosing $f(x) = 4^{n-w+1}\binom{n-x}{n-w+1}/\binom{n}{w-1}$, whose coefficients are $f_x = \binom{n-x}{w-1}/\binom{n}{w-1}$, recovers $K \le 2^{n - 2w + 2}$ for $w \le (n+2)/2$, the quantum Singleton bound. Part 3 takes $f = P_e^2$ with $e = \lfloor (w-1)/2 \rfloor$, expands products of Krawtchouk polynomials (the source's Lemma 1), and uses the asymptotics of $P_e$ below its smallest root $r_e \sim \xi(e/n)\, n$ (equation (5) and Lemma 2); the source locates the maximum of the resulting exponent at the endpoint with a computer-algebra calculation, which a formalization must replace by a proof.

Key unstated prerequisites needed before this node is ready for formalization:

- The Shor–Laflamme enumerators, their nonnegativity, $A_i \le B_i$, and the characterization of the minimum distance by them.
- Quaternary Krawtchouk polynomials: orthogonality, the inversion formula and the product expansion.
- The asymptotics of $P_e(x)$ for $x$ below the smallest root, and the location of that root.
- A rigorous replacement for the numerical maximization in the asymptotic Hamming bound.

## Depends on

- [The quantum MacWilliams identity](quantum-macwilliams-identity.md)
- [The quantum Hamming bound](quantum-hamming-bound.md)

## Proof depends on

- [The quantum MacWilliams identity](quantum-macwilliams-identity.md)
- [The quantum Singleton bound](../distance-of-a-quantum-code/quantum-singleton-bound.md)

## Sources

- A. Ashikhmin and S. Litsyn, “Upper bounds on the size of quantum codes”, *IEEE Transactions on Information Theory* 45(4) (1999), 1206–1215, [doi:10.1109/18.761270](https://doi.org/10.1109/18.761270) (Section 2: the enumerator facts and Theorem 2; Section 4.1: Theorem 3 (Singleton-type bound); Section 4.2: Lemma 1, equation (5), Lemma 2 and Theorem 4 (Hamming-type bound for $\delta \le \xi_e$); numbering of the author version [arXiv:quant-ph/9709049](https://arxiv.org/abs/quant-ph/9709049)).
