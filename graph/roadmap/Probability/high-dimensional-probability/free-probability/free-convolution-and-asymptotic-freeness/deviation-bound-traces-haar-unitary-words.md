# Deviation bound for normalized traces of words in Haar unitaries and constant matrices

Assume each deterministic matrix sequence is uniformly bounded in operator norm. The normalized trace of a word in constant matrices and independent Haar-distributed unitary matrices is at distance at least $\varepsilon$ from its limit with probability $O(d^{-2})$.

Let $k \ge 1$. For each $d \ge 1$, let $U_1, \dots, U_k$ be independent random matrices, each distributed according to the normalized [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md) of the unitary group $U(d)$, and let $(W_i)_{i \in I}$ be a family of constant $d \times d$ complex matrices admitting a joint limit distribution under $\operatorname{tr}_d = d^{-1} \operatorname{Tr}$ as $d \to \infty$. For each $i$, assume the operator norm of $W_i$ is bounded uniformly in $d$. Let $(w_i)_{i \in I}, u_1, \dots, u_k$ be noncommutative random variables, in a noncommutative probability space with functional $\varphi$, whose joint law is the limit of the joint law of $((W_i)_{i \in I}, U_1, U_1^*, \dots, U_k, U_k^*)$ under $\mathbb{E} \circ \operatorname{tr}_d$, given by [asymptotic freeness in expectation](asymptotic-freeness-in-expectation-haar-unitary.md). Let $n \ge 1$, let $W_1', \dots, W_n'$ be members of the family $(W_i)$ with limits $w_1', \dots, w_n'$, let $j_1, \dots, j_n \in \{1, \dots, k\}$ and $\epsilon_1, \dots, \epsilon_n \in \{1, -1\}$, where $U^{-1} = U^*$ and $u^{-1} = u^*$. Then for every $\varepsilon > 0$,

$$
\mathbb{P}\Bigl(\bigl|\operatorname{tr}_d\bigl(W_1' U_{j_1}^{\epsilon_1} \cdots W_n' U_{j_n}^{\epsilon_n}\bigr) - \varphi\bigl(w_1' u_{j_1}^{\epsilon_1} \cdots w_n' u_{j_n}^{\epsilon_n}\bigr)\bigr| \ge \varepsilon\Bigr) = O(d^{-2}) \quad \text{as } d \to \infty.
$$

In particular $\operatorname{tr}_d(W_1' U_{j_1}^{\epsilon_1} \cdots W_n' U_{j_n}^{\epsilon_n})$ converges in probability to $\varphi(w_1' u_{j_1}^{\epsilon_1} \cdots w_n' u_{j_n}^{\epsilon_n})$.

## Depends on

- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Asymptotic freeness in expectation of Haar-distributed unitary and deterministic matrices](asymptotic-freeness-in-expectation-haar-unitary.md)

## Proof depends on

- [Weingarten formula for Haar-distributed unitary matrices](weingarten-formula-haar-unitary.md)
- [Leading asymptotics of the unitary Weingarten function](unitary-weingarten-function-asymptotics.md)
- [Asymptotic freeness in expectation of Haar-distributed unitary and deterministic matrices](asymptotic-freeness-in-expectation-haar-unitary.md)

## Sources

- B. Collins, *Moments and cumulants of polynomial random variables on unitary groups, the Itzykson–Zuber integral, and free probability*, Int. Math. Res. Not. (2003), 953–982, [DOI](https://doi.org/10.1155/S107379280320917X), read in arXiv:math-ph/0205010v2, §3.2, Theorem 3.5 and formula (3.3), p. 21, in the setting of Theorem 3.1, with its normalized trace written $\langle \cdot \rangle$; the proof uses Proposition 3.6 and Corollary 3.7, p. 22.
