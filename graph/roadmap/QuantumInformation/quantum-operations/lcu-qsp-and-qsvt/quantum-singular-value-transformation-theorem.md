# Quantum singular value transformation (QSVT) theorem

Given a block encoding $U$ of an arbitrary matrix $A = \sum_i \sigma_i |w_i\rangle\langle v_i|$ (scaled so $\|A\| \le 1$) and any QSP-achievable polynomial $P$ of degree $d$ and definite parity, an alternating phase-modulation sequence $U_\Phi$ using $d$ calls to $U$ and $U^\dagger$ yields a $(1, 0)$ block encoding of the singular value transform $P^{(\mathrm{SV})}(A)$.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space, let $\Pi, \tilde{\Pi}$ be orthogonal projectors on $\mathcal{H}$ (for a standard block encoding of $A$ with ancilla register $\mathcal{H}_a$, $\Pi = \tilde{\Pi} = |0\rangle\langle 0|_a \otimes I$), and let $U$ be a unitary on $\mathcal{H}$ with projected operator $A = \tilde{\Pi} U \Pi$ having singular value decomposition $A = \sum_{i=1}^{r} \sigma_i |w_i\rangle\langle v_i|$ ($\sigma_i \in [0, 1]$). For a polynomial $P \in \mathbb{C}[x]$ of degree $d \ge 1$ and definite parity $d \bmod 2$, define the *singular value transformation*:

- if $d$ is odd, $P^{(\mathrm{SV})}(A) = \sum_{i=1}^{r} P(\sigma_i)\, |w_i\rangle\langle v_i|$;
- if $d$ is even, $P^{(\mathrm{SV})}(A) = \sum_{i=1}^{r} P(\sigma_i)\, |v_i\rangle\langle v_i| + P(0)\,(\Pi - \sum_{i=1}^{r} |v_i\rangle\langle v_i|)$.

For $\Phi = (\phi_1, \dots, \phi_d) \in \mathbb{R}^d$, define the projector-controlled phase operators $\Pi_\phi = e^{i\phi(2\Pi - I)}$ and $\tilde{\Pi}_\phi = e^{i\phi(2\tilde{\Pi} - I)}$, and the alternating phase-modulation unitary

$$
U_\Phi = \begin{cases}
\tilde{\Pi}_{\phi_1} U \prod_{k=1}^{(d-1)/2} \bigl(\Pi_{\phi_{2k}} U^\dagger \tilde{\Pi}_{\phi_{2k+1}} U\bigr) & \text{if } d \text{ is odd}, \\
\prod_{k=1}^{d/2} \bigl(\Pi_{\phi_{2k-1}} U^\dagger \tilde{\Pi}_{\phi_{2k}} U\bigr) & \text{if } d \text{ is even}.
\end{cases}
$$

(Gilyén–Su–Low–Wiebe, Theorem 17) For every polynomial $P \in \mathbb{C}[x]$ of degree at most $d$ with parity $d \bmod 2$ satisfying the QSP conditions ($|P(x)|^2 + (1-x^2)|Q(x)|^2 = 1$ on $[-1, 1]$ for some $Q$ of degree $\le d-1$ and parity $(d-1)\bmod 2$), there exists $\Phi \in \mathbb{R}^d$ (derived directly from the QSP phases) such that

$$
P^{(\mathrm{SV})}(A) = \begin{cases}
\tilde{\Pi}\, U_\Phi\, \Pi & \text{if } d \text{ is odd}, \\
\Pi\, U_\Phi\, \Pi & \text{if } d \text{ is even}.
\end{cases}
$$

## Proof sketch

Jordan's lemma on the two pairs of projectors $(\Pi, U^\dagger \tilde{\Pi} U)$ and $(\tilde{\Pi}, U \Pi U^\dagger)$ decomposes $\mathcal{H}$ into orthogonal two-dimensional (and one-dimensional, for $\sigma_i \in \{0, 1\}$) invariant subspaces indexed by the singular vectors $(|v_i\rangle, |w_i\rangle)$ of $A = \tilde{\Pi} U \Pi$, on each of which $U$ acts as the $2 \times 2$ reflection-convention signal unitary with parameter $\sigma_i \in [0, 1]$ and $\Pi_\phi, \tilde{\Pi}_\phi$ act as $e^{i\phi Z}$. Applying the single-qubit QSP theorem simultaneously across all invariant subspaces yields $P(\sigma_i)$ in every block.

## Depends on

- [Block encoding](../../../ComputerScience/quantum-algorithms/factoring-and-order-finding-by-shors-algorithm/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)
- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)

## Proof depends on

- [Quantum signal processing (QSP) theorem](quantum-signal-processing-theorem.md)
- [Qubitization and invariant two-dimensional walk subspaces](qubitization-and-invariant-two-dimensional-subspaces.md)

## Sources

- A. Gilyén, Y. Su, G. H. Low and N. Wiebe, *Quantum singular value transformation and beyond: exponential improvements for quantum matrix arithmetics*, Proc. 51st ACM STOC (2019), 193–204 (full version arXiv:1806.01838v1, Definition 2 and Theorem 17). <https://doi.org/10.1145/3313276.3316366>
