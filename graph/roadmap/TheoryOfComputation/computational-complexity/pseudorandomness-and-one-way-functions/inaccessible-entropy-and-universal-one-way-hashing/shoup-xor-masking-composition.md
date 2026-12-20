# Shoup's XOR-masking composition of target collision-resistant compression functions

Let $n$ be the security parameter, and let $k, b, s, t : \mathbb{N} \to \mathbb{N}$ satisfy $s(n) \ge 1$, $t(n) \ge 1$ and $t(n) \le p(n)$ for some polynomial $p$ (below, $k, b, s, t$ denote their values at $n$). Let $H_K : \{0,1\}^{b+s} \to \{0,1\}^{b}$ be a keyed compression family with keys $K \in \{0,1\}^{k}$. For $t$ steps, with one key $K$ and $\lfloor \log_2 t \rfloor + 1$ public $b$-bit masks $\kappa_0, \dots, \kappa_{\lfloor \log_2 t \rfloor}$ drawn uniformly and independently of $K$, define the cascade on inputs $(h_0, m_1, \dots, m_t)$ with $h_0 \in \{0,1\}^b$ and $m_i \in \{0,1\}^s$ by

$$h_i = H_K\bigl((h_{i-1} \oplus \kappa_{\nu_2(i)}) \,\|\, m_i\bigr), \qquad i = 1, \dots, t,$$

with output $h_t$, where $\nu_2(i)$ is the 2-adic valuation of $i$. Then $\nu_2(i) \le \lfloor \log_2 t \rfloor$ for $1 \le i \le t$; the cascade compresses $b + ts$ bits to $b$ bits, with $b < b + ts$, and uses $k + b(\lfloor \log_2 t \rfloor + 1)$ key bits; and for every cascade adversary $A$ with advantage $\varepsilon$, the step adversary that the [reduction](reduction.md) builds from $A$ (it guesses a step uniformly, programs the masks and calls $A$ once) has advantage at least $\varepsilon/t$. Moreover, fix admissible classes of cascade adversaries and of step adversaries, the cascade class nonempty and the adversaries' coin sets nonempty, such that the reduction maps every admissible cascade adversary to an admissible step adversary. If $H$ is target collision-resistant against the admissible step adversaries, then the cascade is target collision-resistant against the admissible cascade adversaries.

## Expansion

Statement prerequisites:

- [Target collision resistance](../../../../ComputerScience/cryptography/security-games/collision-resistant-and-target-collision-resista/target-collision-resistant.md)

## Sources

- V. Shoup, "A Composition Theorem for Universal One-Way Hash Functions", Advances in Cryptology (EUROCRYPT 2000), LNCS 1807, 2000.
- I. Haitner, T. Holenstein, O. Reingold, S. Vadhan and H. Wee, "Inaccessible Entropy II: IE Functions and Universal One-Way Hashing", Theory of Computing 16, 2020.
