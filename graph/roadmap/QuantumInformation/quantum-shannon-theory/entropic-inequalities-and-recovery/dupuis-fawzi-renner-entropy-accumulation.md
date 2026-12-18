# Dupuis–Fawzi–Renner: the entropy accumulation theorem

The entropy accumulation theorem lower-bounds the smooth min-entropy of the outputs of a sequence of channels, conditioned on an observed event and given side information satisfying Markov conditions, by $n$ times a single-round von Neumann entropy tradeoff function minus an explicit term of order $\sqrt{n}$.

**Theorem (Dupuis–Fawzi–Renner, 2020).** Let $n \ge 1$, and for $i = 1, \dots, n$ let $\mathcal{M}_i : R_{i-1} \to R_i A_i B_i X_i$ be quantum channels (completely positive trace-preserving maps). Here $A_i$, $B_i$ are finite-dimensional, $d_A = \max_i \dim A_i$, and $X_i$ is a classical register with values in a finite alphabet $\mathcal{X}$. The value of $X_i$ is determined by $A_i$ and $B_i$ in the following operational sense: $\mathcal{M}_i = \mathcal{T}_i \circ \mathcal{M}_i'$ for some channel $\mathcal{M}_i' : R_{i-1} \to R_i A_i B_i$ and a channel $\mathcal{T}_i : A_i B_i \to X_i A_i B_i$ of the form

$$
\mathcal{T}_i(W) = \sum_{y, z} \bigl(\Pi_{A_i, y} \otimes \Pi_{B_i, z}\bigr) W \bigl(\Pi_{A_i, y} \otimes \Pi_{B_i, z}\bigr) \otimes |r(y, z)\rangle\langle r(y, z)|_{X_i},
$$

with $\{\Pi_{A_i, y}\}_y$ and $\{\Pi_{B_i, z}\}_z$ families of mutually orthogonal projectors and $r$ a deterministic function. Let $\rho_{R_0 E}$ be a state with $E$ an arbitrary system, and let $\rho_{A_1^n B_1^n X_1^n E} = \mathrm{tr}_{R_n}(\mathcal{M}_n \circ \cdots \circ \mathcal{M}_1)(\rho_{R_0 E})$. Assume the Markov conditions $I(A_1^{i-1} : B_i \mid B_1^{i-1} E)_\rho = 0$ for $i = 1, \dots, n$. For a distribution $q$ on $\mathcal{X}$, let $\Sigma_i(q)$ be the set of states $\nu = (\mathcal{M}_i \otimes \mathrm{id}_R)(\omega_{R_{i-1} R})$, with $R$ a system isomorphic to $R_{i-1}$ and $\omega$ any state, whose marginal on $X_i$ is $q$. An affine function $f$ on distributions over $\mathcal{X}$ is a min-tradeoff function if $f(q) \le \inf_{\nu \in \Sigma_i(q)} H(A_i | B_i R)_\nu$ for every $q$ and every $i$ (an infimum over the empty set is $+\infty$). Let $\varepsilon \in (0, 1)$ and $t \in \mathbb{R}$. Let $\Omega \subseteq \mathcal{X}^n$ be an event with $\rho[\Omega] > 0$ such that $f(\mathrm{freq}(x^n)) \ge t$ for every $x^n \in \Omega$, where $\mathrm{freq}(x^n)$ is the empirical distribution of $x^n$, and let $\rho_{|\Omega}$ be the normalized state conditioned on $\Omega$. Then, with logarithms to base $2$ and smooth min-entropy as in the source,

$$
H_{\min}^{\varepsilon}(A_1^n | B_1^n E)_{\rho_{|\Omega}} > n t - v \sqrt{n}, \qquad v = 2\bigl(\log(1 + 2 d_A) + \lceil \|\nabla f\|_\infty \rceil\bigr)\sqrt{1 - 2 \log\bigl(\varepsilon \, \rho[\Omega]\bigr)}.
$$

## Expansion

The proof first proves a Rényi version: the sandwiched conditional Rényi entropy of order $\alpha$ slightly above $1$ satisfies a chain rule along the sequence of channels, using the Markov conditions. Each single-round Rényi term is then bounded below by the von Neumann tradeoff function, with a correction of order $\alpha - 1$ that depends on $d_A$ and $\|\nabla f\|_\infty$. Conditioning on $\Omega$ is handled by adjoining the classical statistics as a register and paying a term in $\log(1/\rho[\Omega])$. The smooth min-entropy is bounded below by the Rényi entropy minus $\log(1/\varepsilon)/(\alpha - 1)$, and the choice $\alpha - 1 \sim 1/\sqrt{n}$ gives the stated $v$.

Key unstated prerequisites needed before this node is ready for formalization:

- Smooth min-entropy with purified-distance smoothing, and sandwiched Rényi conditional entropies with their continuity in the order near $1$.
- A chain rule for Rényi conditional entropies under Markov conditions.
- Conditioning a classical-quantum state on a classical event of positive probability, and its effect on Rényi entropies.
- Tradeoff functions defined through the sets $\Sigma_i(q)$.

## Depends on

- [Concavity of quantum conditional entropy](concavity-of-quantum-conditional-entropy.md)
- [Classical-quantum states](../classical-quantum-information/classical-quantum-state.md)

## Proof depends on

- [Concavity of quantum conditional entropy](concavity-of-quantum-conditional-entropy.md)
- [Classical-quantum states](../classical-quantum-information/classical-quantum-state.md)

## Sources

- F. Dupuis, O. Fawzi and R. Renner, “Entropy Accumulation”, *Communications in Mathematical Physics* 379(3) (2020), 867–913, [doi:10.1007/s00220-020-03839-5](https://doi.org/10.1007/s00220-020-03839-5) (Theorem 4.4, with the channel conditions (25)–(27), the sets (28) and the tradeoff functions of Definition 4.1).
