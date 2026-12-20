# Expected T-count scaling of fallback and RUS Clifford+T synthesis

Using one ancilla qubit and a fallback circuit with failure probability $p_{\mathrm{fail}} = O(\varepsilon^\gamma)$, arbitrary single-qubit $z$-rotations $R_z(\theta)$ can be synthesized to error $\varepsilon$ over Clifford+$T$ with expected $T$-count $\log_2(1/\varepsilon) + O(\log \log(1/\varepsilon))$, achieving a $3\times$ reduction over deterministic Ross–Selinger synthesis.

Let $\theta \in [0, 2\pi)$ and let $\varepsilon \in (0, 1/2)$ be a target approximation error in diamond norm (or trace distance).

1. **Probabilistic fallback $z$-rotation synthesis (Bocharov–Roetteler–Svore):** Under the standard number-theoretic prime-density heuristic for $\mathbb{Z}[\omega]$ ($\omega = e^{i\pi/4}$), there exists an efficient classical compilation algorithm producing a single-ancilla fallback Clifford+$T$ circuit implementing $R_z(\theta)$ to precision $\varepsilon$ with:
   - failure probability $p_{\mathrm{fail}} \le \varepsilon^{1/2}$ (tunable via the fallback depth);
   - **expected $T$-count**

$$
\mathbb{E}[\text{$T$-count}] = \log_2(1/\varepsilon) + O\bigl(\log\log(1/\varepsilon)\bigr)
$$

(specifically $\approx 1.0 \log_2(1/\varepsilon) + O(1)$ asymptotically, compared to $3 \log_2(1/\varepsilon) + O(1)$ for deterministic ancilla-free synthesis).
2. **Repeat-until-success $z$-rotation synthesis (Bocharov–Roetteler–Svore):** Using a purely RUS protocol (repeating on failure rather than calling a deterministic fallback) yields expected $T$-count $\approx 1.15\log_2(1/\varepsilon) + O(1)$ (and $O(\log(1/\varepsilon))$ with constant leading coefficient strictly below $3/2$), proving that ancilla-assisted measurement strictly improves the constant factor in fault-tolerant single-qubit compilation.

## Depends on

- [Repeat-until-success (RUS) and fallback single-qubit quantum circuits](repeat-until-success-single-qubit-synthesis.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Proof depends on

- [Repeat-until-success (RUS) and fallback single-qubit quantum circuits](repeat-until-success-single-qubit-synthesis.md)
- [Ross-Selinger: optimal Clifford+T approximation of z-rotations](../optimal-clifford-t-approximation-of-z-rotations.md)

## Expansion

Break down into: (1) representation of projective $z$-rotations via cyclotomic integers $u, v \in \mathbb{Z}[\omega]$ satisfying $|u|^2 + |v|^2 = 2^k$ with $|v| \le \sqrt{p_{\mathrm{fail}}} 2^{k/2}$; (2) lattice enumeration of candidates $(u, v)$ yielding success angle within $\varepsilon$ of $\theta$ at $T$-count $\approx \log_2(1/\varepsilon)$; (3) expected cost analysis $\mathbb{E}[T] = T_{\mathrm{main}} + p_{\mathrm{fail}} T_{\mathrm{fallback}}$ showing $p_{\mathrm{fail}} \cdot 3\log_2(1/\varepsilon) = o(1)$.

## Sources

- A. Bocharov, M. Roetteler, and K. M. Svore, "Efficient synthesis of probabilistic quantum circuits with fallback", *Physical Review A* **91** (2015), 052317, [doi:10.1103/PhysRevA.91.052317](https://doi.org/10.1103/PhysRevA.91.052317), Section III and Theorem 1.
- A. Bocharov, M. Roetteler, and K. M. Svore, "Efficient synthesis of universal repeat-until-success quantum circuits", *Physical Review Letters* **114** (2015), 080502, [doi:10.1103/PhysRevLett.114.080502](https://doi.org/10.1103/PhysRevLett.114.080502).
