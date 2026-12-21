# Rigorous quantum adiabatic theorem and inverse-gap-squared scaling

For a $C^2$ Hamiltonian path $H(s)$ ($s \in [0, 1]$) whose non-degenerate ground state $|\psi_0(s)\rangle$ has spectral gap $\Delta(s) > 0$, evolution for time $T > 0$ keeps the state within $\frac{1}{T}\bigl[\frac{\|\dot{H}(0)\|}{\Delta(0)^2} + \frac{\|\dot{H}(1)\|}{\Delta(1)^2} + \int_0^1 \bigl(\frac{\|\ddot{H}\|}{\Delta^2} + \frac{7\|\dot{H}\|^2}{\Delta^3}\bigr)ds\bigr]$ of $|\psi_0(1)\rangle$.

Let $s \mapsto H(s)$ ($s \in [0, 1]$) be a $C^2$ family of Hermitian operators on a finite-dimensional complex Hilbert space $\mathcal{H}$, and let $P(s)$ be the orthogonal spectral projection onto a spectral band $\sigma_0(s) \subset \sigma(H(s))$ separated from $\sigma(H(s)) \setminus \sigma_0(s)$ by a spectral gap $\Delta(s) = \operatorname{dist}(\sigma_0(s), \sigma(H(s)) \setminus \sigma_0(s)) > 0$ for all $s \in [0, 1]$. For total evolution time $T > 0$, let $U_T(s)$ solve the rescaled Schrödinger equation

$$
i \frac{d}{ds} U_T(s) = T\, H(s)\, U_T(s), \qquad U_T(0) = I.
$$

(Jansen–Ruskai–Seiler 2007, Theorem 3) Suppose $\sigma_0(s)$ consists of $m(s) \le m$ distinct eigenvalues (each possibly degenerate). For a single eigenvalue $m = 1$ (e.g., a unique ground state $P(s) = |\psi_0(s)\rangle\langle\psi_0(s)|$), the adiabatic leakage obeys the rigorous bound

$$
\bigl\|\bigl(I - P(1)\bigr)\, U_T(1)\, P(0)\bigr\| \le \frac{1}{T} \left[ \frac{\|\dot{H}(0)\|}{\Delta(0)^2} + \frac{\|\dot{H}(1)\|}{\Delta(1)^2} + \int_0^1 \left( \frac{\|\ddot{H}(s)\|}{\Delta(s)^2} + 7\,\frac{\|\dot{H}(s)\|^2}{\Delta(s)^3} \right) ds \right].
$$

More generally, when $\sigma_0(s)$ consists of at most $m$ distinct eigenvalues, the identical bound holds with $m$ multiplying the boundary and $\|\ddot{H}\|/\Delta^2$ terms and $7 m \sqrt{m}$ multiplying the $\|\dot{H}\|^2/\Delta^3$ term (Jansen–Ruskai–Seiler 2007, Theorem 3). In particular, setting $\Delta_{\min} = \min_{s \in [0, 1]} \Delta(s) > 0$, $M_1 = \max_s \|\dot{H}(s)\|$, and $M_2 = \max_s \|\ddot{H}(s)\|$, an evolution time $T \ge \frac{1}{\varepsilon}\bigl(\frac{2 M_1 + M_2}{\Delta_{\min}^2} + \frac{7 M_1^2}{\Delta_{\min}^3}\bigr)$ suffices to guarantee adiabatic error at most $\varepsilon$ (for $m = 1$).

## Proof sketch

Introduce the exact Kato adiabatic intertwiner $W(s)$ solving $\dot{W}(s) = [\dot{P}(s), P(s)] W(s)$, $W(0) = I$, which satisfies $W(s) P(0) = P(s) W(s)$ exactly. Define the reduced resolvent $S(s) = (I - P(s))(H(s) - E_0(s))^{-1}(I - P(s))$ (bounded in norm by $1/\Delta(s)$) so that $\dot{P} P = -S \dot{H} P$. Writing $U_T(1) P(0) - W(1) P(0)$ via Duhamel's formula and integrating by parts using $\frac{d}{ds}(U_T^\dagger S \dot{P} W) = i T U_T^\dagger [H, S \dot{P}] W + U_T^\dagger \frac{d}{ds}(S \dot{P}) W$ extracts an explicit factor $1/T$ together with boundary terms $\|\dot{H}\|/\Delta^2$ and integral terms involving $\|\ddot{H}\|/\Delta^2$ and $7\|\dot{H}\|^2/\Delta^3$.

## Depends on

- [Twice continuously differentiable paths of Hermitian operators](../../not-yet-classified/part-01/adiabatic-evolution/is-hermitian-c2-path.md)
- [Ground-state projector](../../not-yet-classified/part-01/adiabatic-evolution/ground-projection.md)
- [Instantaneous spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/spectral-gap.md)
- [Minimum spectral gap](../../not-yet-classified/part-01/adiabatic-evolution/min-spectral-gap.md)
- [Rescaled Schrödinger adiabatic evolution](../../not-yet-classified/part-01/adiabatic-evolution/is-adiabatic-evolution.md)
- [Adiabatic error](../../not-yet-classified/part-01/adiabatic-evolution/adiabatic-error.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Proof depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Section III, Theorem 3, equation (6) (arXiv:quant-ph/0603175v3). <https://doi.org/10.1063/1.2798382>
- T. Kato, *On the adiabatic theorem of quantum mechanics*, J. Phys. Soc. Jpn. 5 (1950), 435–439. <https://doi.org/10.1143/JPSJ.5.435>
