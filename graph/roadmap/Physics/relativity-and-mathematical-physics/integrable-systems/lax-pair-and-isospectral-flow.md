# Lax pairs and isospectral evolution

If a time-dependent operator or matrix $L(t)$ evolves by Lax's commutator equation $\dot L = [B, L]$, then $L(t)$ evolves by similarity conjugation and all of its spectral invariants remain constant in time.

Let $I \subseteq \mathbb{R}$ be an open interval containing $0$, and let $L, B : I \to M_N(\mathbb{C})$ (or more generally, families of linear operators on a Hilbert space $\mathcal{H}$ with $B(t)$ generating a strongly continuous invertible evolution family $U(t)$ solving $\dot U(t) = B(t) U(t)$, $U(0) = I$, preserving $D(L(t))$) be $C^1$ families of operators.

The pair $(L(t), B(t))$ is a **Lax pair** if it satisfies **Lax's equation** on $I$:

$$
\frac{dL}{dt}(t) = [B(t), L(t)] = B(t) L(t) - L(t) B(t).
$$

**Theorem (Lax 1968: isospectral flow).** Suppose $U : I \to \mathrm{GL}_N(\mathbb{C})$ is the unique $C^1$ solution of the linear initial-value problem $\dot U(t) = B(t) U(t)$, $U(0) = I$ (unitary whenever $B(t)^* = -B(t)$ is skew-Hermitian). Then:

1. **Similarity conjugation:** $L(t)$ solves Lax's equation $\dot L = [B, L]$ if and only if

$$
L(t) = U(t)\, L(0)\, U(t)^{-1} \qquad \text{for all } t \in I.
$$

2. **Conserved spectral invariants:** Along any Lax flow, the characteristic polynomial $\det(\lambda I - L(t))$, the spectrum $\sigma(L(t))$, and the trace invariants $I_k(t) = \frac{1}{k} \operatorname{tr}(L(t)^k)$ ($k \ge 1$) are constant in $t$.

In infinite dimensions, if $L(t)$ is self-adjoint, $B(t)$ is skew-adjoint, and $U(t)$ is a unitary propagator solving $\dot U = B U$ with $L(t) = U(t) L(0) U(t)^{-1}$, then every discrete eigenvalue of $L(t)$ is independent of $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. D. Lax, "Integrals of nonlinear equations of evolution and solitary waves", *Communications on Pure and Applied Mathematics* 21 (1968), 467–490. https://doi.org/10.1002/cpa.3160210503, §1 (isospectral operator flows and Lax's equation $L_t = [B, L]$).
- O. Babelon, D. Bernard and M. Talon, *Introduction to Classical Integrable Systems*, Cambridge Monographs on Mathematical Physics, Cambridge University Press, 2003. https://doi.org/10.1017/CBO9780511535024, Chapter 2, §2.1, Proposition 2.1 (Lax pairs and conservation of spectral invariants).
