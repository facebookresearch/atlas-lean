# Bloch oscillations in a uniform electric field

Under a constant uniform electric field $E_0 \ne 0$ in a smooth one-dimensional periodic band of period $2\pi/a$ and bandwidth $W$, the semiclassical electron position oscillates periodically with Bloch frequency $\omega_B = |q E_0| a / \hbar$ and peak-to-peak excursion $W / |q E_0|$.

**Theorem.** Let $a > 0$, $\hbar > 0$, $q \ne 0$, and $E_0 \in \mathbb{R} \setminus \{0\}$. Let $E \in C^1(\mathbb{R};\mathbb{R})$ be $(2\pi/a)$-periodic with $E_{\min} = \min_k E(k)$, $E_{\max} = \max_k E(k)$, and bandwidth $W = E_{\max} - E_{\min}$. Suppose $(x(t), k(t))$ solves the one-dimensional semiclassical equations $\dot x(t) = \frac{1}{\hbar}E'(k(t))$ and $\hbar\dot k(t) = q E_0$ with initial data $(x(0), k(0)) = (x_0, k_0)$. Then for every $t \in \mathbb{R}$:

$$
k(t) = k_0 + \frac{q E_0}{\hbar}t, \qquad x(t) = x_0 + \frac{E(k(t)) - E(k_0)}{q E_0}.
$$

Consequently:

**1. Bloch period and frequency.** Both $v_g(t) = \dot x(t)$ and $x(t)$ are periodic in time with Bloch period $T_B = \frac{2\pi\hbar}{|q E_0|a}$ and angular Bloch frequency

$$
\omega_B = \frac{2\pi}{T_B} = \frac{|q E_0|a}{\hbar}.
$$

**2. Spatial amplitude.** The total real-space oscillation width is $\max_t x(t) - \min_t x(t) = W / |q E_0|$. For the one-dimensional nearest-neighbor tight-binding band $E(k) = \varepsilon_0 - 2J\cos(ka)$ with hopping amplitude $J > 0$, this gives

$$
x(t) - x_0 = \frac{2J}{q E_0}\left(\cos(k_0 a) - \cos\!\left(k_0 a + \frac{q E_0 a}{\hbar}t\right)\right),
$$

with total spatial excursion $4J / |q E_0|$.

## Context

Striking consequence of crystal-momentum periodicity in semiclassical band dynamics: a static DC electric field produces bounded oscillatory motion rather than unbounded acceleration when scattering is absent ($\omega_B \tau \gg 1$).

## Depends on

- [Semiclassical equations of motion and effective-mass tensor of a Bloch electron](semiclassical-band-equations-of-motion.md)
- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](../tight-binding-chain-and-ssh-model/one-dimensional-tight-binding-band-dispersion.md)

## Proof depends on

- [Semiclassical equations of motion and effective-mass tensor of a Bloch electron](semiclassical-band-equations-of-motion.md)
- [Dispersion and bandwidth of the one-dimensional nearest-neighbor tight-binding chain](../tight-binding-chain-and-ssh-model/one-dimensional-tight-binding-band-dispersion.md)

## Expansion

Integrating $\dot k = q E_0/\hbar$ gives $k(t) = k_0 + (q E_0/\hbar)t$. By the chain rule, $\frac{d}{dt}E(k(t)) = E'(k(t))\dot k(t) = q E_0 \dot x(t)$; dividing by $q E_0 \ne 0$ and integrating from $0$ to $t$ gives $x(t) - x_0 = (E(k(t)) - E(k_0))/(q E_0)$. Periodicity of $E$ with period $2\pi/a$ yields $T_B = 2\pi\hbar/(|q E_0|a)$ and excursion $(E_{\max} - E_{\min})/|q E_0| = W/|q E_0|$.

## Sources

- F. Bloch, "Über die Quantenmechanik der Elektronen in Kristallgittern", *Zeitschrift für Physik* 52, 555–600 (1929), [doi.org](https://doi.org/10.1007/BF01339455).
- C. Zener, "A theory of the electrical breakdown of solid dielectrics", *Proceedings of the Royal Society of London A* 145, 523–529 (1934), [doi.org](https://doi.org/10.1098/rspa.1934.0116).
- N. W. Ashcroft and N. D. Mermin, *Solid State Physics* (Holt, Rinehart and Winston, 1976), Chapter 12, pp. 224–226.
