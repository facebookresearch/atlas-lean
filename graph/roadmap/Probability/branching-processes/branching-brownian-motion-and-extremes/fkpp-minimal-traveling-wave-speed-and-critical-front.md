# Minimal traveling-wave speed and critical front of the FKPP equation

The FKPP equation $\partial_t u = \frac{1}{2}\partial_x^2 u + u(1 - u)$ admits monotone traveling-wave fronts connecting $1$ to $0$ if and only if the speed satisfies $c \ge c^* = \sqrt{2}$, with the critical front decaying as $(A y + B) e^{-\sqrt{2}\,y}$.

Consider traveling-wave solutions $u(t, x) = w_c(x - c t)$ of the FKPP equation $\partial_t u = \frac{1}{2} \partial_x^2 u + u(1 - u)$ satisfying the ordinary differential equation

$$
\frac{1}{2} w_c''(y) + c\,w_c'(y) + w_c(y)\bigl(1 - w_c(y)\bigr) = 0 \qquad (y \in \mathbb{R}),
$$

with boundary conditions $\lim_{y \to -\infty} w_c(y) = 1$, $\lim_{y \to +\infty} w_c(y) = 0$, and $0 \le w_c(y) \le 1$ for all $y \in \mathbb{R}$.

**Existence threshold and uniqueness.** Specializing $c \ge 2\sqrt{r D}$ to $D = \frac{1}{2}$ and $r = 1$, such a traveling-wave profile $w_c$ exists if and only if $c \ge \sqrt{2}$. For $0 \le c < \sqrt{2}$, linearization at $w = 0$ yields complex roots $-c \pm i\sqrt{2 - c^2}$, forcing every nontrivial solution approaching $0$ to oscillate below zero. For every $c \ge \sqrt{2}$, $w_c$ is strictly decreasing on $\mathbb{R}$ and unique up to spatial translation $y \mapsto y + y_0$.

**Critical decay asymptotics.** For $c > \sqrt{2}$, $w_c(y) \sim A_c e^{-\lambda_-(c) y}$ as $y \to +\infty$ where $\lambda_-(c) = c - \sqrt{c^2 - 2}$; at the minimal speed $c^* = \sqrt{2}$, the double characteristic root $\lambda = \sqrt{2}$ yields

$$
w_{\sqrt{2}}(y) = (A y + B + o(1))\,e^{-\sqrt{2}\,y} \qquad (y \to +\infty)
$$

for a strictly positive constant $A > 0$.

## Depends on

- [Traveling front of the Fisher–KPP equation](../../../Analysis/ordinary-differential-equations/is-front.md)
- [Traveling-wave profile of the Fisher–KPP equation](../../../Analysis/ordinary-differential-equations/is-wave-profile.md)

## Proof depends on

- [Traveling front of the Fisher–KPP equation](../../../Analysis/ordinary-differential-equations/is-front.md)
- [Traveling-wave profile of the Fisher–KPP equation](../../../Analysis/ordinary-differential-equations/is-wave-profile.md)
- [Kolmogorov–Petrovsky–Piskunov: fronts exist at every speed $c \ge 2\sqrt{rD}$](../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-of-le.md)
- [Fronts of speed c exist exactly for c at or above the minimal speed](../../../Biology/pattern-formation/fisher-kpp-travelling-waves/exists-is-front-iff.md)

## Sources

- A. N. Kolmogorov, I. G. Petrovsky, and N. S. Piskunov, *Étude de l'équation de la diffusion avec croissance de la quantité de matière et son application à un problème biologique*, Bull. Univ. État Moscou Sér. Internat. Sect. A 1 (1937), 1–25.
- M. Bramson, *Convergence of solutions of the Kolmogorov equation to travelling waves*, Mem. Amer. Math. Soc. 44(285) (1983), Chapter 1, [AMS](https://doi.org/10.1090/memo/0285).
- A. Bovier, *Gaussian Processes on Trees*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
