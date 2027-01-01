# Leading-order splitting functions for parton distributions

Let $n_f$ be the positive integer counting active quark flavors and use $SU(3)$ color, with $C_F=4/3$, $C_G=3$ and $T_R=1/2$. For unpolarized parton distributions, $P^{(0)}_{ij}$ takes input of type $j$ to output of type $i$. The variable $x$ is the fraction of the parent momentum carried by the daughter. The kernels below multiply $\alpha_s(Q^2)/(2\pi)$ for evolution in $\ln Q^2$, with $Q>\Lambda>0$ for the one-loop coupling of scale $\Lambda$.

Write $q_i^+=q_i+\bar q_i$ for the sum of the quark and antiquark distributions of flavor $i$, and $g$ for the gluon distribution. Here $P^{(0)}_{qg}$ feeds one such flavor pair from $g$. For the singlet $\sum_{i=1}^{n_f} q_i^+$ the gluon input uses $n_f P^{(0)}_{qg}$, whereas $P^{(0)}_{gq}$ acts on the singlet itself.

Use distributions on $(0,1]$. For a continuously differentiable real-valued test function $\varphi$ on $[0,1]$, let $D$ denote the plus prescription on the denominator and $\delta_1$ the point mass at $1$:

$$
\langle D,\varphi\rangle=\int_0^1\frac{\varphi(x)-\varphi(1)}{1-x}\,dx,
\qquad \langle\delta_1,\varphi\rangle=\varphi(1).
$$

A polynomial multiplier $h$ acts by $\langle hD,\varphi\rangle=\langle D,h\varphi\rangle$. Pair ordinary functions by integration against $\varphi(x)\,dx$, requiring $\varphi(0)=0$ for the kernels containing $1/x$. With these conventions the four kernels are

$$
\begin{aligned}
P^{(0)}_{qq} &= C_F\left((1+x^2)D+\tfrac32\delta_1\right),\\
P^{(0)}_{qg} &= 2T_R\left(x^2+(1-x)^2\right),\\
P^{(0)}_{gq} &= C_F\frac{1+(1-x)^2}{x},\\
P^{(0)}_{gg} &= 2C_G\left(xD+\frac{1-x}{x}+x(1-x)
  +\left(\frac{11}{12}-\frac{n_f T_R}{3C_G}\right)\delta_1\right).
\end{aligned}
$$

Use the integer moment convention $\langle P^{(0)}_{ij},x^n\rangle$ with $n\ge 1$ for the full system. For $qq$ and $qg$ also allow $n=0$.

## Depends on

- [Leading-order effective strong coupling](leading-order-strong-coupling.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the test functions on $[0,1]$.

## Sources

- M. Miyama and S. Kumano, [*Numerical solution of $Q^2$ evolution equations in a brute-force method*](https://arxiv.org/abs/hep-ph/9508246v1), Computer Physics Communications 94 (1996), 185–215, arXiv version 1, [Eq. (1.1), p. 3](https://arxiv.org/pdf/hep-ph/9508246v1#page=3), [§2.1, Eqs. (2.1)–(2.7), pp. 5–6](https://arxiv.org/pdf/hep-ph/9508246v1#page=5), and [Appendices A–B, Eqs. (A.1), (A.3)–(A.4) and (B.1)–(B.2), p. 29](https://arxiv.org/pdf/hep-ph/9508246v1#page=29).
- R. P. Feynman, R. D. Field and G. C. Fox, [*Quantum-chromodynamic approach for the large-transverse-momentum production of particles and jets*](https://authors.library.caltech.edu/records/a8xmb-q6107), Physical Review D 18 (1978), 3320–3343, §III B, Eq. (3.4), p. 3325, for the $x^n$ moment convention.
