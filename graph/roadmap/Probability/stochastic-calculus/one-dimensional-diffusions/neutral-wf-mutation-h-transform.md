# Mutation h-transform of the killed neutral Wright–Fisher kernel

Let $Q_t$ be the killed transition kernel of the neutral Wright–Fisher diffusion without mutation and set $h(u)=u(1-u)$ for $u\in[0,1]$. Write $K^{2,2}_t(x,\cdot)$ for the time-$t$ law of the diffusion on $[0,1]$ given by $dY_s=(1-2Y_s)\,ds+\sqrt{Y_s(1-Y_s)}\,dW_s$, with $Y_0=x$ and $W$ a standard Brownian motion. For every $x\in(0,1)$, $t>0$, and Borel set $A\subseteq(0,1)$,

$$
K^{2,2}_t(x,A)=\frac{e^t}{h(x)}\int_A h(y)\,Q_t(x,dy).
$$

The drift in this identity corresponds to setting both mutation parameters equal to $2$ in the neutral model.

## Depends on

- [Killed transition kernel of the neutral Wright–Fisher diffusion](neutral-wright-fisher-killed-kernel.md)

## Proof depends on

None.

## Sources

- R. C. Griffiths, P. A. Jenkins and D. Spanò, Wright–Fisher diffusion bridges, Theoretical Population Biology 122 (2018), 67–77, doi:10.1016/j.tpb.2017.09.005, arXiv:1703.00208v3, Section 2, equation (1), p. 4; Section 3.2, equation (25) and the backward-generator calculation following it, pp. 17–18.
