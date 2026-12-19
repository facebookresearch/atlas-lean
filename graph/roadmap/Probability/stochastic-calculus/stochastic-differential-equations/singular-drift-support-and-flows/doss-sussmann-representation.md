# Doss-Sussmann representation of Stratonovich SDEs

A Stratonovich equation driven by a single Brownian motion can be solved pathwise by composing the flow of its diffusion vector field with the solution of a random ordinary differential equation.

**Theorem (Doss–Sussmann).** Let $d\ge1$, let $\sigma\in C^2(\mathbb R^d;\mathbb R^d)$ have bounded first and second derivatives, let $b:\mathbb R^d\to\mathbb R^d$ be locally Lipschitz with linear growth, and let $\varphi(r,y)$ denote the flow of $\sigma$: $\partial_r\varphi(r,y)=\sigma(\varphi(r,y))$, $\varphi(0,y)=y$, defined for all $(r,y)\in\mathbb R\times\mathbb R^d$. For a continuous path $w:[0,\infty)\to\mathbb R$ with $w(0)=0$ let $y=y^w$ solve the ordinary differential equation

$$\dot y(t)=\bigl(\partial_y\varphi(w(t),y(t))\bigr)^{-1}b\bigl(\varphi(w(t),y(t))\bigr),\qquad y(0)=x,$$

and set $X_t=\varphi(w(t),y^w(t))$. If $w=B$ is a one-dimensional Brownian motion, then $X$ is the unique strong solution of the Stratonovich equation $dX_t=\sigma(X_t)\circ dB_t+b(X_t)\,dt$, $X_0=x$, and the map $w\mapsto X$ is continuous from $\{w\in C([0,T];\mathbb R):w(0)=0\}$ with the uniform norm to $C([0,T];\mathbb R^d)$ for every $T>0$.

## Expansion

Construct the flow of the diffusion vector field and record that its spatial derivative is invertible. Solve the random ODE pathwise and show global existence from the linear growth of the transported drift. Verify with the Stratonovich chain rule that the composition solves the equation, and obtain uniqueness from the strong uniqueness of the equivalent Ito equation. Continuity of the solution map follows from Gronwall estimates for the random ODE.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Fisk–Stratonovich integral of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Stratonovich chain rule for $C^3$ functions of continuous semimartingales](../ito-stratonovich-capstone/stratonovich-chain-rule.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)

## Sources

- H. J. Sussmann, On the gap between deterministic and stochastic ordinary differential equations, Annals of Probability 6 (1978), 19-41, <https://doi.org/10.1214/aop/1176995608>.
- H. Doss, Liens entre equations differentielles stochastiques et ordinaires, Annales de l'Institut Henri Poincare Section B 13 (1977), 99-125, <http://www.numdam.org/item/AIHPB_1977__13_2_99_0/>.
