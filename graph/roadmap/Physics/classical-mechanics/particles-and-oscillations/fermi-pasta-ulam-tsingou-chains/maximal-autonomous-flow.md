# The maximal flow of a smooth autonomous vector field

For an integer $k\ge1$ let $F:U\to\mathbb R^m$ be $C^k$ on an open set $U\subseteq\mathbb R^m$. For each $x\in U$ there is a unique maximal integral curve $t\mapsto\Phi_t(x)$ for $y'=F(y)$ with $\Phi_0(x)=x$, defined on an open interval $I_x$ containing zero. The domain $W=\{(t,x):x\in U,\ t\in I_x\}$ is open, and $(t,x)\mapsto\Phi_t(x)$ is $C^k$ on $W$.

If $s\in I_x$, then $I_{\Phi_s(x)}=I_x-s$ and $\Phi_{t+s}(x)=\Phi_t(\Phi_s(x))$ for all $t\in I_x-s$. For each fixed $t$ the time map is a diffeomorphism from $\{x:t\in I_x\}$ onto $\{x:-t\in I_x\}$ with inverse $\Phi_{-t}$.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Extensions and maximal solutions of an ordinary differential equation](../../../../Analysis/ordinary-differential-equations/maximal-solutions-and-global-existence/extensions-and-maximal-solutions.md)

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)
- [The differential of a nonlinear ODE with respect to its initial data](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/first-variation-of-a-nonautonomous-banach-ode.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS (2012); read in the author’s preliminary version: §6.2, (6.7)–(6.11), Theorem 6.1 and the paragraph after its proof, pp. 188–190.
