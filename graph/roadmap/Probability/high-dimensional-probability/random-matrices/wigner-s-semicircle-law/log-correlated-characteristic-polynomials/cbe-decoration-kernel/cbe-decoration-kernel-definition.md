# Finite-window decoration kernel for the circular beta-ensemble

Fix $\beta>0$ and a mode $\sigma\in\{1,i\}$. Let $k_1,k_5>1$ be integers and let $k_4>1$ be the late-time barrier cutoff. In the scale regime below, $k_1$ is large enough that $T_-\le T_\dagger\le T_+-k_4$ for the times below. Put

$$
k_1^+=k_1\exp((\log k_1)^{29/30}),\qquad
\widehat k_1=k_1\exp((\log k_1)^{19/20}),\qquad
(T_-,T_\dagger,T_+)=\bigl(\log(k_1/k_1^+),\log(k_1/\widehat k_1),\log k_1\bigr).
$$

On $u\in[-2\pi k_1,0]$ use the zero-initial-condition diffusion of (2.52), driven for all $u$ by the same complex Brownian motion $W$ with two independent standard real Brownian coordinates. The equation is written with the fixed noise rotation of (2.52) included in $W$, as in the paragraph following that equation:

$$
dL_t^0(u)=i(u/k_1)e^t\mathbf1_{\{t\ge T_\dagger\}}\,dt
   +\sqrt{4/\beta}\,e^{i\operatorname{Im}L_t^0(u)}\,dW_t,
\qquad L_{T_-}^0(u)=0,
$$

$$
U_t^0(u)=-\operatorname{Re}\!\bigl(\sigma(L_t^0(u)-i(u/k_1)(e^t-1))\bigr)
   -\sqrt{8/\beta}\log k_1^+.
$$

For a real barrier shift $v$, write $A_t^\pm=(t-T_+)-(T_+-t)^{1/2\mp3/7}$. Let $\mathcal P(u,v)$ be the event that both of the following conditions hold:

$$
\begin{aligned}
\sqrt{8/\beta}\,A_t^- &\le U_t^0(u)-\sqrt{4/\beta}\,v\le \sqrt{8/\beta}\,A_t^+
  &&(T_\dagger\le t\le T_+-k_4),\\
U_t^0(u)-\sqrt{4/\beta}\,v &\le \sqrt{8/\beta}\bigl(t-T_++(T_+-t+(\log k_5)^{50})^{1/50}\bigr)
  &&(T_+-k_4\le t\le T_+).
\end{aligned}
$$

The decoration is the linear interpolation on $[-2\pi k_1,0]$ of the following values at $u\in[-2\pi k_1,0]\cap (2\pi/(4k_5))\mathbb Z$:

$$
\begin{cases}
\exp(-L_{T_+}^0(u)+iu-\sqrt{8/\beta}\log k_1^++i\Xi)\,\mathbf1_{\mathcal P(u,v)}, &\sigma=1,\\
\exp(U_{T_+}^0(u))\,\mathbf1_{\mathcal P(u,v)}, &\sigma=i.
\end{cases}
$$

Here $\Xi$ is a single uniform phase on $[0,2\pi)$, independent of the diffusion and common to all mesh points. For $\sigma=1$ the drift above starts at $T_\dagger$ and contributes $iu(1-1/\widehat k_1)$ to $L^0_{T_+}$, since $(u/k_1)e^{T_+}=u$ and $e^{T_\dagger}/k_1=1/\widehat k_1$. Adding $iu$ to $-L^0_{T_+}$ therefore leaves the rotation $iu/\widehat k_1$, which is uniformly small because $|u|\le2\pi k_1$. The full coupled diffusion $L$ has the initial phase correction and the terminal phase $iu$: in the local diffusion coupling $L_{T_+}$ is close to $iu-2\log\Phi^*$, so $\exp(-L_{T_+}+iu)$ corresponds to the squared polynomial $(\Phi^*)^2$ in the local profiles. In the real-part case the phase average (2.78) includes the fixed terminal phases in (2.54)–(2.55). The circular beta-ensemble **finite-window decoration kernel** is the law of this random continuous function on $C([-2\pi k_1,0],\mathbb C)$, at barrier shift $v$. The paper writes it $\mathfrak p_{k_1}(v,df)$, suppressing $k_4$ and $k_5$. In the Poisson approximations, these scales are independent of the matrix size $n$ and are chosen in the decreasing scale order of §1.3: $k_1$ is large first, then $k_4$, then $k_5$ (with dyadic $k_2$ between $k_1$ and $k_4$ when conditioning). This notation does not prescribe a rate of one scale in terms of another.

## Depends on

- [Multidimensional Brownian motion](../../../../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md): take two independent standard real coordinates.

## Proof depends on

None: this page defines the kernel.

## Expansion

State and link strong existence and pathwise uniqueness for the stochastic differential equation (2.52), p. 35, on $[T_-,T_+]$ in $\mathbb C$, solved for every $u\in[-2\pi k_1,0]$ from the same complex Brownian motion. The paper introduces this diffusion on p. 35 as one that solves (2.43) after $T_\dagger$, and it defines the diffusions of (2.43) as the (strong) solution of that equation, p. 31. The page [Strong solutions of SDEs with Lipschitz coefficients](../../../../../stochastic-calculus/sde-lipschitz-exists-unique.md) states only the case of a real equation with time-independent coefficients.

## Sources

- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm C\beta\mathrm E$ ensemble*, Forum Math. Sigma 13 (2025), e1, [DOI](https://doi.org/10.1017/fms.2024.129). Equation (1.18), p. 6, and Table 1, p. 16, give the scales; (2.45), p. 32, gives the two barrier functions; (2.52)–(2.55), pp. 35–36, give the diffusion, shifted barrier and interpolated law; and (2.78), p. 48, gives the phase average. The order and suppressed parameters are in §1.3, p. 5, Table 2, p. 17, and Proposition 2.15, p. 33.
