# Auxiliary i.i.d. slow–fast McKean–Vlasov system

Fix $T>0$, $\varepsilon>0$, a positive integer $N$, and a deterministic initial pair $(\eta_x,\eta_y)\in\mathbb R^2$. Let $b,c,f,g,\sigma,\tau_1,\tau_2$ be real Borel functions on $\mathbb R^2\times\mathcal P_2(\mathbb R)$, where $\mathcal P_2(\mathbb R)$ consists of the Borel probability laws with finite second moment. Let $W^i,B^i$, $1\le i\le N$, be mutually independent standard real Brownian motions. Assume strong well-posedness of the following self-consistent equation for a single copy, with all stochastic integrals in the Itô sense. The auxiliary system consists of its $N$ copies $(U^i,V^i)$ on $[0,T]$, indexed by these Brownian pairs. Write $\nu_t=\mathcal L(U^1_t)\in\mathcal P_2(\mathbb R)$ for their common slow marginal law and $\Theta^i_t=(U^i_t,V^i_t,\nu_t)$. Then the defining equations are

$$
\begin{aligned}
dU^i_t&=[\varepsilon^{-1}b(\Theta^i_t)+c(\Theta^i_t)]\,dt+\sigma(\Theta^i_t)\,dW^i_t,\\
dV^i_t&=[\varepsilon^{-2}f(\Theta^i_t)+\varepsilon^{-1}g(\Theta^i_t)]\,dt+\varepsilon^{-1}[\tau_1(\Theta^i_t)\,dW^i_t+\tau_2(\Theta^i_t)\,dB^i_t],\\
(U^i_0,V^i_0)&=(\eta_x,\eta_y).
\end{aligned}
$$

The law argument $\nu_t$ is deterministic and is not the sample empirical law.

## Depends on

None.

## Proof depends on

None.

## Sources

- Z. W. Bezemek and K. Spiliopoulos, Moderate deviations for fully coupled multiscale weakly interacting particle systems, Stoch. Partial Differ. Equ. Anal. Comput. 12 (2024), 1265–1373, doi:10.1007/s40072-023-00301-0, arXiv:2202.08403v3, Section 5, equation (57), p. 22, and Remark 5.1.
