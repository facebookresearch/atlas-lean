# Endpoint term for an exact momentum-form difference

**Lemma (Teschl, §8.3, (8.42); §8.4, (8.53), (8.57)–(8.58)).** Let $U$ and $V$ be open subsets of $\mathbb R^{2n}$, where $n\ge 1$, and let $\varphi:U\to V$ be a smooth, time-independent diffeomorphism from coordinates $(p,q)$ to coordinates $(P,Q)$, with $p,q,P,Q\in\mathbb R^n$. Suppose $p\cdot dq-P\cdot dQ=dS$ on the graph of $\varphi$, where $S$ is a smooth real-valued function on that graph and $\cdot$ denotes the Euclidean dot product. For a smooth Hamiltonian $H:U\to\mathbb R$, set $K=H\circ\varphi^{-1}$. Given real times $t_0<t_1$ and a smooth path $z(t)=(p(t),q(t))$ in $U$ on $[t_0,t_1]$, set $Z(t)=(P(t),Q(t))=\varphi(z(t))$ and let $\gamma(t)=(z(t),Z(t))$ be the corresponding graph path. With dots denoting time derivatives, the action difference is

$$
\int_{t_0}^{t_1}\bigl(p(t)\cdot\dot q(t)-H(z(t))\bigr)\,dt
-\int_{t_0}^{t_1}\bigl(P(t)\cdot\dot Q(t)-K(Z(t))\bigr)\,dt
=S(\gamma(t_1))-S(\gamma(t_0)).
$$

The Hamiltonian terms cancel because $K(Z(t))=H(z(t))$. Evaluating the hypothesis $p\cdot dq-P\cdot dQ=dS$ on $\dot\gamma(t)$ gives

$$
p(t)\cdot\dot q(t)-P(t)\cdot\dot Q(t)=\frac{d}{dt}(S\circ\gamma)(t).
$$

Integrating from $t_0$ to $t_1$ gives

$$
\int_{t_0}^{t_1}\bigl(p(t)\cdot\dot q(t)-P(t)\cdot\dot Q(t)\bigr)\,dt
=\int_{t_0}^{t_1}\frac{d}{dt}(S\circ\gamma)(t)\,dt
=S(\gamma(t_1))-S(\gamma(t_0)).
$$

## Depends on

- [Generator of a change of phase coordinates](generator-of-a-change-of-phase-coordinates.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=254), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §8.3, p. 239, (8.42); §8.4, pp. 242–243, (8.53), (8.57)–(8.58) and the comparison of the two action integrands immediately before (8.58).
