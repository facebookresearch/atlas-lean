# Harmonicity and uniform regularity of discrete holomorphic functions on isoradial graphs

On uniformly non-degenerate isoradial graphs of mesh $\delta > 0$, discrete holomorphic functions restrict to discrete harmonic functions on both $G$ and $G^*$ and satisfy uniform interior gradient and boundary Beurling estimates independent of $\delta$.

Let $G$ be a $\delta$-isoradial graph ($\delta > 0$) satisfying the bounded-angles condition $\theta_e \in [\eta, \pi/2 - \eta]$ for a fixed $\eta \in (0, \pi/4]$.

1. **Primal and dual harmonicity:** If $F : V(\diamondsuit(G)) \to \mathbb{C}$ is discrete holomorphic on every rhombus incident to an interior vertex $v \in V(G)$ (respectively $u \in V(G^*)$), then $F|_{V(G)}$ is discrete harmonic at $v$ with conductances $\tan\theta_e$ (respectively $F|_{V(G^*)}$ is discrete harmonic at $u$ with conductances $\cot\theta_e$).

2. **Uniform interior gradient and precompactness:** There exists a constant $C = C(\eta) > 0$, independent of $\delta$ and the graph, such that for every ball $B(z_0, R)$ ($R \ge 2\delta$) contained in the domain of discrete harmonicity of a function $h$ on $V(G)$ (or $V(G^*)$),

$$
\max_{v \sim v' \text{ in } B(z_0, R/2)} \frac{|h(v') - h(v)|}{|v' - v|} \le \frac{C(\eta)}{R} \max_{w \in B(z_0, R)} |h(w)|.
$$

Consequently, uniformly bounded families of discrete harmonic or discrete holomorphic functions on domains $\Omega_\delta \to \Omega$ are equicontinuous and precompact in the topology of uniform convergence on compact subsets of $\Omega$, and every subsequential limit is harmonic or holomorphic respectively.

3. **Weak Beurling boundary estimate:** There exist constants $C_1(\eta), \alpha(\eta) > 0$ such that if $\Omega_\delta$ is a discrete domain on $G$ whose boundary $\partial\Omega_\delta$ contains a connected component meeting both $\overline{B(v, r)}$ and $\mathbb{C} \setminus B(v, R)$ (where $v \in \Omega_\delta$ and $0 < r \le R$), then the probability that the simple random walk on $G$ with conductances $\tan\theta_e$ started at $v$ exits $B(v, R)$ before hitting $\partial\Omega_\delta$ is at most $C_1(\eta)(r/R)^{\alpha(\eta)}$.

## Depends on

- [Discrete harmonic and discrete holomorphic functions on isoradial graphs](discrete-harmonic-and-holomorphic-functions-on-isoradial-graphs.md)

## Proof depends on

- [Discrete harmonic and discrete holomorphic functions on isoradial graphs](discrete-harmonic-and-holomorphic-functions-on-isoradial-graphs.md)

## Sources

- D. Chelkak and S. Smirnov, *Discrete complex analysis on isoradial graphs*, Adv. Math. 228 (2011), 1590–1630, [ScienceDirect](https://doi.org/10.1016/j.aim.2011.06.025), Proposition 2.2, Proposition 2.11, Theorem 2.13, and Theorem 2.21.
