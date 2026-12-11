# Markov path measure with a prescribed initial law

Let $E$ be a Polish space with its Borel sigma-algebra. Let $(K_t)_{t\ge 0}$ be Markov kernels on $E$, with $K_0(x,\cdot)=\delta_x$ and $K_{s+t}=K_sK_t$. Assume that for every Borel set $A\subseteq E$, the map $(t,x)\mapsto K_t(x,A)$ is Borel on $[0,\infty)\times E$. For each Borel probability measure $\nu$ on $E$, there is a unique probability measure $P_\nu$ on $E^{[0,\infty)}$ with the coordinate sigma-algebra such that at every finite increasing list $0\le t_0<\cdots<t_m$ its law is

$$ (\nu K_{t_0})(dy_0)\,K_{t_1-t_0}(y_0,dy_1)\cdots K_{t_m-t_{m-1}}(y_{m-1},dy_m), $$

where $(\nu K_t)(A)=\int K_t(x,A)\,\nu(dx)$. Its coordinate process $X$ has initial law $\nu$ and is Markov with the given kernels for $\mathcal F_t=\sigma(X_u:0\le u\le t)$. This is an assertion for a fixed $\nu$; it assumes joint Borel measurability of the transition function, not continuity in time.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 4, §1, Theorem 1.1, p. 157](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658) (construction from the transition function and initial law; condition (1.5) is joint measurability in time and state).
