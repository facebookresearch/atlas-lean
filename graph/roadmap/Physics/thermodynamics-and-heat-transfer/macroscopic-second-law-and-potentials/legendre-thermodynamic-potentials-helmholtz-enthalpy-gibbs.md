# Legendre-transform thermodynamic potentials: Helmholtz energy, enthalpy and Gibbs energy

Taking partial Legendre–Fenchel transforms of the convex internal energy $U(S, V, N)$ with respect to entropy $S$ and volume $V$ defines the Helmholtz free energy $F(T, V, N)$, enthalpy $H(S, P, N)$, and Gibbs free energy $G(T, P, N)$ with exact first-order differential identities.

Let $D \subseteq \mathbb{R}^3$ be a nonempty open convex set of states $(S, V, N)$, with $V > 0$ and $N > 0$ at every state of $D$, and let $U : \mathbb{R}^3 \to \mathbb{R}$, the internal-energy fundamental relation of a simple single-component system, be convex and differentiable on $D$. Let

$$
T = \Big(\frac{\partial U}{\partial S}\Big)_{V,N}, \qquad P = -\Big(\frac{\partial U}{\partial V}\Big)_{S,N}, \qquad \mu = \Big(\frac{\partial U}{\partial N}\Big)_{S,V},
$$

each a partial derivative in one coordinate with the other two held fixed, and assume $T > 0$ and $P > 0$ on $D$. In the physics sign convention for partial Legendre–Fenchel transforms, define the potentials as extended real numbers, infima over the admissible slices of $D$ (an empty infimum is $+\infty$):

$$
\begin{aligned}
F(T, V, N) &= \inf\{U(s, V, N) - T s : (s, V, N) \in D\} &&\text{(Helmholtz free energy)},\\
H(S, P, N) &= \inf\{U(S, v, N) + P v : (S, v, N) \in D\} &&\text{(enthalpy)},\\
G(T, P, N) &= \inf\{U(s, v, N) - T s + P v : (s, v, N) \in D\} &&\text{(Gibbs free energy)}.
\end{aligned}
$$

Then:

1. **Values at the conjugate arguments.** At every state $x = (S, V, N) \in D$,
    $F(T(x), V, N) = U(x) - T(x)\,S$, $H(S, P(x), N) = U(x) + P(x)\,V$ and $G(T(x), P(x), N) = U(x) - T(x)\,S + P(x)\,V$.
2. **First law.** Along a curve of states $r \mapsto (S(r), V(r), N(r))$, differentiable at $r = t$ with state in $D$ there,
    $U' = T S' - P V' + \mu N'$ at $t$.
3. **Differentials.** If moreover $T$ and $P$ along the curve have derivatives $T'$ and $P'$ at $t$, then, at $t$,

    $$
    F' = -S\,T' - P\,V' + \mu\,N', \qquad H' = T\,S' + V\,P' + \mu\,N', \qquad G' = -S\,T' + V\,P' + \mu\,N',
    $$

    for $F(T, V, N)$, $H(S, P, N)$ and $G(T, P, N)$ evaluated along the curve.
4. **Unique minimizers and inverse transforms.** If for every $N$ the slice $(s, v) \mapsto U(s, v, N)$ is strictly convex and $C^2$ on $\{(s, v) : (s, v, N) \in D\}$, then at every state $x = (S, V, N) \in D$ the infima defining $F(T(x), V, N)$, $H(S, P(x), N)$ and $G(T(x), P(x), N)$ are attained exactly at $s = S$, $v = V$ and $(s, v) = (S, V)$, respectively, and

    $$
    U(x) = \sup_t\big(F(t, V, N) + t S\big) = \sup_p\big(H(S, p, N) - p V\big) = \sup_{t, p}\big(G(t, p, N) + t S - p V\big).
    $$

## Related topics

- [Helmholtz Energy](helmholtz-energy.md): the Helmholtz free energy $F(T, V, N)$ as the extended-real infimum of $U(s, V, N) - T s$ over the admissible $s$.
- [Enthalpy Energy](enthalpy-energy.md): the enthalpy $H(S, P, N)$ as the extended-real infimum of $U(S, v, N) + P v$ over the admissible $v$.
- [Gibbs Energy](gibbs-energy.md): the Gibbs free energy $G(T, P, N)$ as the extended-real infimum of $U(s, v, N) - T s + P v$ over the admissible $(s, v)$.

## Sources

- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 5, Sections 5.1–5.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
- R. K. P. Zia, E. F. Redish and S. R. McKay, "Making sense of the Legendre transform", *American Journal of Physics* 77, 614–622 (2009), [doi.org](https://doi.org/10.1119/1.3119512), Section VI (the Legendre sign conventions and the two-variable energy identities).

The sources give the thermodynamic background and the sign conventions; the formulation above, with infima over admissible slices in the extended reals, derivatives along curves of states with varying amount, and the inverse identities without an invertible-Hessian assumption, is derived here.
