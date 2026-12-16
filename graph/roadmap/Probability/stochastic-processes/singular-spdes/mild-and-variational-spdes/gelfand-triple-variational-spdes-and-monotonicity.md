# Variational SPDEs on a Gelfand triple (Krylov–Rozovskii theorem)

On a Gelfand triple $V \hookrightarrow H \hookrightarrow V^*$, a nonlinear SPDE whose drift and diffusion operators satisfy hemicontinuity, weak monotonicity, coercivity, and polynomial growth admits a unique global variational solution with continuous $H$-valued paths.

Let $(V, \|\cdot\|_V)$ be a reflexive separable Banach space densely and continuously embedded in a separable Hilbert space $(H, \langle \cdot, \cdot \rangle_H)$, forming the **Gelfand triple** $V \hookrightarrow H \equiv H^* \hookrightarrow V^*$ with duality pairing ${}_{V^*}\langle \cdot, \cdot \rangle_V$. Let $(W_t)_{t \in [0, T]}$ be a cylindrical Wiener process on $U$, and let $A : [0, T] \times V \times \Omega \to V^*$ and $B : [0, T] \times V \times \Omega \to L_2(U_0, H)$ be progressively measurable. Fix $\alpha > 1$ and assume there exist constants $c_1, c_2, c_3 > 0$ and nonnegative $f \in L^1([0, T] \times \Omega)$ such that for all $u, v \in V$:

1. *(Hemicontinuity.)* $\lambda \mapsto {}_{V^*}\langle A(t, u + \lambda v), w \rangle_V$ is continuous on $\mathbb{R}$ for every $w \in V$;
2. *(Monotonicity.)* $2\,{}_{V^*}\langle A(t, u) - A(t, v), u - v \rangle_V + \|B(t, u) - B(t, v)\|_{L_2(U_0, H)}^2 \le c_1 \|u - v\|_H^2$;
3. *(Coercivity.)* $2\,{}_{V^*}\langle A(t, v), v \rangle_V + \|B(t, v)\|_{L_2(U_0, H)}^2 + c_2 \|v\|_V^\alpha \le c_1 \|v\|_H^2 + f(t)$;
4. *(Growth.)* $\|A(t, v)\|_{V^*}^{\alpha/(\alpha - 1)} \le c_3(\|v\|_V^\alpha + f(t))$.

**Theorem (Krylov–Rozovskii variational well-posedness).** For every $\mathcal{F}_0$-measurable $X_0 \in L^2(\Omega; H)$, there exists a unique continuous $H$-valued adapted process $X \in L^\alpha([0, T] \times \Omega; V) \cap L^2(\Omega; C([0, T], H))$ solving

$$
X_t = X_0 + \int_0^t A(s, X_s)\, ds + \int_0^t B(s, X_s)\, dW_s \qquad \text{in } V^*,\quad t \in [0, T],
$$

and satisfying the variational Itô energy identity $\|X_t\|_H^2 = \|X_0\|_H^2 + \int_0^t (2\,{}_{V^*}\langle A(s, X_s), X_s \rangle_V + \|B(s, X_s)\|_{L_2}^2)\,ds + 2\int_0^t \langle X_s, B(s, X_s)\,dW_s \rangle_H$.

## Depends on

- [Hilbert-space stochastic integral, Itô isometry, and Burkholder–Davis–Gundy inequality](hilbert-space-ito-isometry-and-bdg-inequality.md)
- [Positive operator on a real or complex inner product space](../../../../Analysis/operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Proof depends on

- [Hilbert-space stochastic integral, Itô isometry, and Burkholder–Davis–Gundy inequality](hilbert-space-ito-isometry-and-bdg-inequality.md)
- [Positive operator on a real or complex inner product space](../../../../Analysis/operator-theory/bounded-operators/operators-on-hilbert-space/positive-operators-on-hilbert-spaces/positive-operator-hilbert.md)

## Sources

- W. Liu and M. Röckner, *Stochastic Partial Differential Equations: An Introduction*, Universitext, Springer (2015), Chapter 4, Theorem 4.2.4, [Springer](https://doi.org/10.1007/978-3-319-22354-4).
- N. V. Krylov and B. L. Rozovskii, *Stochastic evolution equations*, J. Soviet Math. 16 (1981), 1233–1277, Chapter 2, Theorem 2.1, [Springer](https://doi.org/10.1007/BF01084893).
