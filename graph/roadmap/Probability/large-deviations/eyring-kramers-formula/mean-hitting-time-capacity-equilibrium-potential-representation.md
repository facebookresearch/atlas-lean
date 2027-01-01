# Representation of mean hitting times by capacities and equilibrium potentials

Let $F\in C^2(\mathbb R^d)$ and let $A,D$ be disjoint regular plates, allowing $D=\emptyset$. Let $X$ be the diffusion with formal generator $-L_\varepsilon$ for the [elliptic operator](capacity-equilibrium-potential-reversible-diffusion.md) $L_\varepsilon$, and let $\tau_A = \inf\{t > 0 : X(t) \in A\}$ and $\tau_D$ analogously, with $\inf\emptyset = \infty$. Assume that $X$ hits $A$ almost surely with finite mean hitting time from each starting point and that the Green kernels, equilibrium potentials and charges below exist. Write $E_x$ for expectation starting from $x$, $h_{A,D}$ for the [equilibrium potential](capacity-equilibrium-potential-reversible-diffusion.md) with $\lambda = 0$, $e_{B,A}$ for the [equilibrium measure](capacity-equilibrium-potential-reversible-diffusion.md) of a capacitor $(B, A)$, and $G^U$ for the Dirichlet Green function of $L_\varepsilon$ on a regular $U$ with $\lambda = 0$. Define $w_{A,D}(x) = E_x[\tau_A 1_{\tau_A < \tau_D}]$ for $x \in (A \cup D)^c$ and $w_{A,D} = 0$ on $A \cup D$, with $1$ the indicator. Then $L_\varepsilon w_{A,D} = h_{A,D}$ in $(A \cup D)^c$ with $w_{A,D} = 0$ on $A \cup D$, and $E_x[\tau_A 1_{\tau_A < \tau_D}] = \int_{(A \cup D)^c} G^{(A \cup D)^c}(x, y) h_{A,D}(y)\,dy$. When $D$ is empty, with $w_A = w_{A,\emptyset}$, $L_\varepsilon w_A = 1$ in $A^c$ with $w_A = 0$ on $A$, and $E_x \tau_A = \int_{A^c} G^{A^c}(x, y)\,dy$. For a closed ball $B_\rho(x)$ of radius $\rho > 0$ about $x$ disjoint from $A\cup D$, $\int_{\partial B_\rho(x)} e^{-F(z)/\varepsilon} E_z \tau_A\, e_{B_\rho(x),A}(dz) = \int_{A^c} e^{-F(y)/\varepsilon} h_{B_\rho(x),A}(y)\,dy$ and $\int_{\partial B_\rho(x)} e^{-F(z)/\varepsilon} E_z[\tau_A 1_{\tau_A < \tau_D}]\, e_{B_\rho(x),A \cup D}(dz) = \int_{(A \cup D)^c} e^{-F(y)/\varepsilon} h_{B_\rho(x),A \cup D}(y) h_{A,D}(y)\,dy$.

## Depends on

- [Capacity and equilibrium potential of a reversible diffusion](capacity-equilibrium-potential-reversible-diffusion.md)

## Proof depends on

None.

## Sources

- A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, Metastability in reversible diffusion processes I: sharp asymptotics for capacities and exit times, J. Eur. Math. Soc. 6 (2004), <https://doi.org/10.4171/jems/14>: Section 2, Eqs. (2.22)-(2.28).
