# King: additivity for unital qubit channels

King proved that for a unital qubit channel tensored with an arbitrary channel, the maximal output $p$-norm is multiplicative for every $p \ge 1$ and the minimal output entropy and Holevo capacity are additive, so the classical capacity of a unital qubit channel equals its Holevo capacity.

**Theorem (King, 2002).** Let $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$ be a unital qubit channel, that is, a completely positive trace-preserving map with $\Phi(I) = I$, and let $\Omega : M_m(\mathbb{C}) \to M_{m'}(\mathbb{C})$ be an arbitrary channel between finite-dimensional matrix algebras ($m, m' \ge 1$). For a channel $\Psi$ write $\nu_p(\Psi) = \max_{\rho} \lVert \Psi(\rho) \rVert_p$ for the maximal output Schatten $p$-norm, $S_{\min}(\Psi) = \min_{\rho} S(\Psi(\rho))$ for the minimal output von Neumann entropy, and $\chi(\Psi)$ for the Holevo capacity, the maximum over finite ensembles $\{p_i, \rho_i\}$ of $S(\sum_i p_i \Psi(\rho_i)) - \sum_i p_i S(\Psi(\rho_i))$, all maxima and minima being over density matrices. Then:

1. $\nu_p(\Phi \otimes \Omega) = \nu_p(\Phi)\, \nu_p(\Omega)$ for every real $p \ge 1$;
2. $S_{\min}(\Phi \otimes \Omega) = S_{\min}(\Phi) + S_{\min}(\Omega)$;
3. $\chi(\Phi \otimes \Omega) = \chi(\Phi) + \chi(\Omega)$.

Consequently, taking $\Omega = \Phi^{\otimes (n-1)}$ inductively, $\chi(\Phi^{\otimes n}) = n\, \chi(\Phi)$ for all $n \ge 1$, and the classical capacity of $\Phi$ (the regularized Holevo capacity) equals $\chi(\Phi) = \log 2 - S_{\min}(\Phi)$, with entropies in the same logarithm base.

## Expansion

Up to unitary pre- and post-processing, which change none of the quantities involved, every unital qubit channel acts diagonally in the Pauli basis: in Bloch coordinates it maps $\frac12(I + w \cdot \sigma)$ to $\frac12(I + \Lambda w)$ with $\Lambda = \mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$ satisfying the Fujiwara–Algoet conditions $\lvert \lambda_1 \pm \lambda_2 \rvert \le \lvert 1 \pm \lambda_3 \rvert$. King writes $\Phi \otimes \Omega$ applied to a bipartite state in a $2 \times 2$ block form, and uses the Lieb–Thirring inequality together with a convexity argument over the parameters $\lambda_i$ to bound $\lVert (\Phi \otimes \Omega)(\rho) \rVert_p$ by $\nu_p(\Phi) \nu_p(\Omega)$; the reverse inequality follows from product inputs. Since $\nu_p(\Psi)$ equals $1$ at $p = 1$, differentiating $\log \nu_p$ at $p = 1$ turns multiplicativity into additivity of minimal output entropy. Holevo capacity additivity follows from a strengthened statement, additivity of a minimal conditional output entropy, combined with the fact that a unital qubit channel maps the maximally mixed state to itself, so the average output entropy of an optimal ensemble is $\log 2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Schatten $p$-norms of matrices, the Lieb–Thirring trace inequality, and the derivative of $\log \lVert X \rVert_p$ at $p = 1$ for density matrices.
- The Bloch-sphere (Pauli-diagonal) normal form of unital qubit channels and its complete-positivity conditions.
- Holevo capacity and its relation to minimal output entropy for unital channels.

## Depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)

## Proof depends on

- [Holevo capacity and regularized classical capacity of a quantum channel](holevo-capacity-and-regularized-classical-capacity.md)
- [Holevo–Schumacher–Westmoreland (HSW) classical capacity theorem](holevo-schumacher-westmoreland-classical-capacity-theorem.md)

## Sources

- C. King, "Additivity for unital qubit channels", *Journal of Mathematical Physics* 43 (2002), 4641–4653, [https://doi.org/10.1063/1.1500791](https://doi.org/10.1063/1.1500791) (main theorems: multiplicativity of the maximal output $p$-norm for all $p \ge 1$, and additivity of minimal output entropy and Holevo capacity, for a unital qubit channel tensored with an arbitrary channel).
