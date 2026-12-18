# A non-vanishing substitution of power series

Let $R$ be an infinite commutative integral domain, $d \ge 1$, and let
$\alpha_1, \dots, \alpha_d \in R[[\xi_1, \dots, \xi_d]]$ be formal power series, not all zero. Then there are formal
power series $\varphi_1, \dots, \varphi_d \in R[[\xi]]$ in one variable $\xi$, without constant term, such that

$$\sum_{i=1}^d \alpha_i(\varphi_1, \dots, \varphi_d) \, \varphi_i' \ne 0 \quad \text{in } R[[\xi]],$$

where $\varphi_i'$ is the formal derivative of $\varphi_i$ with respect to $\xi$. The $\varphi_i$ can be taken of the
form $a_i \xi + b_i \xi^2$ with $a_i, b_i \in R$.

## Proof depends on

- that a nonzero polynomial in finitely many variables over an infinite integral domain takes a nonzero value
  (Mathlib's `MvPolynomial.funext`), applied, for the least $r$ at which some homogeneous part $\alpha_{i,r}$ of
  degree $r$ of an $\alpha_i$ is nonzero, to $\sum_i \xi_i \alpha_{i,r}$, to $\sum_i \xi_i \alpha_{i,r+1}$ and to the
  $\alpha_{j,r}$

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: Lemme 5 and its proof, 3.7, pp. 392–393, which
  takes the $\varphi_i$ of the form $a_i \xi + b_i \xi^2$ with $a_i, b_i \in R$.
