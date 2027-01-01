# Exponential bit length for degree-two certificates in the repeated-squaring example

For $n\ge1$, let (K) consist of the equations $x_i^2=x_i$ and $2x_i y_i=y_i$ for $1\le i\le n$, $y_i^2=y_{i+1}$ for $1\le i<n$, and $y_n^2=0$. Add the box constraints $1-x_i^2\ge0$ and $1-y_i^2\ge0$ for every $i$. The $2n$ variables are real; (K) does not impose $y_i^2=y_i$. Set $p_n=\sum_{i=1}^n x_i-2y_1$.

**Theorem (O’Donnell, Theorem 1).** There is a degree-two sum-of-squares proof of $p_n\ge0$. Yet even for the weaker bound $p_n\ge-1/100$, the minimum bit complexity of a degree-two proof is $\Theta(2^n)$ as $n$ grows. Coefficients are written explicitly in binary, not as circuits for computing them. This concerns the least size needed, not an upper bound on every proof or the time to find one.

## Depends on

- [Sum-of-squares certificates for equations and inequalities](../algebraic-and-semialgebraic-proof-systems/sum-of-squares-certificate-of-nonnegativity.md). At degree two the squared polynomials are affine and multipliers of the quadratic constraints are constant.

## Proof depends on

- [Degree-two certificate for the repeated-squaring example](repeated-squaring-degree-two-certificate.md)
- [Degree-two certificates for the repeated-squaring example need exponentially many bits](repeated-squaring-degree-two-lower-bound.md)

- Prove that $p_n$ equals $\sum_{i=1}^n (x_i - 2^{2^{i-1}} y_i)^2$ modulo the equations of (K) (O'Donnell, 2017, §2).
- Prove that this representation, written with its coefficients in binary, has bit length $O(2^n)$ (stated without proof in O'Donnell, 2017, Theorem 1).
- Prove that in any representation of $p_n + \epsilon$ as a sum $\sum_j \bigl(c_j + \sum_{i=1}^n (a_{ij} x_i + b_{ij} y_i)\bigr)^2$ of squares of affine forms plus nonnegative multiples of the box constraints modulo (K), the sum of squares can be written with one index per square: there are real constants $c_{ij}$ such that it equals $\sum_{i,j} (a_{ij} x_i + b_{ij} y_i + c_{ij})^2$ as a polynomial, and the multipliers of the box constraints stay the same. The constants are chosen for the whole sum, not square by square: copying $c_j$ into every part, or splitting it evenly, in general changes the constant term. Neither (K) nor the box constraints nor $p_n$ contains a product of variables with different indices, so the spans $W_i$ of the two vectors $(a_{ij})_j$ and $(b_{ij})_j$ are pairwise orthogonal. Take for $(c_{ij})_j$ the orthogonal projection of $(c_j)_j$ onto $W_i$, and add to $(c_{1j})_j$ the part of $(c_j)_j$ that is orthogonal to every $W_i$ (O'Donnell, 2017, §§2.1–2.2, uses this form of the squares without giving the constants).
- Define, for such a representation with squares $(a_{ij} x_i + b_{ij} y_i + c_{ij})^2$, the norms $A_i = (\sum_j a_{ij}^2)^{1/2}$, $B_i = (\sum_j b_{ij}^2)^{1/2}$ and $C_i = (\sum_j c_{ij}^2)^{1/2}$ (O'Donnell, 2017, §§2–2.1).
- Define the inner products $M_i = \sum_j a_{ij} b_{ij}$, $U_i = \sum_j a_{ij} c_{ij}$ and $V_i = \sum_j b_{ij} c_{ij}$ (O'Donnell, 2017, §§2–2.1).
- Prove the Cauchy–Schwarz bounds $|M_i| \le A_i B_i$, $|U_i| \le A_i C_i$ and $|V_i| \le B_i C_i$ (O'Donnell, 2017, §2.1).
- Prove that, with multipliers $D_i, E_i \ge 0$ of $1 - x_i^2$ and $1 - y_i^2$, equating coefficients modulo (K) gives $\epsilon = \sum_i (C_i^2 + D_i + E_i)$, $A_i^2 + 2U_i - D_i = 1$, $M_1 + 2V_1 = -2$ and $M_{i+1} + 2V_{i+1} = -B_i^2 + E_i$ (O'Donnell, 2017, §2.2).
- Prove that if $\epsilon \le 1/100$ then $A_i \le 1.2$ for every $i$ (O'Donnell, 2017, §2.2).
- Prove that if $\epsilon \le 1/100$ then $1.4 B_1 \ge 2$ and $1.4 B_{i+1} \ge B_i^2 - 0.01$ for $1 \le i < n$ (O'Donnell, 2017, §2.2).
- Prove that these inequalities force $B_n \ge 1.41\,((10/7)/1.41)^{2^{n-1}}$ (not covered in O'Donnell, 2017, §2.2).
- Prove that in a rational Gram certificate $v^{\mathsf T} H v$ with $v = (1, x_1, \dots, x_n, y_1, \dots, y_n)$, $H \succeq 0$ and rational constant multipliers, the entry $H_{y_n, y_n}$ equals $B_n^2$ for any decomposition of $v^{\mathsf T} H v$ into squares of affine forms (not covered in O'Donnell, 2017, §2.2).
- Prove that the entry $H_{y_n, y_n}$, written as a reduced fraction with positive denominator, needs $\Omega(2^n)$ bits in its numerator (not covered in O'Donnell, 2017, §2.2).
- Prove that at fixed $n$ adding $(T y_n)^2$ to a certificate and subtracting $T^2 y_n^2$ through the constraint $y_n^2 = 0$ leaves the represented polynomial unchanged (not covered in O'Donnell, 2017, §2.2).

## Sources

- R. O’Donnell, [“SOS is not obviously automatizable, even approximately”](https://doi.org/10.4230/LIPIcs.ITCS.2017.59), ITCS 2017, §2, system (K) and the explicit proof, pp. 59:3–4; §§2.1–2.2, inequalities (7)–(8) and Theorem 1, pp. 59:5–6.
