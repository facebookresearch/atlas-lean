# The polynomial regularity structure on $\mathbb{R}^d$

For an integer $d \ge 0$ and a
scaling $\mathfrak{s} = (\mathfrak{s}_1, \dots, \mathfrak{s}_d)$ of positive integers, let the
scaled degree of a multi-index $k \in \mathbb{N}^d$ be
$|k|_{\mathfrak{s}} = \sum_{i=1}^d \mathfrak{s}_i k_i$, and write
$X^k = X_1^{k_1} \cdots X_d^{k_d}$. The polynomial regularity structure $(A, T, G)$ has:

1. the index set $A = \mathbb{N} \subset \mathbb{R}$;
2. the model space $T = \mathbb{R}[X_1, \dots, X_d]$, graded by the subspaces
   $T_n = \operatorname{span}\{X^k : |k|_{\mathfrak{s}} = n\}$, each identified with its
   coefficient vectors $(c_k)_{|k|_{\mathfrak{s}} = n}$ and normed by $\max_k |c_k|$, with unit
   $\mathbf{1} = X^0$;
3. the structure group $G = \{\Gamma_h : h \in \mathbb{R}^d\}$, where $\Gamma_h$ is the
   translation of the variables: $\Gamma_h P(X) = P(X + h)$ for every polynomial $P$, and in
   particular $\Gamma_h X^k = (X + h)^k$.

The source fixes no norm on $T_n$; the one used here is the largest absolute value of the
coefficients.

## Sources

- M. Hairer, *A theory of regularity structures*, arXiv:1303.5113v1 (2013), the version read, Section 2.2 (pp. 21–22), which is stated there for a scaling of relatively prime positive integers.
