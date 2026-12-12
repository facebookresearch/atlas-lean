# Modular forms of type (k, ε) on Γ₀(N)

The modular forms of type $(k, \varepsilon)$ on $\Gamma_0(N)$ form a subspace of the modular forms of weight $k$ on $\Gamma_1(N)$, on which the Hecke operators $T_p$, $p \nmid N$, act by Deligne and Serre's formula; their eigenvectors are the nonzero forms whose $q$-coefficients satisfy the corresponding recurrence.

Let $N \ge 1$ and $k$ be integers. For a function $f$ on the upper half-plane
$\mathfrak{H} = \{z \in \mathbb{C} : \operatorname{Im}(z) > 0\}$ and
$\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{R})$, write
$(f|_k\gamma)(z) = (cz + d)^{-k} f(\gamma z)$, where $\gamma z = (az + b)/(cz + d)$. A modular form of weight $k$ on
[$\Gamma_1(N)$](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md) is a holomorphic function
$f$ on $\mathfrak{H}$ with $f|_k\gamma = f$ for every $\gamma \in \Gamma_1(N)$ that is holomorphic at every cusp.

Let $\varepsilon$ be a Dirichlet character mod $N$, that is, a homomorphism
$\varepsilon \colon (\mathbb{Z}/N\mathbb{Z})^* \to \mathbb{C}^*$, extended by $0$ to the classes not prime to $N$, with $\varepsilon(-1) = (-1)^k$. A modular form $f$ of weight $k$ on $\Gamma_1(N)$ has *type $(k, \varepsilon)$ on $\Gamma_0(N)$* if

$$f\left(\frac{az+b}{cz+d}\right) = \varepsilon(d)\,(cz+d)^k f(z) \qquad \text{for all } \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N) \text{ and } z \in \mathfrak{H},$$

where [$\Gamma_0(N)$](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md) is the group of the
matrices of $\mathrm{SL}_2(\mathbb{Z})$ with $c \equiv 0 \pmod N$ and $\varepsilon(d)$ is the value of $\varepsilon$ at
the class of $d$, which is prime to $N$.

**Theorem.**

1. Every modular form $f$ of weight $k$ on $\Gamma_1(N)$ satisfies $f(z + 1) = f(z)$ and is the sum of its $q$-expansion $f(z) = \sum_{n \ge 0} c_n q^n$, $q = e^{2\pi i z}$, and for every $\sigma \in \mathrm{SL}_2(\mathbb{Z})$ the function $f|_k\sigma$ is the sum of an expansion $\sum_{n \ge 0} c^\sigma_n q_N^n$ in powers of $q_N = e^{2\pi i z/N}$ with exponents $\ge 0$.
2. If a Dirichlet character $\varepsilon'$ mod $N$ has $\varepsilon'(-1) \ne (-1)^k$, then the only modular form of weight $k$ on $\Gamma_1(N)$ of type $(k, \varepsilon')$ is $0$.
3. The modular forms of type $(k, \varepsilon)$ form a $\mathbb{C}$-subspace $S$ of the modular forms of weight $k$ on $\Gamma_1(N)$. A form $f \in S$ is a [cusp form](../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md) of weight $k$ for $\Gamma_1(N)$ if and only if $c^\sigma_0 = 0$ for every $\sigma \in \mathrm{SL}_2(\mathbb{Z})$.
4. For every prime $p \nmid N$ there is a $\mathbb{C}$-linear endomorphism $T_p$ of $S$ that sends $f = \sum_{n \ge 0} c_n q^n$ to $f|T_p = \sum_{n \ge 0} c_{pn} q^n + \varepsilon(p)\, p^{k-1} \sum_{n \ge 0} c_n q^{pn}$; that is, the coefficient of $q^n$ in $f|T_p$ is the [Hecke coefficient](hecke-type-coefficient.md) $c_{pn} + \varepsilon(p)\, p^{k-1} c_{n/p}$ for every $n \ge 0$, where $c_{n/p} = 0$ when $p \nmid n$.
5. For a prime $p \nmid N$ and $a \in \mathbb{C}$, a form $f \in S$ is an [eigenvector](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md) of $T_p$ with eigenvalue $a$ if and only if $f \ne 0$ and $c_{pn} + \varepsilon(p)\, p^{k-1} c_{n/p} = a c_n$ for every $n \ge 0$. For numbers $a_p$, $f$ is an eigenvector of every $T_p$, $p \nmid N$, with eigenvalue $a_p$ if and only if $f \ne 0$ and $c_{pn} + \varepsilon(p)\, p^{k-1} c_{n/p} = a_p c_n$ for every prime $p \nmid N$ and every $n \ge 0$.

No normalization or cuspidality is imposed on an eigenvector.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.1, pp. 507–508, for $\Gamma_1(N)$ and
  $\Gamma_0(N)$; §1.2, p. 508, for modular forms and cusp forms of weight $k$ on a subgroup of
  $\mathbf{SL}_2(\mathbf{Z})$ containing $\Gamma(N)$; §1.3, p. 508, for the $q$-expansion of a modular form on
  $\Gamma_1(N)$; §1.5, pp. 508–509, for Dirichlet characters and forms of type $(k, \varepsilon)$ ("On appelle forme
  modulaire de type (k, ε) sur Γ₀(N) une forme modulaire f de poids k sur Γ₁(N) telle que"), and for the remark that a
  character and a weight of different parities would force $f = 0$; formula (1.6.1), p. 509, for $T_p$, $p \nmid N$;
  Théorème 4.1, p. 513, and Proposition 5.1, p. 518, whose eigenvectors $f$ are "non identiquement nulle".
