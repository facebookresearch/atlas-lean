# Primitive forms of type (k, ε) on Γ₀(N)

Let $N \ge 1$, let $k$ be an integer and $\varepsilon$ a Dirichlet character mod $N$. Write $S_k(\Gamma_1(N))$ for the
space of cusp forms of weight $k$ on $\Gamma_1(N)$, and $S_k(N, \varepsilon)$ for its subspace of cusp forms of
[type $(k, \varepsilon)$ on $\Gamma_0(N)$](../../modular-forms-of-type-k-epsilon.md), the $f$ with
$f((az + b)/(cz + d)) = \varepsilon(d)\, (cz + d)^k f(z)$ for every $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)$.
Write $f = \sum_{n \ge 1} a_n q^n$, $q = e^{2\pi i z}$, for the $q$-expansion of $f \in S_k(\Gamma_1(N))$, and
$(f|_k\gamma)(z) = (cz + d)^{-k} f(\gamma z)$ for $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$.

For a divisor $M \ne N$ of $N$ such that $\varepsilon$ is induced by a Dirichlet character $\varepsilon_M$ mod $M$, that
is, $\varepsilon(d) = \varepsilon_M(d \bmod M)$ for $d$ prime to $N$, for $g \in S_k(M, \varepsilon_M)$ and for $d \ge 1$
with $Md \mid N$, the function $z \mapsto d^{k-1} g(dz)$, which is $g|_k \begin{pmatrix} d & 0 \\ 0 & 1 \end{pmatrix}$, is a cusp
form of weight $k$ on $\Gamma_1(N)$. The space of old forms $S_k(N, \varepsilon)^{\mathrm{old}}$ is the subspace of
$S_k(\Gamma_1(N))$ spanned by these forms for all such $M$, $\varepsilon_M$, $g$ and $d$.

The Petersson inner product on $S_k(\Gamma_1(N))$ is

$$\langle f, g \rangle = \sum_{r \in \Gamma_1(N) \backslash \mathrm{SL}_2(\mathbb{Z})} \int_{\mathcal{D}} (f|_k r)(z)\, \overline{(g|_k r)(z)}\, y^k \, \frac{dx\, dy}{y^2},$$

where $z = x + iy$, $\mathcal{D} = \{z : |z| \ge 1,\ |x| \le 1/2\}$ is the standard fundamental domain of
$\mathrm{SL}_2(\mathbb{Z})$ in the upper half-plane, and the finite sum runs over the right cosets $\Gamma_1(N) r$, with one
representative $r$ of each. The space of new forms $S_k(N, \varepsilon)^{\mathrm{new}}$ is the set of the
$f \in S_k(N, \varepsilon)$ with $\langle f, h \rangle = 0$ for every $h \in S_k(N, \varepsilon)^{\mathrm{old}}$.

A **primitive form** (normalized newform) of type $(k, \varepsilon)$ on $\Gamma_0(N)$ is a nonzero
$f = \sum_{n \ge 1} a_n q^n$ in $S_k(N, \varepsilon)^{\mathrm{new}}$ that is an eigenvector of the Hecke operator $T_p$ for each
prime $p \nmid N$, given on $q$-expansions by Deligne and Serre's formula (1.6.1): for each prime $p \nmid N$ there is
$\lambda_p$ with

$$a_{pn} + \varepsilon(p)\, p^{k-1} a_{n/p} = \lambda_p\, a_n \qquad (n \ge 0,\ a_{n/p} = 0 \text{ if } p \nmid n);$$

and $f$ is normalized by $a_1 = 1$.

No parity condition is imposed on $k$ and $\varepsilon$: if $\varepsilon(-1) \ne (-1)^k$, the transformation law for
$-1 \in \Gamma_0(N)$, $f = \varepsilon(-1)(-1)^k f$, gives $S_k(N, \varepsilon) = 0$, and there is no primitive form.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §1.7, p. 509 ("On renvoie à [2] (dans le cas ε = 1) et à
  [6], [12], [13] (dans le cas général) pour la définition des formes paraboliques primitives (« newforms ») de type (k, ε)
  sur Γ₀(N). Si f = Σ aₙ qⁿ est une telle forme, on a a₁ = 1"); formula (1.6.1), p. 509, for $T_p$.
