# An integral model of a Hecke eigenform of weight one, with its Galois conjugates

Assume
the integral structure `ModularForm.HasIntegralStructureGamma1 N 1`. Let $f \ne 0$ be a modular
form of type $(1, \varepsilon)$ on $\Gamma_0(N)$ which is an eigenform of the Hecke operators
$T_p$, $p \nmid N$, with eigenvalues $a(p)$, in the form of its $q$-coefficients
$a_{pn} + \varepsilon(p)\,a_{n/p} = a(p)\,a_n$. Then there are a number field $K$ with an
embedding $\sigma : K \to \mathbb{C}$, integers $a'(p)$ and $\varepsilon'(d)$ of $K$ with
$\sigma(a'(p)) = a(p)$ and $\sigma(\varepsilon'(d)) = \varepsilon(d)$, integers $b(n)$ of $K$, and
a nonzero modular form $g$ of type $(1, \varepsilon)$, with the same eigenvalues $a(p)$, whose
$q$-coefficients are $\sigma(b(n))$; and for every embedding $\tau : K \to \mathbb{C}$ there is a
nonzero eigenform $g_\tau$ of type $(1, \tau \circ \varepsilon')$ with eigenvalues $\tau(a'(p))$
and $q$-coefficients $\tau(b(n))$, the conjugate of $g$ by $\tau$. The forms
$g$ and $g_\tau$ are cusp forms if $f$ is one. A nonzero multiple of $f$ itself need not have
integral coefficients: $f$ may be $h(z) + \pi\,h(dz)$ for a newform $h$.

This is the weight-one case of `exists_integral_eigenform`: the $a(p)$ and $\varepsilon(d)$ lie in
a number field $K$, and if $f = \sum c_i \ell_i$ with integral $\ell_i$, then
$g = \sum \lambda(c_i)\ell_i$ and $g_\tau = \sum \tau(\lambda(c_i))\ell_i$ for a suitable
$K$-linear $\lambda : \mathbb{C} \to K$.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Proposition 2.7, (2.7.2)–(2.7.4), and its proof, p. 512.
