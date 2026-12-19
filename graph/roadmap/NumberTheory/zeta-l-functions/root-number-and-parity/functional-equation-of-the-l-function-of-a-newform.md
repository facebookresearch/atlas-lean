# Functional equation of the $L$-function of a newform

Let $N \ge 1$ and let $f$ be a cusp form of weight $2$ on $\Gamma_0(N)$ that is an eigenform of the
[Fricke involution](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-involution-on-weight-two-cusp-forms.md),
$f \mid_2 W_N = \varepsilon f$ for some $\varepsilon \in \mathbb{C}$, and let $\Lambda(f, s) = N^{s/2} \int_0^\infty f(it) t^{s-1} \, dt$ as in the
[Mellin transform page](../../modular-forms-q-series/modular-forms/petersson-inner-product-and-l-functions/l-functions-of-modular-forms/mellin-transform-of-a-weight-two-cusp-form.md). Then the integral converges absolutely for every
$s \in \mathbb{C}$ and defines an entire function, which agrees with $(2\pi)^{-s}\Gamma(s)N^{s/2}L(f, s)$ where the
Dirichlet series converges absolutely, and

$$\Lambda(f, s) = -\varepsilon \, \Lambda(f, 2 - s) \qquad (s \in \mathbb{C}).$$

In terms of the root number $w = -\varepsilon$, this reads $\Lambda(f, 2 - s) = w \, \Lambda(f, s)$.

Since $W_N$ is an involution on $S_2(\Gamma_0(N))$
([the Fricke map is an involution in weight $2$](../../modular-forms-q-series/modular-forms/hecke-theory-eisenstein-series-newforms-congruences/the-fricke-involution-on-modular-forms-of-level/fricke-fricke-two.md)),
$\varepsilon^2 = 1$ unless $f = 0$; a newform is an example, by the [Fricke eigenvalue](fricke-eigenvalue-of-a-newform.md) page.

Proof outline (worked out here, as Darmon's Exercise 9 asks): $f \mid_2 W_N = \varepsilon f$ gives
$f(i/(Nt)) = -\varepsilon N t^2 f(it)$ for $t > 0$; splitting $\int_0^\infty$ at $t = N^{-1/2}$ and substituting
$t \mapsto 1/(Nt)$ on $(0, N^{-1/2})$ writes $\Lambda(f, s)$ as
$\int_{N^{-1/2}}^\infty f(it) \bigl(N^{s/2} t^{s-1} - \varepsilon N^{1-s/2} t^{1-s}\bigr) \, dt$, which converges for every
$s$ because $f(it)$ decays exponentially as $t \to \infty$, and which is visibly multiplied by $-\varepsilon$ under
$s \mapsto 2 - s$. Only $f \mid_2 W_N = \varepsilon f$ is used, so the statement holds for every Fricke eigenform;
Darmon states it for newforms.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: (2.14), p. 18, where Darmon attributes to Hecke, with a pointer to Exercise 9, the
  functional equation $\Lambda(f, s) = -\Lambda(w_N(f), 2 - s) = -\varepsilon\Lambda(f, 2 - s)$ of $L(f, s)$; and
  Exercise 9 of Chapter 2, p. 27, which asks for a proof of (2.14).
- B. H. Gross, *Kolyvagin's work on modular elliptic curves*, in *L-functions and arithmetic* (Durham, 1989),
  London Math. Soc. Lecture Note Ser. 153, Cambridge Univ. Press, 1991, 235–256: (5.2) and the sentence after it, p. 243.
