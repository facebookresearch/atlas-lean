# Lubin–Tate extensions

Let $K$ be a non-archimedean local field with ring of integers $A$, maximal ideal $\mathfrak{m}$ and uniformizer
$\pi$, let $q$ be the number of elements of the residue field, and fix an algebraic closure $K^{\mathrm{al}}$ of
$K$, with the absolute value extending that of $K$. Let $f$ be in the set $\mathcal{F}_\pi$ of power series
$f \in A[[X]]$ with $f(X) = \pi X + (\text{terms of degree} \ge 2)$ and $f(X) \equiv X^q \pmod{\pi}$, with
[Lubin–Tate formal group law](lubin-tate-formal-group-laws.md) $F_f$ and
[endomorphisms](endomorphisms-of-a-lubin-tate-formal-group-law.md) $[a]_f$, $a \in A$. The elements
$\alpha \in K^{\mathrm{al}}$ with $|\alpha| < 1$ form an $A$-module $\Lambda_f$ with addition
$\alpha + \beta = F_f(\alpha, \beta)$ and $a \cdot \alpha = [a]_f(\alpha)$; for $n \ge 1$ let $\Lambda_n$ be its
submodule of elements killed by $[\pi^n]_f$, and $K_{\pi,n} = K[\Lambda_n]$ the subfield of $K^{\mathrm{al}}$
generated over $K$ by $\Lambda_n$. Then for every $n \ge 1$:

1. $K_{\pi,n}/K$ is totally ramified of degree $(q - 1) q^{n-1}$;
2. the action of $A$ on $\Lambda_n$ defines an isomorphism $(A/\mathfrak{m}^n)^\times \to \mathrm{Gal}(K_{\pi,n}/K)$; in
   particular $K_{\pi,n}/K$ is abelian;
3. $\pi$ is a norm from $K_{\pi,n}$.

## Proof

Milne's proof (Theorem I.3.6, with Proposition I.3.4 and Lemma I.3.5). An isomorphism of Lubin–Tate formal
group laws induces an isomorphism of the modules $\Lambda_n$, so one may take $f$ a polynomial of the form
$\pi T + \dots + T^q$. Then $\Lambda_n$ is the set of roots of the $n$-fold composite $f^{(n)}$, and it is an
$A$-module isomorphic to $A/\mathfrak{m}^n$ (Proposition I.3.4), so that
$\operatorname{End}_A(\Lambda_n) \cong A/\mathfrak{m}^n$. Choose a nonzero root $\lambda_1$ of $f$ and, inductively, a root
$\lambda_n$ of $f(T) - \lambda_{n-1}$. In the tower $K[\lambda_n] \supseteq K[\lambda_{n-1}] \supseteq \dots \supseteq K[\lambda_1] \supseteq K$
each step is Eisenstein, of degree $q$ except the last, of degree $q - 1$; so $K[\lambda_n]/K$ is totally ramified
of degree $(q - 1) q^{n-1}$. Since $K_{\pi,n}$ is the splitting field of $f^{(n)}$, every element of
$\mathrm{Gal}(K_{\pi,n}/K)$ permutes $\Lambda_n$, and by Lemma I.3.5 (a Galois automorphism commutes with every power
series with coefficients in $A$ evaluated in the maximal ideal) it does so as an $A$-module automorphism. This gives
an injection of $\mathrm{Gal}(K_{\pi,n}/K)$ into $(A/\mathfrak{m}^n)^\times$, and the chain
$(q - 1) q^{n-1} \ge |\mathrm{Gal}(K_{\pi,n}/K)| = [K_{\pi,n} : K] \ge [K[\lambda_n] : K] = (q - 1) q^{n-1}$ forces equality throughout,
proving 1 and 2 and $K_{\pi,n} = K[\lambda_n]$. For 3, the polynomial $f^{[n]} = (f/T) \circ f \circ \dots \circ f$ ($n$
factors) is monic of degree $(q - 1) q^{n-1}$ with $f^{[n]}(\lambda_n) = 0$, so it is the minimal polynomial of
$\lambda_n$ over $K$, and its constant term $\pi$ gives $\mathrm{Nm}_{K[\lambda_n]/K}(\lambda_n) = (-1)^{(q-1)q^{n-1}} \pi = \pi$
unless $q = 2$ and $n = 1$, in which case $K[\lambda_1] = K$.

## Depends on

- [Lubin–Tate formal group laws](lubin-tate-formal-group-laws.md)
- [Endomorphisms of a Lubin–Tate formal group law](endomorphisms-of-a-lubin-tate-formal-group-law.md)

## Proof depends on

- [Lubin–Tate formal group laws](lubin-tate-formal-group-laws.md)
- [Endomorphisms of a Lubin–Tate formal group law](endomorphisms-of-a-lubin-tate-formal-group-law.md)

## Sources

- J. S. Milne, *Class Field Theory*, version 4.03 (2020),
  <https://www.jmilne.org/math/CourseNotes/CFT.pdf>: the $A$-modules $\Lambda_f$ and $\Lambda_n$ and Remark I.3.1
  (pp. 36–37); Lemma I.3.3 with its proof (p. 37); Proposition I.3.4 and Lemma I.3.5 with their proofs (p. 38);
  Theorem I.3.6 with its proof (pp. 38–39).
