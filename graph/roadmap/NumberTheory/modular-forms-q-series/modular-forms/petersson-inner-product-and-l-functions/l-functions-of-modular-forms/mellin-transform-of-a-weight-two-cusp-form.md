# Mellin transform of a weight-two cusp form

Let $N$ be a natural number and let $f \in S_2(\Gamma_0(N))$ be a [cusp form](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)
of weight $2$ for [$\Gamma_0(N)$](../../modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md), with
$q$-expansion coefficients $a_n$, so that $f(z) = \sum_{n \ge 1} a_n e^{2\pi i n z}$, and let
$L(f, s) = \sum_{n \ge 1} a_n n^{-s}$. If $s \in \mathbb{C}$ satisfies $\operatorname{Re}(s) > 0$ and
$\sum_{n \ge 1} \lvert a_n \rvert n^{-\operatorname{Re}(s)}$ converges, then the integral $\int_0^\infty f(it) \, t^{s-1} \, dt$
converges absolutely and

$$(2\pi)^{-s} \, \Gamma(s) \, N^{s/2} \, L(f, s) = N^{s/2} \int_0^\infty f(it) \, t^{s-1} \, dt.$$

The statement holds for every natural number $N$; the hypothesis $N \ge 1$ is not needed. The left-hand side is the
completed $L$-function $\Lambda(f, s)$ of Darmon's (2.11).

The exchange of sum and integral rests on $\int_0^\infty e^{-2\pi n t} t^{s-1} \, dt = (2\pi n)^{-s} \Gamma(s)$ for
$\operatorname{Re}(s) > 0$ and on the absolute convergence of $\sum_n \lvert a_n \rvert (2\pi n)^{-\operatorname{Re}(s)} \Gamma(\operatorname{Re}(s))$.

## Sources

- H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in Mathematics 101,
  American Mathematical Society, 2004; author's version,
  <https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf>, cited by the page numbers
  printed in that version: (2.11), p. 17 ("A direct calculation (cf. Exercise 8) shows that
  $\Lambda(f, s) := (2\pi)^{-s}\Gamma(s)N^{s/2}L(f, s) = N^{s/2}\int_0^\infty f(it)t^{s-1}dt$"), stated there for a newform
  without a domain of validity, and Exercise 8 of Chapter 2, p. 27 ("Check formula (2.11) in the text.").
- P. Garrett, *Dirichlet series from automorphic forms*, lecture notes (23 October 2018),
  <https://www-users.cse.umn.edu/~garrett/m/mfms/notes/14_mellin.pdf>, p. 1: for $f(y) = \sum_{n \ge 1} c_n e^{-2\pi n y}$,
  the identity $(2\pi)^{-s}\Gamma(s)\sum_{n \ge 1} c_n n^{-s} = \int_0^\infty f(y)\, y^s \, dy/y$, "assuming convergence",
  for an arbitrary such series; with $c_n = a_n$ and $y = t$ it is the identity above divided by $N^{s/2}$.
