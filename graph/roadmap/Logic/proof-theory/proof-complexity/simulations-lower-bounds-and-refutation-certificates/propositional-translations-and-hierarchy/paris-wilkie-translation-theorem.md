# Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege

Every bounded sentence $\forall x\, A(x)$ provable in $I\Delta_0(\alpha, f)$ translates under the fixed-numeral Paris–Wilkie translation into polynomial-size constant-depth Frege proofs of $A(n)^{\mathrm{PW}}$, while provability in $I\Delta_0(\alpha, f) + \Omega_1$ (equivalent to $S_2(\alpha, f)$) yields quasipolynomial-size constant-depth Frege proofs, and Buss's bit-parameterized translation maps $S^i_2(\alpha)$ and $T^i_2(\alpha)$ proofs to $\Sigma_\alpha$-depth-$i$ $\mathrm{PK}$ proofs of size $2^{m^{O(1)}}$.

Let $I\Delta_0(\alpha, f)$ denote bounded induction over $\{0, S, +, \cdot, \le, \alpha, f\}$, and let $\Omega_1$ be the axiom asserting totality of $x \mapsto x^{\log x}$ (equivalently, adding smash $x \# y = 2^{|x| \cdot |y|}$ with $|x| = \lceil \log_2(x + 1) \rceil$ and $\lfloor x / 2 \rfloor$; modulo language differences, $I\Delta_0 + \Omega_1$ is equivalent to $T_2$ and $S_2$, per Buss 1997, Section 2.3, author's copy p. 8, and Theorem 3, author's copy p. 9; Section 6.4, author's copy p. 33).

**Theorem (Paris–Wilkie; Buss 1997, Section 6.4, Theorems 37–38; Buss 2004, Section 4, Theorem 3).**

1. *Polynomial-size fixed-numeral translation for $I\Delta_0(\alpha, f)$ (Paris–Wilkie; Buss 1997, Section 6.4, Theorem 37, author's copy p. 33):* If $I\Delta_0(\alpha, f) \vdash \forall x\, A(x)$ for a bounded formula $A(x)$, then the fixed-numeral translations $\{A(n)^{\mathrm{PW}} : n \ge 0\}$ are tautologies admitting constant-depth Frege proofs of size polynomial in $n$ (i.e., there exist constants $d, c \ge 1$ depending only on the proof such that $A(n)^{\mathrm{PW}}$ has a depth-$d$ Frege proof of size at most $n^c$ for all sufficiently large $n$).
2. *Quasipolynomial-size fixed-numeral translation for $I\Delta_0(\alpha, f) + \Omega_1$ (Paris–Wilkie; Buss 1997, Section 2.3, author's copy p. 8, Theorem 3, author's copy p. 9, and Section 6.4 Theorem 38, author's copy pp. 33 and 35):* If $I\Delta_0(\alpha, f) + \Omega_1 \vdash \forall x\, A(x)$ for a bounded formula $A(x)$ (equivalently in $S_2(\alpha, f) \equiv T_2(\alpha, f)$), then the fixed-numeral translations $\{A(n)^{\mathrm{PW}} : n \ge 0\}$ are tautologies admitting constant-depth Frege proofs of quasipolynomial size (i.e., depth-$d$ Frege proofs of size at most $2^{(\log_2 n)^c}$ for constants $d, c \ge 1$ and all sufficiently large $n$).
3. *Bit-parameterized translation for $S^i_2(\alpha)$ and $T^i_2(\alpha)$ (Buss 2004, Section 4, Equations (3)–(4) and Theorem 3, author's copy pp. 10–12):* Under Buss's distinct bit-parameterized translation $A_m$ (which encodes the parameter $x$ by $m$ bit variables and selects values of $\alpha(t)$ via Equations (3)–(4), rather than substituting a fixed numeral), for every $i \ge 1$ and every form-restricted $\Sigma^b_i(\alpha)$ formula $A(x)$, if $S^i_2(\alpha) \vdash A(x)$ (respectively $T^i_2(\alpha) \vdash A(x)$), then there is a function $S(m) = 2^{m^{O(1)}}$ such that for all $m \ge 1$, $A_m$ admits a polynomial-time uniform $\Sigma_\alpha$-depth-$i$ $\mathrm{PK}$ proof of size at most $S(m)$ with $O(1)$ formulas per cedent and height $O(\log \log S(m))$ (respectively $O(\log S(m))$).

## Depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- S. R. Buss, "Bounded arithmetic and propositional proof complexity", in *Logic of Computation* (H. Schwichtenberg, ed.), NATO ASI Series F 157, Springer, 1997, pp. 67–121, [doi:10.1007/978-3-642-59048-1_3](https://doi.org/10.1007/978-3-642-59048-1_3), author's copy [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf) (Section 2.3, author's copy p. 8 ($T_2 \equiv I\Delta_0 + \Omega_1$) and Theorem 3, author's copy p. 9 ($S_2 \equiv T_2$); Section 6.4, Theorems 37 and 38, author's copy pp. 33–35: polynomial-size constant-depth Frege translation for $I\Delta_0(\alpha, f)$ and quasipolynomial-size translation for $I\Delta_0(\alpha, f) + \Omega_1$, crediting Paris and Wilkie 1985).
- S. R. Buss, "Bounded arithmetic and constant depth Frege proofs", in *Complexity of Computations and Proofs*, Quaderni di Matematica 13, 2004, pp. 153–174, author's copy [http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf](http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf) (Section 4, Equations (3)–(4) and Theorem 3, author's copy pp. 10–12: bit-parameterized translation of $S^i_2(\alpha)$ and $T^i_2(\alpha)$ proofs into $\Sigma_\alpha$-depth-$i$ $\mathrm{PK}$ proofs of size $2^{m^{O(1)}}$).
