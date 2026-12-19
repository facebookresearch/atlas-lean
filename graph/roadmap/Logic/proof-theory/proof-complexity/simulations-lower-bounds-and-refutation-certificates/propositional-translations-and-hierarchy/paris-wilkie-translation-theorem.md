# Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege

Every $\forall x\, \varphi(x)$ with $\varphi \in \Delta_0(R)$ provable in $I\Delta_0(R)$ translates asymptotically into polynomial-size constant-depth Frege proofs of $\langle \varphi \rangle_n$, while proofs in relativized $S^i_2(\alpha)$ or $T^i_2(\alpha)$ (with smash $\#$, $\omega_1(x) = 2^{|x|^2}$) translate into quasipolynomial-size constant-depth proofs.

Let $I\Delta_0(R)$ denote bounded induction over $\Delta_0(R)$ formulas in $L_0(R) = \{0, 1, +, \cdot, \le, R\}$. For Buss's bounded arithmetic theories $S^i_2(\alpha)$ and $T^i_2(\alpha)$ ($i \ge 1$) with an uninterpreted predicate $\alpha$, work in the standard language with binary length $|x| = \lceil \log_2(x + 1) \rceil$ and smash $x \# y = 2^{|x| \cdot |y|}$ (so $\omega_1(x) = x \# x = 2^{|x|^2}$, matching the growth rate of the axiom $\Omega_1$ in $I\Delta_0(\Omega_1, R)$).

**Theorem (Paris–Wilkie; Buss, Section 4, Theorem 3; Impagliazzo–Krajíček, Fact 0.3).**

1. *Polynomial-size translation without smash (Paris–Wilkie 1985; Krajíček 1995, Section 9.1; cf. Impagliazzo–Krajíček 2002, Fact 0.3 for $T^i_1(\alpha)$):* If $I\Delta_0(R) \vdash \forall x\, \varphi(x)$ for a $\Delta_0(R)$ formula $\varphi(x)$, then there exist constants $d \ge 1$ and $c \ge 1$ (depending only on the $I\Delta_0(R)$ proof) such that for all sufficiently large $n$, the propositional translation $\langle \varphi \rangle_n$ has a depth-$d$ Frege proof of size at most $n^c$.
2. *Quasipolynomial-size translation for $S^i_2(\alpha)$ and $T^i_2(\alpha)$ (Buss 2004, Section 4, Theorem 3):* Fix $i \ge 1$ and let $A(x)$ be a form-restricted $\Sigma^b_i(\alpha)$ formula with propositional translation $A_m$ on binary length $m$ (representing inputs of magnitude $n < 2^m$, using propositional variables for the $m$ bits of $x$ and the values of $\alpha$ up to $2^{m^{O(1)}}$). If $S^i_2(\alpha) \vdash A(x)$ (respectively $T^i_2(\alpha) \vdash A(x)$), then there is a function $S(m) = 2^{m^{O(1)}}$ (quasipolynomial in $2^m$) such that for all $m \ge 1$, $A_m$ has a polynomial-time uniform $\Sigma_\alpha$-depth-$i$ $\mathrm{PK}$ proof of size at most $S(m)$ with $O(1)$ formulas per cedent and height $O(\log \log S(m))$ (respectively $O(\log S(m))$). In particular, for any $\Delta_0(R)$ formula $\varphi(x)$ provable in $S_2(R) = \bigcup_{i \ge 1} S^i_2(R)$ (equivalently $I\Delta_0(\Omega_1, R)$ with $\omega_1(x) = 2^{|x|^2}$), there exist constants $d, c \ge 1$ such that for all sufficiently large $n$, $\langle \varphi \rangle_n$ admits a depth-$d$ Frege proof of size at most $2^{(\log_2 n)^c}$.

## Depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- S. R. Buss, "Bounded arithmetic and constant depth Frege proofs", in *Complexity of Computations and Proofs*, Quaderni di Matematica 13, 2004, pp. 153–174, author's copy [http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf](http://www.math.ucsd.edu/~sbuss/ResearchWeb/quaderni/paper.pdf) (Sections 2–4, Theorems 2 and 3: Paris–Wilkie translation of $S^i_2(\alpha)$ and $T^i_2(\alpha)$ proofs into $\Sigma_\alpha$-depth-$i$ $\mathrm{PK}$ proofs of size $2^{m^{O(1)}}$).
- R. Impagliazzo and J. Krajíček, "A note on conservativity relations among bounded arithmetic theories", *Mathematical Logic Quarterly* 48(3):375–377, 2002, [doi:10.1002/1521-3870(200204)48:3%3C375::AID-MALQ375%3E3.0.CO;2-L](https://doi.org/10.1002/1521-3870(200204)48:3%3C375::AID-MALQ375%3E3.0.CO;2-L), author's copy [https://www.karlin.mff.cuni.cz/~krajicek/conser.pdf](https://www.karlin.mff.cuni.cz/~krajicek/conser.pdf) (Fact 0.3: polynomial-size depth-$i$ Frege translation for $T^i_1(\alpha)$ without smash).
- J. Paris and A. Wilkie, "Counting problems in bounded arithmetic", in *Methods in Mathematical Logic*, LNM 1130, Springer, 1985, pp. 317–340, [doi:10.1007/bfb0075316](https://doi.org/10.1007/bfb0075316) (translation of $I\Delta_0(R)$ proofs into constant-depth Frege proofs).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 9.1, Theorem 9.1.3: Paris–Wilkie translation for $I\Delta_0(R)$ and $S_2(R)$).
