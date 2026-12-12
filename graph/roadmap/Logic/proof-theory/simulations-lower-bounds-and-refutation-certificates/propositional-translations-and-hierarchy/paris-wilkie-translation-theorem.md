# Paris–Wilkie translation theorem for IΔ_0(R) into bounded-depth Frege

Every $\forall x\, \varphi(x)$ with $\varphi \in \Delta_0(R)$ provable in $I\Delta_0(R)$ translates into polynomial-size constant-depth Frege proofs of $\langle \varphi \rangle_n$, while proofs in $I\Delta_0(\Omega_1, R)$ (or $S_2(R)$) translate into quasipolynomial-size $2^{(\log n)^{O(1)}}$ constant-depth Frege proofs.

Let $I\Delta_0(R)$ be bounded induction over $\Delta_0(R)$ formulas in $L_0(R) = \{0, 1, +, \cdot, \le, R\}$, and let $I\Delta_0(\Omega_1, R)$ extend $I\Delta_0(R)$ with the axiom $\Omega_1$ asserting the totality of the function $x \mapsto x^{\lfloor \log_2(x + 1) \rfloor}$ (defined by a $\Delta_0$ graph formula in $L_0$, giving a theory corresponding to $S_2(R)$).

**Theorem (Paris–Wilkie; Krajíček–Pudlák–Woods).** Let $\varphi(x)$ be a $\Delta_0(R)$ formula.

1. *Polynomial-size translation for $I\Delta_0(R)$:* If $I\Delta_0(R) \vdash \forall x\, \varphi(x)$, then there exist constants $d \ge 1$ and $c \ge 1$ (depending only on the $I\Delta_0(R)$ proof) such that for every $n \ge 1$, the propositional tautology $\langle \varphi \rangle_n$ has a depth-$d$ Frege proof of size at most $(n + 2)^c$.
2. *Quasipolynomial-size translation for $I\Delta_0(\Omega_1, R)$ and $S_2(R)$:* If $I\Delta_0(\Omega_1, R) \vdash \forall x\, \varphi(x)$ (or $S_2(R) \vdash \forall x\, \varphi(x)$), then there exist constants $d \ge 1$ and $c \ge 1$ such that for every $n \ge 2$, $\langle \varphi \rangle_n$ has a depth-$d$ Frege proof of size at most $2^{(\log_2 n)^c}$.

## Depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../../extended-frege-and-bounded-arithmetic/bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)

## Proof depends on

- [Paris–Wilkie propositional translation of bounded formulas](paris-wilkie-propositional-translation.md)
- [Bounded-depth Frege proofs](../../bounded-depth-frege-and-resk/bounded-depth-frege-systems/bounded-depth-frege-proofs.md)

## Sources

- J. Paris and A. Wilkie, "Counting problems in bounded arithmetic", in *Methods in Mathematical Logic*, LNM 1130, Springer, 1985, pp. 317–340, [doi:10.1007/bfb0075316](https://doi.org/10.1007/bfb0075316) (translation of $I\Delta_0(R)$ proofs into polynomial-size constant-depth Frege proofs).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 9.1, Theorem 9.1.3: polynomial translation for $I\Delta_0(R)$ and quasipolynomial translation for $S_2(R)$).
- J. Krajíček, P. Pudlák, and A. Woods, "An exponential lower bound to the size of bounded depth Frege proofs of the pigeonhole principle", *Random Structures and Algorithms* 7(1):15–39, 1995, [doi:10.1002/rsa.3240070103](https://doi.org/10.1002/rsa.3240070103) (Section 1: Paris–Wilkie translation of $S_2(R)$ into quasipolynomial constant-depth Frege).
