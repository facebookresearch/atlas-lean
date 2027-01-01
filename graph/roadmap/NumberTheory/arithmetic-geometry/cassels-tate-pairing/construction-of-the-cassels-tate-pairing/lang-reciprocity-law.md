# Lang's reciprocity law for divisors on a product

Let $k$ be a field with algebraic closure $\bar k$, and let $V$ and $W$ each be an
[abelian variety](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md) over $k$ or a principal homogeneous
space over $k$ of one. For such a $V$, with abelian variety $B$, let $Z^0(V_{\bar k})$ be the group of $0$-cycles of
degree $0$ on $V_{\bar k}$ and $Y^0(V_{\bar k})$ the kernel of the summation map $Z^0(V_{\bar k}) \to B(\bar k)$: on an
abelian variety it is the sum in the group law, and on a principal homogeneous space it sends $\sum_i n_i P_i$ to
$\sum_i n_i (P_i - P_0)$, where $P_i - P_0 \in B(\bar k)$ is the point taking $P_0$ to $P_i$, which does not depend on
$P_0 \in V(\bar k)$ as $\sum_i n_i = 0$.

Let $D$ be a divisor on $V \times W$. For $x \in V(\bar k)$ let $D(x) \in \operatorname{Div}(W_{\bar k})$ be the pull-back of
$D$ along $W \to V \times W$, $w \mapsto (x, w)$, defined when $\{x\} \times W$ is not contained in the support of $D$, and
extend linearly to $0$-cycles $\mathfrak{a}$ on
$V_{\bar k}$. If $\mathfrak{a}$ or the second cycle $\mathfrak{a}' \in Z^0(W_{\bar k})$ below is zero, define the evaluation
$D(\mathfrak{a}, \mathfrak{a}')$ to be $1$, without requiring any fiber pullbacks.
Otherwise, for $\mathfrak{a} \in Y^0(V_{\bar k})$ with $D(\mathfrak{a})$ defined, $D(\mathfrak{a})$ is the divisor of a
function $f$ on $W_{\bar k}$, determined up to a constant; for $\mathfrak{a}' = \sum_j n_j y_j \in Z^0(W_{\bar k})$ avoiding
the zeros and poles of $f$, put

$$D(\mathfrak{a}, \mathfrak{a}') = f(\mathfrak{a}') = \prod_j f(y_j)^{n_j},$$

which does not depend on the constant. Write ${}^tD$ for the transpose of $D$ on $W \times V$.

**Theorem.** If $\mathfrak{a} \in Y^0(V_{\bar k})$ and $\mathfrak{a}' \in Y^0(W_{\bar k})$, and the support of
$\mathfrak{a} \times \mathfrak{a}'$ in $V \times W$ is disjoint from the support of $D$, then $D(\mathfrak{a}, \mathfrak{a}')$ and
${}^tD(\mathfrak{a}', \mathfrak{a})$ are defined and

$$D(\mathfrak{a}, \mathfrak{a}') = {}^tD(\mathfrak{a}', \mathfrak{a}).$$

This is the case of Lang's law that the Cassels–Tate pairing uses. Poonen and Stoll state it for any two varieties in
their sense, geometrically integral, smooth and projective (§2, p. 1113), with $Y^0$ the kernel of the map to the
Albanese variety; for such a curve $C$, $V = W = C$ and $D$ the diagonal, that general form is Weil's reciprocity law
$f(\operatorname{div} g) = g(\operatorname{div} f)$.

## Expansion

- For either factor $X$, let $B$ be its acting abelian variety, taking $X=B$ with the translation action when $X$ is itself an abelian variety. Choose $P_0\in X(\bar k)$. The torsor identification $x\mapsto x-P_0$ from $X_{\bar k}$ to $B_{\bar k}$ is the Albanese morphism based at $P_0$: after this identification, any morphism to an abelian variety sending $P_0$ to zero becomes a morphism of abelian varieties sending zero to zero, hence a homomorphism by rigidity. Its induced map on degree-zero cycles is therefore the summation map in the statement, so the two definitions of $Y^0$ agree.
- Prove that the class of the fiber divisor $D(x)$, wherever the fiber pullback is defined, is a constant plus a homomorphism from the acting abelian variety to $\operatorname{Pic}^0(W_{\bar k})$, using the theorem of the square. Deduce that $D(a)$ is principal for $a\in Y^0(V_{\bar k})$ whenever its fiber restrictions are defined. The evaluation definition assumes this principality; it does not prove it.
- Establish the disjoint-support definability and the equality of the two evaluations from Lang, *Abelian Varieties*, Chapter VI, §4, Theorem 10. This concerns nonzero cycles. When either cycle is zero, both evaluations are $1$ by definition; disjointness with the empty product support would not by itself make the fiber restrictions defined.
- For the curve comparison, take a smooth projective geometrically integral curve $C$ over an algebraically closed field. Its degree-zero Albanese map sends a divisor to its class in the Jacobian. For the diagonal $\Delta$ on $C\times C$, the fiber divisor $\Delta(x)$ is $[x]$ and the transpose is again $\Delta$. Thus, for nonzero rational functions $f,g$ with disjoint divisor supports, taking $a=\operatorname{div}(f)$ and $b=\operatorname{div}(g)$ turns the two evaluations into $f(\operatorname{div}(g))$ and $g(\operatorname{div}(f))$. Their equality is the existing [Weil reciprocity](../../../../AlgebraicGeometry/algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/divisors-on-curves/evaluation-at-rational-places/weil-reciprocity.md) result, not a proof of reciprocity for a general product divisor.

## Depends on

- [Abelian scheme](../../../../AlgebraicGeometry/abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field and their group law
- [Albanese kernel of degree-zero cycles](albanese-kernel-of-zero-cycles.md)
- [Fiber restriction of a product divisor along a zero-cycle](fiber-divisor-along-zero-cycle.md)
- [Evaluation of a product divisor on two cycles](product-divisor-cycle-evaluation.md)

## Proof depends on

- [Theorem of the cube, theorem of the square and the seesaw principle](../../../../AlgebraicGeometry/abelian-varieties/rigidity-line-bundles-and-duality/theorem-of-the-cube.md), for the theorem of the square (its item 4), through which $D(\mathfrak{a})$ is principal for $\mathfrak{a} \in Y^0(V_{\bar k})$

## Sources

- B. Poonen and M. Stoll, *The Cassels-Tate pairing on polarized abelian varieties*, Ann. of Math. (2) 150 (1999),
  1109–1149, doi:10.2307/121064: §2, pp. 1113–1114 (the standing assumption that varieties are geometrically integral,
  smooth and projective, p. 1113, the groups $Z^0$ and $Y^0$, the definitions of $D(\mathfrak{a})$ and
  $D(\mathfrak{a}, \mathfrak{a}')$, and the statement: "Lang's reciprocity law (p. 171 of [La1] again) states that
  $D(\mathfrak{a}, \mathfrak{a}')$ and ${}^tD(\mathfrak{a}', \mathfrak{a})$ are defined and equal, provided that
  $\mathfrak{a} \times \mathfrak{a}'$ and $D$ have disjoint supports").
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Remark 3.5, p. 44 (the law for a Poincaré divisor on $A^t \times A$, citing Lang 1959, VI 4, Thm 10).
- S. Lang, *Abelian Varieties*, Chapter VI, §4, Theorem 10, p. 171 of the Springer-Verlag edition of 1983, as cited
  by Poonen and Stoll, §2, p. 1114; not read.
