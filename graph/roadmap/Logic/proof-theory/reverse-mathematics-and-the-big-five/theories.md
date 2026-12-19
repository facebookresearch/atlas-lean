# Axioms of second-order arithmetic and provability

For a set $T$ of $L_2$-sentences, write $T\vdash\sigma$ for derivability by ordinary
classical two-sorted first-order logic with number equality from the axioms in $T$.
Quantifier rules respect the two sorts. Write $\operatorname{Th}(T)$ for the set of
sentences so derivable. The axiom sets below take the universal closures of the displayed
formulas, including closure over any extra number and set parameters.

The **basic axioms** $B$ are the following eight formulas, with $m,n$ number variables:

$$
\begin{aligned}
n+1&\ne 0, & m+1=n+1 &\to m=n,\\
m+0&=m, & m+(n+1)&=(m+n)+1,\\
m\cdot 0&=0, & m\cdot(n+1)&=m\cdot n+m,\\
\neg(m&<0), & m<n+1 &\leftrightarrow (m<n\lor m=n).
\end{aligned}
$$

For a formula $\varphi(n)$, use the following abbreviations for induction and comprehension:

$$
\begin{aligned}
I(\varphi)&:\quad (\varphi(0)\land\forall n\,(\varphi(n)\to\varphi(n+1)))\to\forall n\,\varphi(n),\\
C(\varphi)&:\quad \exists X\,\forall n\,(n\in X\leftrightarrow\varphi(n)).
\end{aligned}
$$

In $C(\varphi)$ the set variable $X$ must not be free in $\varphi$.
The **set induction axiom** $I_{\mathrm{set}}$ is $I(n\in X)$, universally closed over $X$.
Full second-order arithmetic $Z_2$ has $B$, $I_{\mathrm{set}}$ and $C(\varphi)$ for every
$L_2$-formula $\varphi$. A subsystem has all its axioms in $\operatorname{Th}(Z_2)$.

For a system $S$ extending a base $T$ in provability, a sentence $P$ is *equivalent to
$S$ over $T$* when $S\vdash P$ and $T\cup\{P\}\vdash\sigma$ for each axiom $\sigma$
of $S$. This second direction, the reversal, includes every instance of each scheme.

## Depends on

- [The two sorts of second-order arithmetic](language.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definition I.2.4 and
  discussion on pp. 4–6, Definition I.7.2, Theorem I.9.1 and Remark I.9.2.
- J. M. Barrett, [*The reverse mathematics of Cousin’s lemma*](https://arxiv.org/abs/2011.13060v1),
  honours thesis, Victoria University of Wellington, 2020, §1, p. 2 (reversal over a base).
