# Binary string constraints translate to generalised Semënov arithmetic

A quantifier-free formula over binary strings with regular, length and string-to-number atoms is satisfiable if and only if its translation, which sends each string $s$ to the number $[\![1s]\!]$, is satisfiable in generalised Semënov arithmetic together with the requirement that every string variable is positive.

Let $\varphi$ be a quantifier-free formula of the [theory of binary strings with regular, length and string-to-number constraints](binary-string-theory-with-regular-length-and-string-to-number.md) whose atomic formulas are $R(s)$, $s = t$, $\mathrm{len}(s, x)$, $\mathrm{sn}(s, x)$ and $\boldsymbol{a} \cdot \boldsymbol{x} \ge b$, all occurring without negation except the atoms $s = t$. Its translation $\sigma(\varphi)$ is the formula of [generalised Semënov arithmetic](generalised-semenov-arithmetic.md), over the same variables, now all ranging over $\mathbb{N}$, defined by induction on $\varphi$:

- $\sigma(R(s)) = (\mathbf{0}^* \cdot 1 \cdot R)(s)$, the regular atom of the language $\mathbf{0}^* 1 R$;
- $\sigma(s = t) = (s = t)$ and $\sigma(\neg(s = t)) = \neg(s = t)$;
- $\sigma(\mathrm{sn}(s, x)) = \exists y.\ 2^y \le s \wedge s < 2^{y+1} \wedge x = s - 2^y$;
- $\sigma(\mathrm{len}(s, x)) = 2^x \le s \wedge s < 2^{x+1}$;
- $\sigma(\boldsymbol{a} \cdot \boldsymbol{x} \ge b) = (\boldsymbol{a} \cdot \boldsymbol{x} \ge b)$;
- $\sigma(\varphi_1 \sim \varphi_2) = \sigma(\varphi_1) \sim \sigma(\varphi_2)$ for $\sim \in \{\wedge, \vee\}$.

In $\sigma$, the order atoms, the subtraction and the exponents $2^{y+1}$ and $2^{x+1}$ abbreviate existential formulas over the atoms of [generalised Semënov arithmetic](generalised-semenov-arithmetic.md), with fresh variables $z, u, w$: $p \le q$ stands for $\exists z\,(p + z = q)$, $p < q$ for $\exists z\,(p + z + 1 = q)$, $x = s - 2^y$ for $\exists u\,(u = 2^y \wedge x + u = s)$, and $s < 2^{y+1}$ for $\exists u\, \exists w\,(u = 2^y \wedge w = u + u \wedge s < w)$.

Let $S$ be the set of string variables of $\varphi$. Then $\varphi$ is satisfiable if and only if $\sigma(\varphi) \wedge \bigwedge_{s \in S} s > 0$ is satisfiable.

## Depends on

- [The theory of binary strings with regular, length and string-to-number constraints](binary-string-theory-with-regular-length-and-string-to-number.md)
- [Generalised Semënov arithmetic](generalised-semenov-arithmetic.md)

## Proof depends on

None.

## Sources

- A. Draghici, C. Haase and F. Manea, "Semënov arithmetic, affine VASS, and string constraints", 41st International Symposium on Theoretical Aspects of Computer Science (STACS 2024), LIPIcs 289, Article 29, 2024, doi:[10.4230/LIPIcs.STACS.2024.29](https://doi.org/10.4230/LIPIcs.STACS.2024.29), numbering of this published version: Appendix A.4, the definition of $\sigma$ and Lemma 19.
