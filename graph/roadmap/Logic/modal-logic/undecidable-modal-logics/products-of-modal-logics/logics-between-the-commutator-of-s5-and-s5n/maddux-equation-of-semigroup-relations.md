# Maddux’s equation of a finite set of semigroup equations

Let $n \ge 3$ and $k, m \in \mathbb{N}$, and let $T_k$ be as on [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md). Terms of $n$-dimensional [diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md) are built from the variables $v_0, v_1, \dots$ with $+$, $\cdot$, $-$, $0$, $1$ and $c_0, \dots, c_{n-1}$. *Maddux's translation* $t$ sends each $u \in T_k$ to such a term, by recursion on $u$:

$$
t(v_i) = v_i \quad (i \le k), \qquad t(u ; v) = c_2\bigl(c_1(v_{k+2} \cdot c_2\, t(u)) \cdot c_0(v_{k+3} \cdot c_2\, t(v))\bigr).
$$

For terms $\sigma$ and $\tau$ write $c_{(n)} \sigma$ for $c_0 c_1 \cdots c_{n-1} \sigma$, $\sigma \oplus \tau$ for $-\sigma \cdot \tau + \sigma \cdot -\tau$, $\sigma ; \tau$ for $c_2(c_1(v_{k+2} \cdot c_2 \sigma) \cdot c_0(v_{k+3} \cdot c_2 \tau))$, and $\sigma \geq \tau$ for the equation $\sigma \cdot \tau \approx \tau$. For $p_0, \dots, p_m, q_0, \dots, q_m, r, s \in T_k$, *Maddux's equation* $\mu_n(\bar p, \bar q, r, s)$ is the equation

$$
\sum_{i \le m} c_{(n)}\bigl(t(p_i) \oplus t(q_i)\bigr) + c_{(n)}(v_{k+2} \oplus c_0 v_{k+2}) + c_{(n)}(v_{k+3} \oplus c_1 v_{k+3}) \;\geq\; \bigl(t(r) ; c_1 v_{k+1}\bigr) \oplus \bigl(t(s) ; c_1 v_{k+1}\bigr),
$$

where the sum is $c_{(n)}(t(p_0) \oplus t(q_0)) + \dots + c_{(n)}(t(p_m) \oplus t(q_m))$.

## Remarks

The source states: "PROOF. We first need a mapping $t$ from $T_n$ to terms built up from the variables $v_0, \dots, v_n, v_{n+2}, v_{n+3}$ using the operation symbols $c_0$, $c_1$, $c_2$, and $\cdot$. The mapping $t$ is uniquely determined by the following conditions. $t(v_i) = v_i$ for every $i \le n$. $t(u ; v) = c_2(c_1(v_{n+2} \cdot c_2 t(u)) \cdot c_0(v_{n+3} \cdot c_2 t(v)))$ for all $u, v \in T_n$. If $u, v$ are any terms, then “$c_{(\alpha)} u$”, “$u \oplus v$”, “$u ; v$” and “$u \geq v$” are abbreviations of “$c_0 c_1 \cdots c_{\alpha - 1} u$”, “$-u \cdot v + u \cdot -v$”, “$c_2(c_1(v_{n+2} \cdot c_2 u) \cdot c_0(v_{n+3} \cdot c_2 v))$” and “$u \cdot v \approx v$”, respectively." (p. 313), and: "(R) The following equation is true in every algebra in $K$: $c_{(\alpha)}(t(p_0) \oplus t(q_0)) + \dots + c_{(\alpha)}(t(p_m) \oplus t(q_m)) + c_{(\alpha)}(v_{n+2} \oplus c_0 v_{n+2}) + c_{(\alpha)}(v_{n+3} \oplus c_1 v_{n+3}) \geq (t(r) ; c_1 v_{n+1}) \oplus (t(s) ; c_1 v_{n+1})$." (pp. 313–314). There $\alpha$ is the dimension and $T_n$ the set of semigroup terms in $v_0, \dots, v_n$; the page writes $n$ for the dimension, $k$ for the source's $n$, and $\mu_n(\bar p, \bar q, r, s)$ for the equation in (R).

## Depends on

- [Derivability of semigroup equations using the associative law](derivability-of-semigroup-equations.md)
- [Diagonal-free cylindric algebras](diagonal-free-cylindric-algebras.md)

## Proof depends on

None.

## Sources

- R. Maddux, "The equational theory of $\mathrm{CA}_3$ is undecidable", *Journal of Symbolic Logic* 45(2), 1980, pp. 311–316, [doi:10.2307/2273191](https://doi.org/10.2307/2273191); read in a scan of the published pages, whose page numbers are used: pp. 313–314 (the mapping $t$, the abbreviations and the condition (R) in the proof of the theorem).
