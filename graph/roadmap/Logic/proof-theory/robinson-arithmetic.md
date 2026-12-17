# Robinson arithmetic

Robinson arithmetic $\mathsf{Q}$ is the theory in classical first-order logic with equality whose nonlogical symbols are a constant $0$, a unary function $S$ (successor), and binary functions $+$ and $\cdot$. Its nonlogical axioms are the universal closures of the following formulas, where $x$ and $y$ are distinct variables:

$$
\begin{aligned}
S(x)&\ne 0,\\
S(x)=S(y)&\implies x=y,\\
x\ne 0&\implies \exists y\,(x=S(y)),\\
x+0&=x,\\
x+S(y)&=S(x+y),\\
x\cdot 0&=0,\\
x\cdot S(y)&=(x\cdot y)+x.
\end{aligned}
$$

For each nonnegative integer $n$, the numeral $\overline n$ is the term obtained by applying $S$ exactly $n$ times to $0$. No induction scheme is included.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Raatikainen, Gödel’s Incompleteness Theorems, Stanford Encyclopedia of Philosophy, substantive revision 8 October 2025, §1.2.1 (A1–A7) and §2.1 (numerals).
