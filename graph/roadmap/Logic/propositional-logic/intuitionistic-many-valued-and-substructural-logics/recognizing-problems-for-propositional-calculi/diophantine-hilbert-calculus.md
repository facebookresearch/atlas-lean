# The Hilbert calculus attached to a Diophantine equation

Let $p(z_1,\ldots,z_n)\approx 0$ be an equation with $n\ge 0$, distinct variables $z_1,\ldots,z_n$, and $p$ a term in the commutative-ring signature whose variables are among those listed. Adjoin a fresh binary symbol $\leftrightarrow$. Choose distinct variables $x,y,z,u$ outside the input list and put $P=p(z_1,\ldots,z_n)\leftrightarrow 0$. Define $L(p)$ as the consequence relation generated in the expanded term language by the following rule schemata, with commas separating premises:

$$
\begin{gathered}
\varnothing\vdash x\leftrightarrow x,\qquad
x\leftrightarrow y\vdash y\leftrightarrow x,\qquad
x\leftrightarrow y,\ y\leftrightarrow z\vdash x\leftrightarrow z,\\
x\leftrightarrow y\vdash(-x)\leftrightarrow(-y),\\
x\leftrightarrow y,\ z\leftrightarrow u\vdash f(x,z)\leftrightarrow f(y,u)
\quad(f\in\{+,\cdot,\leftrightarrow\}),\\
P,x,x\leftrightarrow y\vdash y,\qquad P,x,y\vdash x\leftrightarrow y,\\
P,x\vdash x\leftrightarrow(x\leftrightarrow x),\qquad
P,x\leftrightarrow(x\leftrightarrow x)\vdash x.
\end{gathered}
$$

The last two rules express interderivability of the premise sets $\{P,x\}$ and $\{P,x\leftrightarrow(x\leftrightarrow x)\}$; deriving $P$ in either direction requires no additional rule. Also include the axiom $\varnothing\vdash r\leftrightarrow s$ for each pair $(r,s)$ of the commutative-ring rule list $\mathcal R$. All schemata admit substitutions by terms in the expanded signature.

## Depends on

- [Moraschini’s commutative-ring Hilbert calculus](commutative-ring-hilbert-rules.md)

## Proof depends on

None.

## Sources

- Tommaso Moraschini, "A computational glimpse at the Leibniz and Frege hierarchies", Annals of Pure and Applied Logic 169(1):1–20 (2018), doi:10.1016/j.apal.2017.07.003; arXiv:1908.00922v1, Definition 4.7, pp. 12–13.
