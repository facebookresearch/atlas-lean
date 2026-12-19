# Moraschini’s commutative-ring Hilbert calculus

Use the signature with binary symbols $+$ and $\cdot$, unary symbol $-$, and constants $0$ and $1$. Formulas are terms on a countably infinite set of variables. Choose distinct variables $w,u,x,y,z$ and write $C(t)=w+(u\cdot t)$. Define the finite list $\mathcal R$ of paired rule sides by applying $C$ to both entries of each pair below:

$$
\begin{aligned}
&((x\cdot y)\cdot z,\ x\cdot(y\cdot z)), &&(x\cdot y,\ y\cdot x), &&(x\cdot1,\ x),\\
&((x+y)+z,\ x+(y+z)), &&(x+y,\ y+x), &&(x+0,\ x),\\
&(x+(-x),\ 0), &&(x\cdot(y+z),\ (x\cdot y)+(x\cdot z)),\\
&(-(x+y),\ (-x)+(-y)), &&(-(x\cdot y),\ (-x)\cdot y), &&(-(x\cdot y),\ x\cdot(-y)).
\end{aligned}
$$

Also put $(0+x,x)$ and $(x+(1\cdot y),x+y)$ in $\mathcal R$, without applying $C$. Each pair $(r,s)$ supplies the two one-premise rule schemata $r\vdash s$ and $s\vdash r$. In a derivation, a rule may be used after any simultaneous replacement of its variables by formulas. A derivation from a set of premises is a finite sequence in which each formula is a premise or follows by such a rule instance from earlier formulas; an instance with no premises requires no earlier formulas.

## Depends on

None.

## Proof depends on

None.

## Sources

- Tommaso Moraschini, "A computational glimpse at the Leibniz and Frege hierarchies", Annals of Pure and Applied Logic 169(1):1–20 (2018), doi:10.1016/j.apal.2017.07.003; arXiv:1908.00922v1, Definition 4.3, pp. 10–11.
