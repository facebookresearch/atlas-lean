# Multiplicativity criterion for a degree-two area lift

Let $d$ be a positive integer, $T>0$, and $x:[0,T]\to\mathbb R^d$ be continuous. Write $x_{s,t}=x_t-x_s$. Let $A$ assign a tensor in $\mathbb R^d\otimes\mathbb R^d$ to each pair $0\le s\le t\le T$, with $A_{t,t}=0$ and $\tau A_{s,t}=-A_{s,t}$, where $\tau(v\otimes w)=w\otimes v$. Define $Q_{s,t}=\tfrac12 x_{s,t}\otimes x_{s,t}+A_{s,t}$. Then $(1,x_{s,t},Q_{s,t})$ is multiplicative in the tensor algebra truncated after degree two if and only if, for every $0\le s\le u\le t\le T$,

$$
A_{s,t}=A_{s,u}+A_{u,t}+\tfrac12\bigl(x_{s,u}\otimes x_{u,t}-x_{u,t}\otimes x_{s,u}\bigr).
$$

Here the degree-two multiplicativity equation is $Q_{s,t}=Q_{s,u}+Q_{u,t}+x_{s,u}\otimes x_{u,t}$.

## Depends on

- [Multiplicative functional of degree $n$ (Lyons)](../../../../Analysis/rough-paths-and-path-signatures/rough-paths-and-the-extension-theorem/is-multiplicative-functional.md)

## Proof depends on

None.

## Sources

- T. J. Lyons, Differential equations driven by rough signals, Rev. Mat. Iberoam. 14 (1998), 215–310, doi:10.4171/RMI/240, Section 2.4.2, equations (2.122)–(2.125) and Definition 2.4.1, pp. 269–270.
