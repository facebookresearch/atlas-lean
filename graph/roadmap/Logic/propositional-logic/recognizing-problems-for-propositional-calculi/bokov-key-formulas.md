# Bokov's recursive key formulas

Use the formulas $C_1=A_0^0$ and $C_2=B_0^0$ from the configuration code. For $j\in\{1,2\}$ set $D_j=C_{3-j}$. For any propositional formulas $U,V$ in the same language, define the pair of formula sequences $F_k^j[U,V],G_k^j[U,V]$ for nonnegative integers $k$. With the arguments $[U,V]$ suppressed on the right and left, the recursion is

$$
\begin{aligned}
F_0^j&=U,& G_0^j&=V,\\
F_1^j&=(D_j\wedge V)\to(C_j\vee U),& G_1^j&=(D_j\wedge U)\to(C_j\vee V),\\
F_k^j&=(D_j\wedge G_{k-1}^j)\to(C_j\vee F_{k-1}^j\vee G_{k-2}^j),&
G_k^j&=(D_j\wedge F_{k-1}^j)\to(C_j\vee G_{k-1}^j\vee F_{k-2}^j)\quad(k\ge2).
\end{aligned}
$$

Repeated disjunctions associate to the left. The key formulas themselves are the instances $F_k^j[p,q],G_k^j[p,q]$ with the distinct variables $p,q$ of the configuration code.

## Depends on

- [Bokov's three-variable configuration code](bokov-configuration-code.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "On the number of variables in undecidable superintuitionistic propositional calculi", Logic Journal of the IGPL 24(5):774–791 (2016), doi:10.1093/jigpal/jzw018; arXiv:1504.03358v2, Section 3.4, p. 11, before Lemma 3.6.
