# Bokov's three-variable configuration code

Fix distinct propositional variables $p,q,r$. Use formulas built with $\bot,\wedge,\vee,\to$, with $\neg U=U\to\bot$. Associate repeated conjunctions and disjunctions to the left. For a variable $x$, set

$$
\begin{aligned}
S_{-2}[x]&=\neg x,& T_{-2}[x]&=\neg\neg x,\\
S_{-1}[x]&=T_{-2}[x]\to x,& T_{-1}[x]&=S_{-1}[x]\to(S_{-2}[x]\vee T_{-2}[x]),\\
S_i[x]&=T_{i-1}[x]\to(S_{i-1}[x]\vee T_{i-2}[x]),& T_i[x]&=S_i[x]\to(S_{i-1}[x]\vee T_{i-1}[x])\quad(i\ge0).
\end{aligned}
$$

For integers $i\ge-5$, put $(A_i^0,B_i^0)=(S_{i+3}[r],T_{i+3}[r])$ and set $C_1=A_0^0$, $C_2=B_0^0$. For $j\in\{1,2\}$ let $x_1=p$, $x_2=q$, and $D_j=C_{3-j}$. For $i=-5,-4,-3$ put $(A_i^j,B_i^j)=(S_{i+3}[x_j],T_{i+3}[x_j])$. Extend these two pairs of sequences by

$$
\begin{aligned}
A_{-2}^j&=B_{-3}^j\to(A_{-3}^j\vee B_{-4}^j),& B_{-2}^j&=A_{-3}^j\to(C_j\vee B_{-3}^j),\\
A_{-1}^j&=B_{-2}^j\to(A_{-2}^j\vee B_{-3}^j),& B_{-1}^j&=A_{-2}^j\to(A_{-3}^j\vee B_{-2}^j),\\
A_i^j&=(D_j\wedge B_{i-1}^j)\to(C_j\vee A_{i-1}^j\vee B_{i-2}^j),&
B_i^j&=(D_j\wedge A_{i-1}^j)\to(C_j\vee A_{i-2}^j\vee B_{i-1}^j)\quad(i\ge0).
\end{aligned}
$$

For nonnegative integers $s,m,n$, interpreted as the state label and the two register values, define the configuration code by

$$
E_{s,m,n}=(A_{3s+2}^0\wedge B_{3s+2}^0\wedge A_{m+1}^1\wedge B_{m+1}^1\wedge A_{n+1}^2\wedge B_{n+1}^2)\to(A_{3s+1}^0\vee B_{3s+1}^0\vee A_m^1\vee B_m^1\vee A_n^2\vee B_n^2).
$$

## Depends on

- [Propositional calculi with modus ponens and substitution](propositional-calculi-with-modus-ponens-and.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "On the number of variables in undecidable superintuitionistic propositional calculi", Logic Journal of the IGPL 24(5):774–791 (2016), doi:10.1093/jigpal/jzw018; arXiv:1504.03358v2, Section 3.2, pp. 5–6.
