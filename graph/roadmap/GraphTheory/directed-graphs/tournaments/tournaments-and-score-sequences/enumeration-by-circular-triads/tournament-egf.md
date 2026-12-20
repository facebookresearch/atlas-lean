# Tournament enumeration by circular triads

For $d \ge 0$, let $g_d(n)$ count labelled
tournaments on $n$ players with exactly $d$ circular triads. Include the empty tournament,
so $g_0(0)=1$ and $g_d(0)=0$ for $d>0$. Then
$\sum_{n\ge 0} g_d(n)x^n/n! = \sum_{p\vdash d} \frac{r!}{r_1!\cdots r_d!}
(1-x)^{-(1+r)}\prod_{i=1}^d A_i(x)^{r_i}$,
where $r_i$ is the multiplicity of part $i$ in $p$, $r=\sum_i r_i$ is its number of parts,
and $A_i(x)$ is the atomic generator for nontrivial labelled atoms with $i$ circular triads.
For $d=0$ the empty partition gives $1/(1-x)$.

## Sources

- Ian R. Harris and Ryan P. A. McShane, [“Counting Tournaments with a Specified Number of Circular Triads”](https://cs.uwaterloo.ca/journals/JIS/VOL27/McShane/mcshane1.pdf), *Journal of Integer Sequences* 27 (2024), Article 24.8.7, §4, Theorem 10.
