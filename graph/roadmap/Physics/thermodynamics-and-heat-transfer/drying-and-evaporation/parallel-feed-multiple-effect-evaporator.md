# Parallel-feed multiple-effect evaporator

Consider $n\ge 2$ steady evaporators with parallel liquid feeds. Each effect receives $F/n$ of the total feed rate $F > 0$ at its own boiling temperature. The solids mass fractions in the feed and liquid product satisfy $0 < x_F < x_P \le 1$. In effect $i$, write $P_i$ for the liquid product rate and $V_i$ for the rate of solids-free water vapour.

Fresh steam at rate $S$ heats only the first effect. All vapour from each effect except the last condenses in the heater of the next. Thus the heating vapour rates are $S_1=S$ and $S_i=V_{i-1}$ for $2\le i\le n$. Use a common latent heat $\lambda > 0$. Assume no leakage, entrainment, heat loss, boiling-point elevation or sensible heat duty. Neglect noncondensable gases and exclude feed preparation.

Fix the steam condensation temperature $T_0$ and the final boiling temperature $T_n$, with $D=T_0-T_n > 0$. Write $T_i$ for the boiling temperature in effect $i$. The design variables are the temperature drops $d_i=T_{i-1}-T_i$. Given minimum drops $m_i > 0$ and fixed overall heat transfer coefficients $U_i > 0$, a feasible design has positive heating areas $A_i$ and satisfies, for $1\le i\le n$,

$$
P_i+V_i=F/n,\qquad P_i x_P=(F/n)x_F,\qquad
\lambda S_i=\lambda V_i=U_i A_i d_i,
$$

$$
d_i\ge m_i,\qquad \sum_{i=1}^n d_i=D.
$$

With mass rates in kilograms per hour, capacity is the total evaporation rate $\sum_{i=1}^n V_i$. For $S > 0$, steam economy is this rate divided by the fresh steam rate $S$. Total heating area is $\sum_{i=1}^n A_i$.

## Depends on

- [Single-effect evaporator](single-effect-evaporator.md)

## Proof depends on

None.

## Sources

- NPTEL, [*Design of Evaporator*](https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec2/3.html), course 103103027, Module 3, Lecture 2, §4, opening paragraph, for the definitions of capacity and steam economy.
- NPTEL, [*Design of Evaporator*](https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec3/1.html), course 103103027, Module 3, Lecture 3, §7.1, opening paragraph and list of assumptions, for the heating and loss conventions.
- [Single-effect evaporator](single-effect-evaporator.md), for the individual balance conventions. The capacity, steam economy and minimum-area result for the stated parallel-feed model are derived here.
