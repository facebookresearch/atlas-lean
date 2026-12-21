# Minimum heating area of a multiple-effect evaporator

Consider $n\ge 2$ steady evaporators with parallel liquid feeds. Each receives $F/n$ of a total feed rate $F>0$ and concentrates it from solids mass fraction $x_F$ to $x_P$, where $0<x_F<x_P\le 1$. Each feed enters at its own boiling temperature. Fresh steam at rate $S$ heats only effect $1$. All the vapour from each effect except the last condenses in the heater of the next effect. Use a common latent heat $\lambda>0$, with no leakage, entrainment, heat loss, boiling-point elevation or sensible heat duty. Neglect noncondensable gases. Feed preparation is outside this model.

For $i=1,\ldots,n$, let $P_i,V_i$ be the mass rates of liquid product and solids-free water vapour. The heating vapour rates are $S_1=S$ and $S_i=V_{i-1}$ for $i>1$. Impose the [single-effect balances](single-effect-evaporator.md) and the following heat transfer law, with fixed overall coefficients $U_i>0$ and heating areas $A_i>0$:

$$
P_i+V_i=F/n,\qquad P_i x_P=(F/n)x_F,\qquad
\lambda S_i=\lambda V_i=U_i A_i d_i.
$$

Here $T_0$ is the steam condensation temperature and $T_i$ the boiling temperature in effect $i$. Fix $T_0>T_n$ and write $D=T_0-T_n$. The design variables are the drops $d_i=T_{i-1}-T_i$, subject to prescribed minima $m_i>0$:

$$
d_i\ge m_i,\qquad \sum_{i=1}^n d_i=D.
$$

**Capacity and steam economy.** Every feasible design has $S=V_i=(F/n)(1-x_F/x_P)>0$ for all $i$. With rates in kilograms per hour, its capacity is $\sum_i V_i=F(1-x_F/x_P)$ and its steam economy is $(\sum_i V_i)/S=n$.

**Minimum area.** A design exists exactly when $D\ge\sum_i m_i$. At equality the only feasible drops are $d_i=m_i$. For $D>\sum_i m_i$, set $Q=\lambda S$ and $b_i=\sqrt{Q/U_i}$. There is a unique $c>0$ satisfying

$$
\sum_{i=1}^n\max\{m_i,c b_i\}=D.
$$

The unique drops minimizing the total heating area and the minimum value are

$$
d_i^*=\max\{m_i,c b_i\},\qquad
\min\sum_{i=1}^n A_i=\sum_{i=1}^n\frac{b_i^2}{d_i^*}.
$$

## Depends on

- [Single-effect evaporator](single-effect-evaporator.md)

## Proof depends on

- [Sedrakyan's inequality for finite sums](../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sedrakyan-inequality-for-finite-sums.md)
- [Weighted Cauchy Schwarz Equality](../../../Algebra/not-yet-classified/sq-sum-abs-le-sum-sq-div-and-eq-iff.md)

## Expansion

- The parallel-feed material and heat balances, including the boundary case for the available temperature span.
- Existence and uniqueness of the scale $c$, the area bound with binding minimum drops and its equality conditions.
- Design and operating optima with unequal latent heats, feed preheating costs or boiling-point elevation.

## Sources

- NPTEL, [*Design of Evaporator*](https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec2/3.html), course 103103027, Module 3, Lecture 2, §4, opening paragraph, for the definitions of capacity and steam economy.
- NPTEL, [*Design of Evaporator*](https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec3/1.html), course 103103027, Module 3, Lecture 3, §7.1, opening paragraph and list of assumptions, for the heating and loss conventions.
- [Single-effect evaporator](single-effect-evaporator.md), for the individual balance conventions. The capacity, steam economy and minimum-area result for the stated parallel-feed model are derived here.
