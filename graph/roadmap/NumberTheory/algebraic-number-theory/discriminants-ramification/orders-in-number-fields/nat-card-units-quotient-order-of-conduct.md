# The units of $(\mathbb{Z} + f\mathcal{O}_K)/\mathfrak{c}$

Let $K \neq \mathbb{Q}$ be a
number field ($[K : \mathbb{Q}] \geq 2$) with ring of integers $\mathcal{O}_K$, let $f$ be a
positive integer, let $O = \mathbb{Z} + f\mathcal{O}_K$ (`NumberField.orderOfConductor`) and let
$\mathfrak{c} = f\mathcal{O}_K$ be its conductor (`NumberField.conductorIdeal_orderOfConductor`),
viewed as an ideal of $O$. Then the unit group of $O/\mathfrak{c}$ has $\varphi(f)$ elements,
$\varphi$ being Euler's totient function, as
$O/\mathfrak{c} \cong \mathbb{Z}/f\mathbb{Z}$
(`NumberField.quotientLift_intCastRingHom_bijective_orderOfConductor`).

K. Conrad, *The conductor ideal of an order*, Remark 2.3 (p. 3): "$O/a = (\mathbb{Z} + a)/a
\cong \mathbb{Z}/c\mathbb{Z}$ as rings" for $a = c\mathcal{O}_K$.
