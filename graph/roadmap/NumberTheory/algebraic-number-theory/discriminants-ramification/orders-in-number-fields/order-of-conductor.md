# The order $\mathbb{Z} + f\mathcal{O}_K$

Let $K$ be a number field with ring of integers
$\mathcal{O}_K$ (`integralClosure ℤ K`) and let $f$ be a natural number. This is the subring

$$\mathbb{Z} + f\mathcal{O}_K = \{m + fy : m \in \mathbb{Z},\ y \in \mathcal{O}_K\}$$

of $K$, as a $\mathbb{Z}$-subalgebra of $K$. For $f > 0$ it is an order of $K$
(`NumberField.isOrder_orderOfConductor`), and for $K \neq \mathbb{Q}$ its conductor is
$f\mathcal{O}_K$ (`NumberField.conductorIdeal_orderOfConductor`); for $f = 0$ it is $\mathbb{Z}$.

K. Conrad, *The conductor ideal of an order*, Example 2.2 (p. 2): "consider $a = c\mathcal{O}_K$
with $c \in \mathbb{Z}^+$ and take $K \neq \mathbb{Q}$ [...] We will show the order
$O = \mathbb{Z} + c\mathcal{O}_K$ has conductor $c\mathcal{O}_K$."
