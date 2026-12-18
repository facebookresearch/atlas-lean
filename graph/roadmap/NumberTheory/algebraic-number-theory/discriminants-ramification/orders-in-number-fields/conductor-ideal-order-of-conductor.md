# The conductor of $\mathbb{Z} + f\mathcal{O}_K$

Let $K \neq \mathbb{Q}$ be a number field
($[K : \mathbb{Q}] \geq 2$) with ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), and let
$f$ be a natural number. Then the conductor
$\{x \in \mathcal{O}_K : x\mathcal{O}_K \subseteq \mathbb{Z} + f\mathcal{O}_K\}$ of
$\mathbb{Z} + f\mathcal{O}_K$ (`NumberField.orderOfConductor`; the conductor is
`Subalgebra.conductorIdeal` of $\mathbb{Z} + f\mathcal{O}_K$ viewed as a subring of
$\mathcal{O}_K$) is the principal ideal $f\mathcal{O}_K$.

K. Conrad, *The conductor ideal of an order*, Example 2.2 (p. 2): "consider $a = c\mathcal{O}_K$
with $c \in \mathbb{Z}^+$ and take $K \neq \mathbb{Q}$, so $n = [K : \mathbb{Q}] \geq 2$. We will
show the order $O = \mathbb{Z} + c\mathcal{O}_K$ has conductor $c\mathcal{O}_K$", concluding
"$O = \mathbb{Z} + c\mathcal{O}_K \implies \mathfrak{c}_O = c\mathbb{Z} + c\mathcal{O}_K =
c\mathcal{O}_K$" (with the conductor of Definition 1.1, p. 1). Conrad uses a $\mathbb{Z}$-basis
of $\mathcal{O}_K$ containing $1$; here we use that $\mathcal{O}_K/\mathbb{Z}$ is a nonzero free
abelian group. No positivity hypothesis on $f$ is needed: for $f = 0$ both sides are $0$.
