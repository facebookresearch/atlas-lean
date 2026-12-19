# Bernstein–Zelevinsky derivatives of representations of Gₙ and Pₙ

Let $F$ be a non-archimedean local field, $n \ge 1$ an integer, $G_k = \mathrm{GL}_k(F)$ with $G_0$ the trivial group, and $P_n$ the [mirabolic subgroup](mirabolic-subgroup-of-gl-n.md) of $G_n$. Write $\mathrm{Alg}\, H$ for the category of [smooth representations](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md) of an $\ell$-group $H$, and let [$\Psi^-$](bernstein-zelevinsky-psi-functors.md) and [$\Phi^-$](bernstein-zelevinsky-phi-functors.md) be the Bernstein–Zelevinsky [functors](../../../CategoryTheory/categories-and-functors/functor.md).

For $\tau$ in $\mathrm{Alg}\, P_n$ and $1 \le k \le n$, the $k$-th derivative of $\tau$ is $\tau^{(k)} = \Psi^- (\Phi^-)^{k-1}(\tau)$ in $\mathrm{Alg}\, G_{n-k}$, where $(\Phi^-)^{k-1}$ is the composite $\mathrm{Alg}\, P_n \to \mathrm{Alg}\, P_{n-1} \to \dots \to \mathrm{Alg}\, P_{n-k+1}$ and $(\Phi^-)^0$ is the identity. For $\pi$ in $\mathrm{Alg}\, G_n$, the derivatives are $\pi^{(0)} = \pi$ and $\pi^{(k)} = (\pi|_{P_n})^{(k)}$ for $1 \le k \le n$, where $\pi|_{P_n}$ is the restriction to $P_n$. If $\pi^{(k)} \neq 0$ and $\pi^{(m)} = 0$ for all $m > k$, then $\pi^{(k)}$ is the highest derivative of $\pi$, and likewise for $\tau$.

## Depends on

- [Mirabolic subgroup of GLₙ](mirabolic-subgroup-of-gl-n.md)
- [Smooth and admissible representations of p-adic groups](../representations-of-p-adic-reductive-groups/smooth-representations-of-p-adic-groups.md)
- [The Bernstein–Zelevinsky functors Ψ⁻ and Ψ⁺](bernstein-zelevinsky-psi-functors.md)
- [The Bernstein–Zelevinsky functors Φ⁻ and Φ⁺](bernstein-zelevinsky-phi-functors.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Proof depends on

None.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I", Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §3.5 (the derivatives $\tau^{(k)}$ and the highest derivative), §4.3 (the derivatives $\pi^{(k)}$).
