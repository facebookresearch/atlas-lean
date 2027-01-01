# Weighted mass bound on the strip edges

**Lemma (Claude, §6.3, Lemma 6.1).** Let $c\ge40$, $c'=c-1$, and $a=c'/12$. Define the open strip $S=\{b\in\mathbb C:|\operatorname{Im}b|<1/2\}$ and its closure $\overline S=\{b\in\mathbb C:|\operatorname{Im}b|\le1/2\}$. For an admissible functional $g\in\overline{\mathcal A}$, the real-axis function $G(x)=g(c'x^2/3)$, $x\in\mathbb R$, has a holomorphic continuation $G$ to $S$ that extends continuously to $\overline S$. Let $V$ be the Cardy weight and $M[g]=\int_0^\infty |g(t)|V(t)\,dt$. There is an absolute constant $C$ such that for every $b\in\mathbb C$ with $\operatorname{Im}b=\pm 1/2$,

$$
|G(b)|\le C a c'M[g].
$$

The proof of Lemma 6.1 (p. 89) bounds $|G(b)|$ by $2\pi\int_0^\infty |g(t)|K_a(t)\,dt$, where $K_a$ is the Cardy kernel at parameter $a$. On $t\ge4/c'$, Lemma B.2(b) gives $K_a(t)\le78ac'V(t)$. On the interval from $0$ to $4/c'$, Lemma B.3 instead bounds the integral of $|g|K_a$ by $87M[g]$. Combining the two estimates gives $2\pi(87+78ac')M[g]$, which is at most $Cac'M[g]$ because $c\ge40$.

## Depends on

- [Odd radial functionals, vacuum feasibility, and last sign threshold](functional-class.md)
- [Cardy weight](cardy-weight-2.md)
- [Cardy-weighted mass](cardy-mass.md)

## Proof depends on

- [Cardy Kernel](cardy-kernel.md)

## Sources

- Claude (Anthropic), *The spinless modular bootstrap at large central charge*, version 1 (November 2026), [proof of Lemma 6.1, using (B.2) and Lemmas B.2(b) and B.3, p. 89](https://hexagonmath.org/pdf/2611.00174v1#page=89).
