# Injectivity of the restriction to the separable closure of k((π))

Let $\bar K$, $R$, $E_0 = k((\pi))$, its separable closure $E_0^s$ in $\operatorname{Frac} R$, $H_{K_0}$ and the homomorphism $H_{K_0} \to \operatorname{Gal}(E_0^s/E_0)$, $g \mapsto g|_{E_0^s}$, be as in [The Galois action on k((π)) and its separable closure in Frac R](galois-action-on-the-separable-closure-of-e0.md), and let $C$ be the completion of $\bar K$, as in [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md). If $g \in H_{K_0}$ satisfies $g(a) = a$ for every $a \in E_0^s$, then $g = 1$: the homomorphism $g \mapsto g|_{E_0^s}$ is injective.

## Depends on

- [The Galois action on k((π)) and its separable closure in Frac R](galois-action-on-the-separable-closure-of-e0.md), for the setting and the restriction homomorphism
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md), for $C$

## Proof depends on

- [The separable closure of k((π)) is dense in Frac R](density-of-the-separable-closure-of-e0.md), with the continuity of the action of $g$ on $\operatorname{Frac} R$ ([Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md)), so that $g$ fixes $\operatorname{Frac} R$ pointwise
- [Fontaine's ring R and its valuation](../../period-rings/ring-r-and-b-dr/the-ring-r.md), for the surjectivity of $x \mapsto x^{(0)}$ from $\operatorname{Frac} R$ onto $C$, whence $g$ acts trivially on $C$, hence on $\bar K$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, 2022 version (preface dated May 24, 2022),
  <http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  - proof of Theorem 5.13, p. 123 (injectivity): an element $g$ of the kernel fixes $E_0^s$, hence all of $\operatorname{Fr} R$ by density and continuity; writing $a = (a^{(n)})_n$ with $a^{(n)} \in C$, it fixes $a^{(0)}$, and as $\theta_0 \colon \operatorname{Fr} R \to C$ is surjective, $g$ acts trivially on $C$, hence on $\overline{K}$, so $g = 1$.
