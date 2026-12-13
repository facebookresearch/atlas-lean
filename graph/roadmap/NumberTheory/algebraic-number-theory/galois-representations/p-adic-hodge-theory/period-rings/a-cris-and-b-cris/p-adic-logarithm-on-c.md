# The Iwasawa logarithm on C^×

This node is still to be broken down. Let $K$ be a $p$-adic field in the sense of Fontaine–Ouyang and $C$ the completion of $\bar K$, with $v(p) = 1$. The series $\log x = \sum_{n \ge 1} (-1)^{n-1}(x - 1)^n/n$ converges for $x \in 1 + \mathfrak{m}_C$ and defines a continuous homomorphism $\log \colon 1 + \mathfrak{m}_C \to C$. It is surjective, its kernel is the group $\mu_{p^\infty}(C) = \mu_{p^\infty}(\bar K)$ of $p$-power roots of unity, and $\log x = p^{-m} \log(x^{p^m})$. It extends uniquely to a homomorphism $\log_p \colon C^\times \to C$ (the Iwasawa logarithm) that vanishes on the Teichmüller lifts of $\bar k^\times$ and with $\log_p p = 0$.

## Remarks

See also on main: [Log Series](../../../fontaine-s-map-and-de-rham-period-rings/log-series.md).

See also on main: [`log(1 + y)`](../../../fontaine-s-map-and-de-rham-period-rings/log-one-add.md).

## Depends on

None among the pages.

## Proof depends on

None among the pages.

## Expansion

A good expansion states and links:

- the identity (7.5) of truncated logarithm series modulo terms of high degree (Fontaine–Ouyang, Lemma 7.9), giving $\log(xy) = \log x + \log y$;
- the bijection $\log \colon 1 + p^c\mathcal{O}_C \to p^c\mathcal{O}_C$ with inverse $\exp$ for $c > 1/(p-1)$. Fontaine–Ouyang's (7.7) states it with $c = 1$, which needs $p \ne 2$: for $p = 2$, $\log(-1) = 0$. Surjectivity of $\log$ onto $C$ then uses $p^m$-th roots in the algebraically closed field $C$ (Theorem 4.2);
- the extension steps (7.8)–(7.10);
- the kernel on $1 + \mathfrak{m}_C$ (Exercise 7.10).

The statement rests only on Fontaine–Ouyang's book draft, cited below as context; it would be settled by a published treatment of the Iwasawa logarithm, of which no readable copy is written on main.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>: §7.1.4, Lemma 7.9 (p. 157), steps (a)–(d) with (7.6)–(7.10) and Exercise 7.10 (p. 158); Theorem 4.2 (p. 87).
