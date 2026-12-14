# Kolaitis–Vardi zero-one law for infinitary logic with finitely many variables

Every sentence of the infinitary logic with finitely many variables, and therefore every sentence of least, inflationary or partial fixed-point logic, has asymptotic probability 0 or 1 over finite structures with the uniform labelled distribution.

**Theorem (Kolaitis and Vardi, 1992).** Let $\sigma$ be a finite relational vocabulary all of whose relation symbols have positive arity (no nullary symbols, and no built-in order or other fixed relations), and let $\mu_n(\varphi)$ be the fraction of $\sigma$-structures with universe $\{1, \dots, n\}$ that satisfy a sentence $\varphi$, all such labelled structures being equally likely. For every sentence $\varphi$ of $L^\omega_{\infty\omega} = \bigcup_k L^k_{\infty\omega}$, the infinitary logic with arbitrary conjunctions and disjunctions but with at most $k$ distinct variables for some finite $k$, the limit $\mu(\varphi) = \lim_{n \to \infty} \mu_n(\varphi)$ exists and is $0$ or $1$. Since least, inflationary and partial fixed-point logic embed into $L^\omega_{\infty\omega}$ on finite structures, each of these logics also has the zero-one law. (With a nullary symbol $p$ the sentence $p$ would have probability $1/2$ for every $n$, which is why nullary symbols are excluded.)

## Expansion

For every $k$ the $k$-extension axioms, which hold in almost all finite structures, determine the $L^k_{\infty\omega}$-theory: any two structures satisfying all $k$-extension axioms are $L^k_{\infty\omega}$-equivalent, because Duplicator wins the infinite $k$-pebble game on them by repeatedly invoking extension axioms. The embedding of fixed-point logics uses that on finite structures every stage of a fixed-point induction is definable with boundedly many variables.

Key unstated prerequisites needed before this node is ready for formalization:

- Extension axioms and their almost-sure validity
- Infinite $k$-pebble games characterizing $L^k_{\infty\omega}$-equivalence
- Embedding of fixed-point logics into finite-variable infinitary logic on finite structures

## Depends on

- [Zero-one law for first-order logic](../../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md)

## Proof depends on

- [Zero-one law for first-order logic](../../../../Logic/model-theory/zero-one-law-for-first-order-logic/zero-one-law.md)

## Sources

- Ph. G. Kolaitis and M. Y. Vardi, "Infinitary logics and 0–1 laws", Information and Computation 98(2) (1992), 258–294, [doi:10.1016/0890-5401(92)90021-7](https://doi.org/10.1016/0890-5401%2892%2990021-7) (main theorem on the 0–1 law for $L^\omega_{\infty\omega}$).
