# Swapping two nonzerodivisors identifies the multiplication kernels

**Lemma (Altman–Kleiman, proof of Proposition (17.27), p. 105).** Let $R$ be a commutative Noetherian ring with identity, $M$ a finitely generated $R$-module, and $\mathfrak p$ a prime ideal of $R$. Let $x,y\in\mathfrak p$ each act injectively on $M$. For $t\in R$, write $tM=\{tm:m\in M\}$ and let $\mu_t$ denote multiplication by $t$ on the indicated module. The snake-lemma connecting map gives an $R$-module isomorphism

$$\ker(\mu_y:M/xM\to M/xM)\cong\ker(\mu_x:M/yM\to M/yM).$$

## Depends on

- [Noetherian ring](../../noetherian-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Prime ideal of a commutative ring](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Quotient module](../../../../Algebra/modules/quotient-module.md)

## Proof

Use two copies of the exact sequence $0\to M\xrightarrow{\mu_x}M\to M/xM\to 0$ as the rows of a commutative diagram, with multiplication by $y$ as each vertical map. The rows are exact because $x$ acts injectively on $M$. In the first two columns, the kernels are zero because $y$ acts injectively on $M$, and both cokernels are $M/yM$. The map between those cokernels is multiplication by $x$. Thus the snake lemma gives an injection from the kernel in the last column into $M/yM$, with image exactly the kernel of multiplication by $x$ there.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, proof of Proposition (17.27), p. 105, the diagram with horizontal multiplication by $x$ and vertical multiplication by $y$, and the application of the snake lemma (5.13).
