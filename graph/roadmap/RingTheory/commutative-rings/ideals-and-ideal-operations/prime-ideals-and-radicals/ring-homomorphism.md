# Ring homomorphism

Let $R$ and $S$ be semirings with an identity element whose multiplication need not be associative or commutative: addition is commutative and associative with neutral element $0$, multiplication distributes over addition on both sides, $0\cdot x=x\cdot 0=0$, and $1\cdot x=x\cdot 1=x$. A *ring homomorphism* $\varphi\colon R\to S$ is a map with $\varphi(0)=0$ and $\varphi(1)=1$ that is additive and multiplicative: $\varphi(x+y)=\varphi(x)+\varphi(y)$ and $\varphi(xy)=\varphi(x)\varphi(y)$ for all $x,y\in R$.

When $S$ is a ring, the condition $\varphi(0)=0$ follows from additivity, and Mathlib's [`RingHom.mk'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Hom/Defs.lean#L540 "RingHom.mk'") builds the homomorphism without it. In particular, for [commutative rings with identity](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md) $R$ and $R'$, a ring homomorphism, or *ring map*, is a map $\varphi\colon R\to R'$ with $\varphi(1)=1$ that is additive and multiplicative (Altman and Kleiman, (1.1)).

## Sources

- Mathlib, [`RingHom`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Hom/Defs.lean#L308 "RingHom").
- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, Worldwide Center of Mathematics, version of September 1, 2013, https://web.mit.edu/18.705/www/13Ed.pdf (PDF sha256 `d3273e492ae9f1fd26d05c54755e20cd5b2707975a3857be3ab31ae11a8376fc`), (1.1), p. 1.
