# Maps out of a standard étale presentation

Let $R$ be a commutative ring with identity, $(f,g)$ a standard étale pair, and $S$ any commutative unital $R$-algebra. Write $B=R[X][Y]/(f(X),Yg(X)-1)$. Evaluation at the class of $X$ is a bijection

$$
\operatorname{Hom}_{R\text{-alg}}(B,S)\ \simeq\ \{x\in S:f(x)=0,\;g(x)\in S^\times\}.
$$

The map corresponding to $x$ sends $X$ to $x$ and $Y$ to $g(x)^{-1}$. Coefficients are evaluated using $R\to S$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.144.1, Tag 00UB](https://stacks.math.columbia.edu/tag/00UB), for the standard étale localization of a polynomial quotient.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.9.3, Tag 00CP](https://stacks.math.columbia.edu/tag/00CP), for the universal mapping property once the elements to invert have unit images.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (11.13), proof on p. 68, for the image of the generator representing the inverse.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [StandardEtalePair.homEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/StandardEtale.lean#L141 "StandardEtalePair.homEquiv").
