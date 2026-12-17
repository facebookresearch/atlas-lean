# A uniformly definable family of finite sets containing every initial segment defines the natural numbers

Let $R$ be a commutative integral domain with identity in which the nonnegative integer multiples of $1_R$ are all distinct. Identify $\mathbb N=\{0,1,2,\ldots\}$ with those multiples. Let $\phi(x;\bar y)$ be a first-order formula in the language $\{+,\cdot,0,1\}$ with equality, with a finite tuple of parameter variables $\bar y$ and no parameters from $R$ built into the formula. Suppose every fiber $\{x\in R:R\models\phi(x;\bar b)\}$, for $\bar b$ a tuple from $R$ of the same length as $\bar y$, is finite. Suppose also that for each $n\in\mathbb N$ some fiber is exactly $\{0,1,\ldots,n\}$. Then $\mathbb N$ is defined in $R$ without parameters by the following formula in the free variable $u$, with each entry of $\bar y$ and the variable $x$ quantified over $R$:

$$\exists\bar y\,\bigl(\phi(0;\bar y)\land\forall x\,[\phi(x;\bar y)\Rightarrow(x=u\lor\phi(x+1;\bar y))]\bigr).$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Jochen Koenigsmann, "Undecidability in number theory", in Model Theory in Algebra, Analysis and Arithmetic, Lecture Notes in Mathematics 2111, Springer (2014), doi:10.1007/978-3-642-54936-6_5; arXiv:1309.0441v1, Section 2.4, Lemma 2.15, p. 17.
