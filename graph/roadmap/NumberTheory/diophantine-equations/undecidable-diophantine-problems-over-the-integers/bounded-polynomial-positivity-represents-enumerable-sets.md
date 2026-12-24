# Bounded polynomial positivity represents every recursively enumerable set

Let $A\subseteq\mathbb N_0=\{0,1,2,\ldots\}$ be recursively enumerable, meaning that some Turing machine halts on precisely the inputs in $A$. There exist polynomials $F\in\mathbb Z[a,b,c]$ and $W\in\mathbb Z[a,b,c,f]$, fixed independently of the input $a$, such that for every $a\in\mathbb N_0$,

$$
a\in A\quad\Longleftrightarrow\quad\exists b,c\in\mathbb N_0\ \ \forall f\in\mathbb N_0:\ f\le F(a,b,c)\ \Longrightarrow\ W(a,b,c,f)>0.
$$

The upper bound is inclusive. The comparison is in $\mathbb Z$; at a triple with $F(a,b,c)<0$, there are no values of $f$ to test.

## Depends on

- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Two nonnegative parameters represent enumerable sets by intervals](two-parameter-interval-representation-of-enumerable-sets.md)
- [One bounded product test for simultaneous interval conditions](shifted-product-test-for-interval-multiples.md)

## Sources

- Yuri Matiyasevich and Julia Robinson, *Two Universal 3-Quantifier Representations of Recursively Enumerable Sets*, Teoriya Algorifmov i Matematicheskaya Logika (1974), pp. 112–123, [English translation](https://arxiv.org/abs/0802.1052v1), §§1–2 for the domains and formula (2), and §7, Theorem 2.
