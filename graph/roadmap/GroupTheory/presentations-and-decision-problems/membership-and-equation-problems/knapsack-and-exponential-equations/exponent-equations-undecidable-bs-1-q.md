# Systems of exponent equations are undecidable in solvable Baumslag–Solitar groups

For every $q \ge 2$, no algorithm decides whether a system of exponent equations $g_{i1}^{x_{i1}} \cdots g_{id_i}^{x_{id_i}} = h_i$, with exponent variables over $\mathbb{N}$ that may repeat, has a solution in $\mathrm{BS}(1, q)$; knapsack itself is NP-complete there.

Let $\mathrm{BS}(1, q) = \langle a, t \mid t a t^{-1} = a^q \rangle$. A system of exponent equations over a group $G$ is a conjunction

$$
\bigwedge_{i=1}^n g_{i1}^{x_{i1}} g_{i2}^{x_{i2}} \cdots g_{id_i}^{x_{id_i}} = h_i
$$

with $g_{ij}, h_i \in G$ and variables $x_{ij}$ ranging over $\mathbb{N}$, where, unlike in the knapsack problem, a variable may occur several times. $\mathrm{ExpEq}(G)$ asks whether such a system has a solution.

**Theorem.** For every $q \ge 2$, $\mathrm{ExpEq}(\mathrm{BS}(1, q))$ is undecidable (Theorem 5.1 of the source).

The source also proves that the knapsack problem for $\mathrm{BS}(1, q)$ is NP-complete (Theorem 4.1) and that its power word problem is in DLOGTIME-uniform $\mathrm{TC}^0$ (Theorem 3.1, stated for the matrix groups $T(\alpha)$, which include $\mathrm{BS}(1, q)$ as $T(q)$).

## Depends on

- [Solvable system of exponent equations](solvable-system-of-exponent-equations.md)
- [Solvable knapsack instance with natural exponents](knapsack-instance-with-natural-exponents.md)
- [Group](../../../group-basics/group.md)
- [The Baumslag–Solitar group BS(1, n)](../../../profinite-and-topological-groups/subgroup-separability-of-baumslag-solitar-groups/bs1.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on


- [Addition encoded by powers in a Baumslag–Solitar group](bs1q-addition-encoding.md)
- [Strict order encoded by an exponent equation in a Baumslag–Solitar group](bs1q-strict-order-encoding.md)
- [Multiplication by a power of the base encoded by conjugation](bs1q-exponential-scaling-encoding.md)
- [Truth of a finite conjunction of first-order formulas](../../../../Logic/first-order-logic/truth-of-a-finite-conjunction.md)

## Expansion

The linked pages give the three atomic translations used in Theorem 5.1. The arithmetic side of the reduction still needs the Büchi–Senger undecidability theorem for the existential theory of $(\mathbb N,+,(x,y)\mapsto x\cdot 2^y)$ (Corollary 5), the extension of its proof to $(x,y)\mapsto x\cdot q^y$ for each integer $q\ge 2$, and the reduction from arbitrary existential sentences to satisfiability of conjunctions with atoms $x+y=z$, $x<y$, and $xq^y=z$.

Two related results noted in Section 1.3 also lack supporting pages. For a finitely generated group $G$, knapsack in the restricted wreath product $\mathbb Z\wr G$ is decidable exactly when solvability of systems of exponent equations in $G$ is decidable; the source points to Ganardi, König, Lohrey and Zetzsche, Proposition 3.1 and Theorem 5.3. Solvability of systems of exponent equations in the discrete Heisenberg group is undecidable, as shown by König, Lohrey and Zetzsche.

## Sources

- M. Ganardi, M. Lohrey and G. Zetzsche, "Knapsack and the power word problem in solvable Baumslag–Solitar groups", International Journal of Algebra and Computation 33 (2023), no. 3, 617–639, https://doi.org/10.1142/S0218196723500285; read in arXiv:2002.03837v3, whose numbering is used here (Theorems 3.1, 4.1 and 5.1 and Section 1 of arXiv:2002.03837v3).
