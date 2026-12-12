# Formulas encoding a word rewriting system under a subexponential

Let $\Sigma$ be a subexponential signature of the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md), let $s$ be a label of $\Sigma$, and let $P$ be a word rewriting system over an alphabet $\mathfrak{A}$: a finite set of [rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md) $\langle \alpha, \beta \rangle$, pairs of words over $\mathfrak{A}$. The letters of $\mathfrak{A}$ are taken as distinct variables of the calculus. The page assumes that $P$ has [nonempty sides](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md), and that a product $A_1 \cdot \ldots \cdot A_n$ of $n \ge 2$ formulas is bracketed to the left, as $(\cdots((A_1 \cdot A_2) \cdot A_3) \cdots) \cdot A_n$, while for $n = 1$ it is $A_1$. Let

$$
\mathcal{B}_P = \{ (u_1 \cdot \ldots \cdot u_k) / (v_1 \cdot \ldots \cdot v_m) \mid \langle u_1 \ldots u_k, v_1 \ldots v_m \rangle \in P \}.
$$

For an enumeration $B_1, \ldots, B_n$ of $\mathcal{B}_P$ without repetition, the sequence of formulas encoding $P$ under ${!}^s$ is

$$
\Phi = \mathbf{1} / {!}^s B_1, {!}^s B_1, \ldots, \mathbf{1} / {!}^s B_n, {!}^s B_n,
$$

a sequence of $2n$ formulas of $\mathrm{SLC}^{\mathbf{1}}_\Sigma$.

## Remarks

The source states: "A word rewriting system over alphabet $\mathfrak{A}$ is a finite set $P$ of pairs of words over $\mathfrak{A}$. Elements of $P$ are called rewriting rules and are applied as follows: if $\langle \alpha, \beta \rangle \in P$, then $\eta \, \alpha \, \theta \Rightarrow \eta \, \beta \, \theta$ for arbitrary (possibly empty) words $\eta$ and $\theta$ over $\mathfrak{A}$. The relation $\Rightarrow^*$ is the reflexive transitive closure of $\Rightarrow$." (p. 21), and: "Let $P$ be the word rewriting system from Theorem 9 and consider all elements of $\mathfrak{A}$ as variables of the Lambek calculus. We convert rewriting rules of $P$ into Lambek formulae in the following way: $\mathcal{B} = \{ (u_1 \cdot \ldots \cdot u_k) / (v_1 \cdot \ldots \cdot v_m) \mid \langle u_1 \ldots u_k, v_1 \ldots v_m \rangle \in P \}$. If $\mathcal{B} = \{ B_1, \ldots, B_n \}$ (we can take any ordering of $\mathcal{B}$), let $\Phi = \mathbf{1} / {!}^s B_1, {!}^s B_1, \ldots, \mathbf{1} / {!}^s B_n, {!}^s B_n$." (p. 22).

The page adds that $P$ has nonempty sides and that products are bracketed to the left; the source writes the products without brackets and does not treat rules with an empty side.

## Depends on

- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)
- [Rewriting rules](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/rule.md)
- [Rewriting systems with nonempty sides](../../../../TheoryOfComputation/undecidable-problems/string-rewriting-systems/nonempty-rules.md)

## Proof depends on

None.

## Sources

- M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators and quotes refer to that preprint: Section 7, p. 21 (word rewriting systems), and p. 22 (the formulas $\mathcal{B}$ and the sequence $\Phi$).
