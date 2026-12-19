# Multiplying a standard bitableau by the corner entry

**Lemma (Bruns–Conca, §2, Proposition 2.2, proof, p. 13).** Let $X=(X_{ij})$ be an $m\times n$ matrix of indeterminates over a field $K$, and fix $2\le t\le\min(m,n)$. Represent a bitableau by a finite sequence of positive-size minors of $X$, written as a product. Omit any trailing empty minors before appending a factor. A size-$s$ minor is indexed by a strictly increasing list of $s$ row indices in $\{1,\ldots,m\}$ and a strictly increasing list of $s$ column indices in $\{1,\ldots,n\}$. A bitableau is standard if each factor has size at least that of the next factor and, in every position of the next factor, both indices of the preceding factor are at most the corresponding indices of the next one. For a bitableau with factor sizes $s_1,\ldots,s_u$, its weight $\gamma_t$ is $\sum_{a=1}^u\max\{s_a-t+1,0\}$. Let $\Sigma$ be a standard bitableau. Appending the size-one minor $X_{mn}$ to $\Sigma$ gives a standard bitableau of the same weight.

## Proof

The appended minor has only one index position, with row index $m$ and column index $n$. Every retained factor has size at least one, and its first row and column indices are at most $m$ and $n$, respectively. Thus the final pair of factors satisfies the standardness inequalities, and all earlier pairs are unchanged. If the original product is empty, there are no pairs to check. The appended factor contributes $\max\{2-t,0\}=0$ to the weight.

## Depends on

- [The straightening law for standard bitableaux](straightening-standard-products.md), for the order on minors and the definition of a standard bitableau.

## Sources

- Winfried Bruns and Aldo Conca, [*Gröbner bases and determinantal ideals*](https://arxiv.org/pdf/math/0302058v3), arXiv:math/0302058v3 (11 August 2003), §1, pp. 3–4 (order on minors and standard products), and Theorem 1.10, proof, p. 10 (standardness after multiplication); §2, Proposition 2.2, proof, p. 13 (weight preservation). Published in *Commutative Algebra, Singularities and Computer Algebra* (2003), 9–66.
