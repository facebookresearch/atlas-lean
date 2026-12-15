# One-step computation and rewriting in the homogeneous monoid construction

Use the machine $\mathcal M$, primed symbols, and rewriting system $(A,\mathcal R)$ of the [Cain–Malheiro construction](cain-malheiro-rewriting-system.md), writing $\mathcal R=R$ for its rules. For a word $u=x_1\cdots x_k$, put $u'=x_1'\cdots x_k'$. Configurations $uqv$ and $uq\widetilde v$ are identified when $v$ and $\widetilde v$ become the same word after removing trailing blanks. Write $\Longrightarrow_{\mathcal M}$ for one computation step on these classes: apply one transition of $\delta$, extending the recorded tape with blank cells when necessary, and then identify representatives that differ only in trailing blanks. Write $\to_{\mathcal R}^{*}$ for the [reflexive transitive closure](../../../Logic/first-order-logic/term-rewriting/abstract-reduction-system.md) of the reduction relation. Let $u_1q_1v_1$ and $u_2q_2v_2$ be configurations of $\mathcal M$, with $q_1\ne q_a$. Let $\widehat v_1$ and $\widehat v_2$ satisfy $v_i=\widehat v_i b^{\alpha_i}$ for $i=1,2$, where $b$ is the blank symbol and each $\alpha_i\in\mathbb N$ is maximal. Assume $1+|u_1|-|u_2|+|\widehat v_1|-|\widehat v_2|\geq0$. Then

$$
u_1q_1v_1\Longrightarrow_{\mathcal M}u_2q_2v_2
\quad\Longleftrightarrow\quad
h'u_1'q_1\widehat v_1hd
\to_{\mathcal R}^{*}
d^{1+|u_1|-|u_2|+|\widehat v_1|-|\widehat v_2|}
h'u_2'q_2\widehat v_2h,
$$

where the reduction on the right uses rules from Groups I and III.

In this case, $1+|u_1|-|u_2|+|\widehat v_1|-|\widehat v_2|$ belongs to $\{0,1,2\}$. Here $|t|$ denotes the length of a word $t$.

## Depends on

- [The Cain–Malheiro rewriting system](cain-malheiro-rewriting-system.md)
- [Abstract reduction system](../../../Logic/first-order-logic/term-rewriting/abstract-reduction-system.md)

## Proof depends on

None.

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 4.2, Lemma 4.4 and its Group I and Group III rule cases, in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
