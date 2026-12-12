# Linear integer constraints on strings

Fix a finite alphabet $\Sigma$. String variables take values in $\Sigma^*$, and integer variables take values in $\mathbb{N}$, including zero. An atomic integer constraint is an inequality

$$
a_1t_1 + \cdots + a_nt_n \le d,
$$

where the signed integers $a_1,\ldots,a_n,d$ are written in binary. Each $t_i$ is an integer variable, the length $|x|$ of a string variable, or the count $|x|_a$ of occurrences of a specified letter $a\in\Sigma$ in that variable. An integer constraint is a Boolean combination of these atoms. The inequality is evaluated over the integers after substituting the natural-valued variables, lengths, and counts.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, [POPL 2016](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1), §5 (variable sorts, Definition 5, and evaluation of the inequality after Definition 7).
