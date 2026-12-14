# The pushdown witness language for infix-density

Before a marker, a word of the witness language carries one block for each selected block $y_j$ of a factorization of the rest of the word, saying where the error in $y_j$ sits and how far $y_j$ starts from the end of the previous selected block.

**Definition.** Let $\Sigma$, $T$ and $L_{na}(p)$ be as in [computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md), let $\%$, $e$ and $\triangleright$ be three letters outside $\Sigma$, and put $\Sigma_1 = \Sigma \cup \{\%, e, \triangleright\}$. The language $L' \subseteq \Sigma_1^*$ consists of the words

$$
r_m r_{m-1} \cdots r_1 \triangleright u_0 y_1 u_1 \cdots y_m u_m , \qquad m \ge 0,
$$

in which

- $u_0, \ldots, u_m$ are words over $\Sigma_1$ with no infix in $T$;
- $y_1, \ldots, y_m$ lie in $T$;
- $r_j = \%^{p_j} e^{q_j}$ with $p_j \ge 1$ and $q_j = |u_{j-1}|$, and $y_j \in L_{na}(p_j)$, for $1 \le j \le m$.

For $m = 0$ this is the word $\triangleright u_0$ with $u_0$ having no infix in $T$.

## Depends on

- [Computation histories of a fixed Turing machine](computation-histories-of-a-fixed-machine.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, "On the Density of Context-Free and Counter Languages", *International Journal of Foundations of Computer Science* 29(2):233–250, 2018, doi:[10.1142/S0129054118400051](https://doi.org/10.1142/S0129054118400051); numbering of arXiv:1903.03001v1: Proposition 9 in Section 3, the language $L'$ its proof defines.
