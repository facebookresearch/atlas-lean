# Rational maps can be selected effectively by a complete prefix code

Let $A$ be a finite nonempty alphabet and $n\ge 1$ an integer. Let $\alpha_1,\ldots,\alpha_n$ be distinct finite words over $A$ whose cylinders $\{\alpha_i\omega:\omega\in A^{\mathbb N}\}$ partition $A^{\mathbb N}$, where juxtaposition denotes concatenation. For $1\le i\le n$, let $T_i$ be a nondegenerate asynchronous transducer on $A$ with output map $f_i$. The following finite table construction works for every such input: take disjoint copies of the $T_i$ and add one state for each proper prefix of a codeword, starting at the empty prefix. Each dispatch transition extends the prefix by one input letter without emitting output. When the extended prefix equals $\alpha_i$, the transition enters the initial state of the copy of $T_i$ instead. If the empty word itself is a codeword, it is the only one, and the construction just returns $T_1$. The resulting transducer is nondegenerate and has output map $f$ satisfying $f(\alpha_i\omega)=f_i(\omega)$ for every $1\le i\le n$ and $\omega\in A^{\mathbb N}$.

## Depends on

- [Asynchronous transducers and their rational maps](asynchronous-transducer.md)

## Proof depends on

None.

## Sources

- J. Belk and C. Bleak, "Some undecidability results for asynchronous transducers and the Brin–Thompson group 2V", Transactions of the American Mathematical Society 369 (2017), 3157–3172, doi:10.1090/tran/6963; arXiv:1405.0982v1, Proposition 5.3, p. 10.
