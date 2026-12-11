# The diagonal halting set is undecidable

Fix a standard enumeration $M_1,M_2,\ldots$ of deterministic Turing machines that take positive integer inputs. For $n\ge1$, let $\tau(n)$ denote the number of steps $M_n$ executes on input $n$, with $\tau(n)=\infty$ if that computation never halts. The set

$$
K=\{n\ge1:\tau(n)<\infty\}
$$

is undecidable: no Turing machine halts on every positive integer $n$ and correctly decides whether $M_n$ halts on that same input $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- X. Gu, J. H. Lutz and E. Mayordomo, [“Curves that must be retraced”](https://doi.org/10.1016/j.ic.2011.01.004), *Information and Computation* **209** (2011), 992–1006, [Construction 3.1(3), the diagonal halting problem](https://arxiv.org/abs/0802.4312v2).
