# Compositions of intersections and marked concatenation

Fix $n\geq 2$ language variables $L_1,\ldots,L_n$. A *$(\cap,\sharp)$-composition* in these variables is a finite expression of the form

$$
\beta_1\sharp\cdots\sharp\beta_r,\qquad r\geq 2,
\qquad \beta_j=L_{a_{j,1}}\cap\cdots\cap L_{a_{j,t_j}},
$$

where $1\leq t_j\leq n$ and the indices $a_{j,1},\ldots,a_{j,t_j}$ are distinct members of $\{1,\ldots,n\}$ for each $j$. Thus a block can consist of one variable, and the same variable may occur in different blocks. Substituting languages for the variables and taking the marked concatenation of the resulting intersections evaluates the expression, with $\sharp$ a single letter fresh for the input languages.

## Depends on

- [Marked concatenation of languages](marked-concatenation.md)

## Proof depends on

None.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, “Descriptional Complexity of Finite Automata – Selected Highlights”, *Fundamenta Informaticae* 191 (2024), 231–237, [§4, p. 235, definition of a $(\cap,\sharp)$-composition immediately before Theorem 4.2](https://arxiv.org/pdf/2301.03708v4#page=5).
