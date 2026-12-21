# Expected-cost and deviation-cost polynomials of a finite game

Let $G$ be a finite game: finitely many players $i$, finite strategy sets $S_i$, and real costs $c_i$ on pure profiles $s \in \prod_j S_j$. Introduce one real variable $x_{i,a}$ for each player $i$ and each $a \in S_i$. The *expected-cost polynomial* of player $i$ is

$$
E_i(x) = \sum_{s \in \prod_j S_j} c_i(s) \prod_{j} x_{j, s_j},
$$

and the *deviation-cost polynomial* of a pure strategy $a \in S_i$ is $D_{i,a}(x) = \sum_{s : s_i = a} c_i(s) \prod_{j \ne i} x_{j, s_j}$. The coefficients are the costs themselves, not their negatives. An empty sum is $0$ and an empty product is $1$, so no strategy set needs to be nonempty.

## Remarks

The polynomials' properties are stated on pages of their own:

- $E_i$ is [a sum of terms $x_{j,b}\,q_b$, one per strategy $b$ of player $j$, with no $q_b$ involving player $j$'s variables](../cost-polynomial-none-block-linear.md), so it is affine in each block $(x_{j,b})_{b \in S_j}$;
- [$D_{i,a}$ does not involve player $i$'s own block](../fst-ne-of-mem-vars-cost-polynomial-some.md);
- on independent mixed profiles, [$E_i$ evaluates to player $i$'s expected cost](../eval-cost-polynomial-none.md) and [$D_{i,a}$ to the expected cost of deviating to $a$](../eval-cost-polynomial-some.md).

## Sources

- Ruchira S. Datta, "Universality of Nash Equilibria", Mathematics of Operations Research, 2003.
