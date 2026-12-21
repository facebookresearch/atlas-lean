# Interactive prediction bias for uniform binary inner product

Alice receives a uniform subset $S$ of $n$ positions and independently Bob receives a
uniform sign word $y$. The target sign is the product of $y_i$ for $i\in S$. Any deterministic
binary communication tree of depth $d$ achieves prediction bias $b$ satisfying
$2^n b^2\le 2^d$. Here $b$ is the mean product of prediction and target, equivalently twice
the success probability minus one; a true output predicts the positive sign. Arbitrarily
many changes of speaker are allowed.

## Sources

- A. Rao and A. Yehudayoff, [*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644). The statement and proof here are this formalization’s own.
