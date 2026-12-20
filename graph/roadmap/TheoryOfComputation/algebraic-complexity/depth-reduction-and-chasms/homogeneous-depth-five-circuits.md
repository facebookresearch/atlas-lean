# Homogeneous depth-five circuits

Fix a commutative semiring $K$ (for example a field) and $n \in \mathbb{N}$. A *depth-five circuit* over $K$ in the variables $x_{k,i,j}$, $k, i, j \in \{0, \dots, n-1\}$, of the [iterated matrix multiplication polynomial](iterated-matrix-multiplication-polynomial.md) consists of:

1. finitely many *leaves*, each a scalar $a \in K$, of degree $0$, or a variable $x_{k,i,j}$, of degree $1$;
2. *bottom* gates, each a list of pairs (weight $a \in K$, leaf) together with a declared degree $d$, such that every listed leaf has degree $d$, and $d = 0$ when the list is empty; its value is $\sum a \cdot \text{leaf}$;
3. *lower* gates, each a list of bottom gates, repetitions allowed; its value is the product of their values, and its formal degree is the sum of their declared degrees, with repetitions counted;
4. *middle* gates, each a list of pairs (weight, lower gate) together with a declared degree $d$, such that every listed lower gate has formal degree $d$, and $d = 0$ when the list is empty; its value is the weighted sum;
5. *upper* gates, each a list of middle gates, repetitions allowed; its value is the product of their values, and its formal degree is the sum of their declared degrees;
6. one *output*, a list of pairs (weight, upper gate) together with a declared degree $d$, such that every listed upper gate has formal degree $d$, and $d = 0$ when the list is empty.

The degree conditions are required of every listed input, even one with weight $0$. The circuit computes the value of its output, a polynomial in $K[x_{k,i,j}]$, and its *size* is the number of leaves plus the numbers of bottom, lower, middle and upper gates plus $1$ for the output.

These are $\Sigma\Pi\Sigma\Pi\Sigma$ circuits whose bottom gates are linear forms in the variables or constants, and the declared-degree conditions force every gate to compute either $0$ or a homogeneous polynomial of its formal degree, so the circuits are homogeneous. [Homogeneous depth-four circuits with bounded bottom fan-in](homogeneous-depth-four.md) are the depth-four analogue.

## Depends on

- [Iterated matrix multiplication polynomial](iterated-matrix-multiplication-polynomial.md)

## Sources

- OpenAI, [`ComparatorChallenges/DepthFive.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DepthFive.lean#L12-L90), the definitions `D5Leaf`, `Depth5Circuit`, `circuitValue` and `circuitSize` of the challenge statement, at commit `3344da59991e` of the openai/math repository.
