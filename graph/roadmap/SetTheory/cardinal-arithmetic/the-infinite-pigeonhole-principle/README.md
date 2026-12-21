# The infinite pigeonhole principle

Let $f:B\to A$ be a function between types in one universe. Suppose $B$ is infinite and the cardinality of $A$ is strictly smaller than the cofinality of the least ordinal of cardinality $|B|$. There is an element of $A$ whose fibre under $f$ has cardinality $|B|$.

## Idea

The domain is the union of the fibres of $f$. If each fibre were smaller than $B$, this would express $B$ as a union of fewer than $\operatorname{cf}(|B|)$ smaller sets, which cofinality rules out. Merely having fewer values than inputs is not enough: $\aleph_\omega$ is the union of countably many sets of sizes $\aleph_n$.

## Statements

- [A fibre as large as the domain (`Cardinal.infinite_pigeonhole`)](a-fibre-as-large-as-the-domain.md).
