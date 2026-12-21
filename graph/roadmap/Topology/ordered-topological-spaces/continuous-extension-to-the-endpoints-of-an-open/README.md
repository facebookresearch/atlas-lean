# Continuous extension to the endpoints of an open interval

Let $X$ be a densely ordered linear order with its order topology and $Y$ a regular topological space. Suppose $f:X\to Y$ is continuous on $(a,b)$, has a limit as $x$ approaches $a$ strictly from the right and has a limit as $x$ approaches $b$ strictly from the left. Define $g(x)$ by choosing a limit of $f$ along the neighbourhoods of $x$ restricted to $(a,b)$ whenever such a limit exists, and using an arbitrary value otherwise. Then $g$ is continuous on $[a,b]$. The regular target need not be Hausdorff, so limits need not be unique. No ordering of $a,b$ is required; when $a>b$ the conclusion concerns the empty set.

## Idea

For $a<b$ and a real-valued function, the construction fills each endpoint with its one-sided limit and leaves the values on $(a,b)$ unchanged. Agreement with $f$ on $(a,b)$ uses the Hausdorff condition to make limits unique. For a merely regular target, the conclusion is continuity of $g$ on $[a,b]$, not equality with $f$ on $(a,b)$. When $a=b$ it asserts only continuity on a singleton.

## Statements

- [Extending continuously from an open interval to its endpoints (`continuousOn_Icc_extendFrom_Ioo`)](extending-continuously-from-an-open-interval-to.md)
