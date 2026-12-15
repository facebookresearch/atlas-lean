# Two mapping cylinders with a common domain circle

Let $m,n$ be positive integers, let $X_{m,n}$ be the [quotient-cylinder complex](torus-knot-quotient-cylinder.md), and let $X_m$ and $X_n$ be its two halves. Let $S^1=\{z\in\mathbb C:|z|=1\}$. For a map $p:S^1\to S^1$, its mapping cylinder is $(S^1\times[0,1]\sqcup S^1)/((z,0)\sim p(z))$; the second copy of $S^1$ is its target circle and $S^1\times\{1\}$ is its domain circle. Define $p_m(z)=z^m$ and $p_n(z)=z^n$. The spaces $X_m$ and $X_n$ are the mapping cylinders of $p_m$ and $p_n$, respectively. Their target circles are the images of the endpoint circles, identified with $S^1$ by $[z,0]\mapsto z^m$ and $[z,1]\mapsto z^n$. Their common domain circle is

$$
X_m\cap X_n=\{[z,1/2]:z\in S^1\}\cong S^1.
$$

## Depends on

- [The quotient-cylinder complex for two circle power maps](torus-knot-quotient-cylinder.md)

## Expansion

- Prove that for positive integers $m,n$ and the quotient-cylinder complex $X_{m,n}$ with halves $X_m,X_n$, the spaces $X_m$ and $X_n$ are the mapping cylinders of $p_m,p_n:S^1\to S^1$, defined by $p_m(z)=z^m$ and $p_n(z)=z^n$ for $S^1=\{z\in\mathbb C:|z|=1\}$, with target-circle identifications $[z,0]\mapsto z^m$ and $[z,1]\mapsto z^n$ and common domain circle $X_m\cap X_n=\{[z,1/2]:z\in S^1\}$, where $[z,t]$ denotes the image of $(z,t)$ in $X_{m,n}$ (Section 1.2, Example 1.24).

## Sources

- A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.2, Example 1.24.
