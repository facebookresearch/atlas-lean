# Hairer's regularity structure $(A, T, G)$

A regularity structure consists of:

1. an index set $A \subset \mathbb{R}$ that is bounded below, contains $0$, and is locally finite:
   $A \cap (-\infty, \gamma]$ is finite for every real $\gamma$;
2. a model space $T = \bigoplus_{\alpha \in A} T_\alpha$, the direct sum of real Banach spaces
   $T_\alpha$, whose elements are the finite sums $\sum_\alpha \tau_\alpha$ with
   $\tau_\alpha \in T_\alpha$, such that $T_0$ is spanned by a nonzero unit $\mathbf{1}$;
3. a structure group $G$ of linear automorphisms $\Gamma$ of $T$, each of whose components
   $T_\alpha \to T_\beta$ is continuous, such that $\Gamma \mathbf{1} = \mathbf{1}$ and
   $\Gamma \tau - \tau \in \bigoplus_{\beta \in A,\, \beta < \alpha} T_\beta$ for every
   $\alpha \in A$ and every $\tau \in T_\alpha$.

## Sources

- M. Hairer, *A theory of regularity structures*, arXiv:1303.5113v1 (2013), the version read, Definition 2.1 (pp. 18–19), which is stated there for a group of linear operators on $T$, with no continuity condition.
