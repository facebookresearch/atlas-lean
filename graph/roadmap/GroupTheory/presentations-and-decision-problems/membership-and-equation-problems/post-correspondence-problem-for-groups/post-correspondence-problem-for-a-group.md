# Post correspondence problem for a group

Post's correspondence problem for a group $\Gamma$ takes a finite alphabet $\Sigma$ and two homomorphisms $g, h$ from the free group on $\Sigma$ to $\Gamma$, and asks whether there is no solution, an element $x$ with $g(x) = h(x) \ne 1$, equivalently whether the quotient of the equalizer of $g$ and $h$ by $\ker g \cap \ker h$ is trivial.

Fix a class $\mathfrak{X}$ of groups, a [group](../../../group-basics/group.md) $\Gamma$ in $\mathfrak{X}$ and $n \ge 0$, and let $\Sigma = \{1, \dots, n\}$ with free group $F(\Sigma)$. [An instance](presented-instance.md) over $\Gamma$ consists of

- a surjective homomorphism $\pi$ from the free group on finitely many generators onto $\Gamma$ whose identity words (the words that $\pi$ sends to $1$) form a recursively enumerable set, so that $\pi$ is a [recursive presentation](../../../orderable-groups/word-problem-for-orderable-groups/is-recursively-presented.md) of $\Gamma$ (the instance carries the map, not a set of relators: two presentations with the same map give the same instances);
- for each letter of $\Sigma$, two signed words in those generators.

They define homomorphisms $g, h\colon F(\Sigma) \to \Gamma$ sending each letter to the value under $\pi$ of its first, respectively second, word. The equalizer of $g$ and $h$ is the subgroup

$$
\mathrm{Eq}(g, h) = \{ x \in F(\Sigma) : g(x) = h(x) \}.
$$

A *solution* is an $x \in F(\Sigma)$ with $g(x) = h(x) \ne 1$, that is, an element of $\mathrm{Eq}(g, h)$ outside $\ker g \cap \ker h$ (the [kernels](../../../group-basics/group-homomorphism-kernel.md) of $g$ and $h$). The (kernel-based) **Post correspondence problem** for $\Gamma$ on $n$ letters is the set of yes-instances: the instances with no solution, which are exactly those for which the [quotient](../../../group-basics/quotient-group.md) $\mathrm{Eq}(g, h) / (\ker g \cap \ker h)$ is trivial. The binary version is $n = 2$, and taking for $\mathfrak{X}$ the class of all groups gives the problem for the fixed group $\Gamma$. The definition specifies the question; it does not assert that the problem is decidable.

## Sources

- L. Ciobanu, A. Levine and A. D. Logan, "Post's correspondence problem for hyperbolic and virtually nilpotent groups", Bulletin of the London Mathematical Society 56 (2024), no. 1, 159–175, https://doi.org/10.1112/blms.12921; numbering of arXiv:2211.12158v2 (Section 2, definition of the kernel-based PCP, and Section 3 for the binary PCP and the PCP for a class of groups).
