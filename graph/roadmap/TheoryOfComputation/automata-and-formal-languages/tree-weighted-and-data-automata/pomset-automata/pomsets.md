# Pomsets

Fix an alphabet $\Sigma$. A labeled partial order consists of a countable set $C$ of events,
a partial order $\leq_C$ on $C$, and a label map $\lambda_C:C\to\Sigma$. Countable includes
finite and empty sets. An isomorphism from $(C,\leq_C,\lambda_C)$ to
$(D,\leq_D,\lambda_D)$ is a bijection $f:C\to D$ such that, for all $x,y\in C$,
$x\leq_C y$ if and only if $f(x)\leq_D f(y)$, and $\lambda_D(f(x))=\lambda_C(x)$.
A **pomset** is an equivalence class of these labeled orders under such isomorphisms.
There is no finiteness or nonemptiness requirement on the alphabet.

## Related topics

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)
- [Finite words are the finite totally ordered pomsets](exists-word-iff.md)
- [Series-parallel pomsets](series-parallel-pomsets.md)

## Sources

- T. Kappé, P. Brunet, B. Luttik, A. Silva and F. Zanasi, [On series-parallel pomset languages: rationality, context-freeness and automata](https://arxiv.org/abs/1812.03058v2), *J. Log. Algebr. Methods Program.* 103 (2019), 130–153, version 2, Definition 2.1 and the following countability convention.
