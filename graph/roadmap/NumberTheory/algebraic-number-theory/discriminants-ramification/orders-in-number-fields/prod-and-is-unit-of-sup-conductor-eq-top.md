# Ideals of an order coprime to the conductor are invertible

Let $K$ be a number field
with ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), let $O$ be an order in $K$
(`NumberField.IsOrder`), and let $\mathfrak{c} = \{x \in \mathcal{O}_K : x\mathcal{O}_K
\subseteq O\}$ be its conductor (`Subalgebra.conductorIdeal` of $O$ inside $\mathcal{O}_K$,
pulled back to an ideal of $O$). Let $\mathfrak{b}$ be a nonzero ideal of $O$ with
$\mathfrak{b} + \mathfrak{c} = O$. Then:
1. $\mathfrak{b}$ is the product of a finite multiset of prime ideals of $O$, each invertible as a
   fractional ideal of $O$ (a unit of `FractionalIdeal O⁰ K`); the multiset is empty when
   $\mathfrak{b} = O$;
2. $\mathfrak{b}$ is invertible as a fractional ideal of $O$: some fractional ideal
   $\mathfrak{b}'$ has $\mathfrak{b}\mathfrak{b}' = O$.

This is K. Conrad, *The conductor ideal of an order*, Theorem 3.6 (p. 6), proved as there by
induction on the index $[O : \mathfrak{b}]$, using Theorem 3.1, Lemma 3.2 and Theorem 3.4
(p. 5); ideals are relatively prime when their sum is $O$ (Conrad, §3, p. 4). The strict
inclusion $\mathfrak{b} \subsetneq \mathfrak{p}^{-1}\mathfrak{b}$ is shown with the multiplier
ring of $\mathfrak{p}^{-1}\mathfrak{b}$ (Theorem 3.1) instead of Conrad's growth of
$[O : \mathfrak{p}^k]$.
