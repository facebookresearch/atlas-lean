# Bounded universal quantification preserves the classes Σₘ and Πₘ

Write $\langle x,y\rangle$ for the pairing bijection $\mathbb N^2\to\mathbb N$ used to define the arithmetical classes. Let $m\ge0$ and let $P$ be a predicate on $\mathbb N$. Define the predicate $B$ on $\mathbb N$ by

$$
B(\langle c,x\rangle)\iff P(\langle c,x'\rangle)\ \text{holds for every } x'\le x .
$$

If $P$ is in $\Sigma_m$, then $B$ is in $\Sigma_m$; if $P$ is in $\Pi_m$, then $B$ is in $\Pi_m$.

## Depends on

- [The arithmetical class $\Sigma_n$](is-sigma.md)
- [The arithmetical class $\Pi_n$](is-pi.md)

## Proof depends on

- [The hierarchy is closed under computable precomposition](comp-closure.md): each class is closed under substituting a computable function.
- [The pairing function is computable](computable-pair.md)
- [The first projection of the pairing function is computable](computable-unpair-fst.md)
- [The second projection of the pairing function is computable](computable-unpair-snd.md)
- The minimum of two natural numbers is a computable function of both (Mathlib, `Primrec.nat_min`).
- Finite lists of natural numbers carry Mathlib's primitive-recursive encoding; decoding a number to an optional list is primitive recursive (Mathlib, `Primrec.decode`), replacing a failed decoding by the empty list is primitive recursive (Mathlib, `Primrec.option_getD`), and reading the entry of index $k$ with default $0$ is primitive recursive (Mathlib, `Primrec.list_getD`).
- [Code round-trip](../../turing-machines/universal-machines/codes-for-multi-tape-turing-machines/decode-encode.md): decoding the code of a list returns that list.
- Definition by primitive recursion on $\mathbb N$ from computable data gives a computable function (Mathlib, `Computable.nat_rec`).

## Related topics

- [Bounded universal quantification preserves recursive enumerability](../../computability/decidable-and-recognizable-predicates/forall-mem.md): the case $\Sigma_1$.

## Expansion

- Formalize the closure of the arithmetical classes under bounded universal quantification.

## Sources

- The result is derived here.
