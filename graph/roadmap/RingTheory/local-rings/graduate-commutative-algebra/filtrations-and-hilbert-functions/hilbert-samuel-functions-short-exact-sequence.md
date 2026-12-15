# Hilbert–Samuel functions in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an [ideal of definition](hilbert-samuel-function.md). Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of finite $R$-modules. For the
[Hilbert–Samuel functions](hilbert-samuel-function.md), there exist a submodule
$N \subset M'$ of finite [colength $l = \ell_R(M'/N)$](module-length.md) and an integer
$c \ge 0$ such that, for every integer $n \ge c$,

$$
\chi_{I,M}(n) = \chi_{I,M''}(n) + \chi_{I,N}(n-c) + l
$$

and

$$
\varphi_{I,M}(n) = \varphi_{I,M''}(n) + \varphi_{I,N}(n-c).
$$

## Expansion

- Supply additivity of length in short exact sequences of modules of finite length
  (the length-additivity lemma cited in the proof of The Stacks Project,
  Lemma 10.59.3, tag 00K6).

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [Length of a module](module-length.md)

## Proof depends on

- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md)
- Additivity of length in short exact sequences (the length-additivity lemma cited
  in the proof of The Stacks Project, Lemma 10.59.3, tag 00K6).
- The relation between $\varphi_{I,M}$ and successive differences of $\chi_{I,M}$
  used in the proof of The Stacks Project, Lemma 10.59.3, tag 00K6.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59,
  Lemma 10.59.3 and its proof, tag 00K6, <https://stacks.math.columbia.edu/tag/00K6>.
