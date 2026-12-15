# Hilbert–Samuel functions in a short exact sequence

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
that is a [local ring](../../local-rings-and-residue-fields/local-ring.md), and let $I \subset R$
be an ideal of definition. Let

$$
0 \to M' \to M \to M'' \to 0
$$

be a short exact sequence of [finite $R$-modules](../../../modules/finitely-generated-module.md). For the
[Hilbert–Samuel functions](hilbert-samuel-function.md), there exist a [submodule](../../../../Algebra/modules/submodule.md)
$N \subset M'$ of finite [colength $l = \ell_R(M'/N)$](module-length.md) and an integer
$c \ge 0$ such that, for every integer $n \ge c$,

$$
\chi_{I,M}(n) = \chi_{I,M''}(n) + \chi_{I,N}(n-c) + l
$$

and

$$
\varphi_{I,M}(n) = \varphi_{I,M''}(n) + \varphi_{I,N}(n-c).
$$

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Hilbert–Samuel function of a module over a Noetherian local ring](hilbert-samuel-function.md)
- [Length of a module](module-length.md)
- [Submodule](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [Artin–Rees lemma for modules over a commutative Noetherian ring](../../artin-rees-lemma.md)
- [Length of a module](module-length.md)

## Expansion

- Define an ideal of definition of a Noetherian local ring (The Stacks Project, Section 10.59).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.59,
  Lemma 10.59.3 and its proof, tag 00K6, <https://stacks.math.columbia.edu/tag/00K6>.
