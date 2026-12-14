# Depth inequalities in a short exact sequence

Let $R$ be a local Noetherian ring. Let $0 \to N' \to N \to N'' \to 0$ be a short exact sequence
of nonzero [finite](../../modules/finitely-generated-module.md) $R$-modules. Then, with
[depths](../../local-rings/depth-and-regular-sequences/local-depth.md) taken over $R$:

1. $\operatorname{depth}(N) \ge \min\{\operatorname{depth}(N'), \operatorname{depth}(N'')\}$;
2. $\operatorname{depth}(N'') \ge \min\{\operatorname{depth}(N), \operatorname{depth}(N') - 1\}$;
3. $\operatorname{depth}(N') \ge \min\{\operatorname{depth}(N), \operatorname{depth}(N'') + 1\}$.

All three modules are required to be nonzero; the lemma makes no claim about short exact sequences
involving the zero module.

## Depends on

- [Depth of a module over a local ring](../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)

## Expansion

Open items: pages for the Noetherian ring and local ring notions used in the statement; the proof
of Stacks Lemma 10.72.6.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72, Lemma 10.72.6.
