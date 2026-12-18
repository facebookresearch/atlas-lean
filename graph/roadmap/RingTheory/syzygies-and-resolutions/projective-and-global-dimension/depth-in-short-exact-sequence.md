# Depth inequalities in a short exact sequence

Suppose $0 \to N' \to N \to N'' \to 0$ is exact, where $N'$, $N$ and $N''$ are nonzero [finitely generated](../../modules/finitely-generated-module.md) modules over a [Noetherian](../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md) $R$. Their [depths](../../local-rings/depth-and-regular-sequences/local-depth.md) over $R$ satisfy three inequalities:

1. $\operatorname{depth}(N) \ge \min\{\operatorname{depth}(N'), \operatorname{depth}(N'')\}$;
2. $\operatorname{depth}(N'') \ge \min\{\operatorname{depth}(N), \operatorname{depth}(N') - 1\}$;
3. $\operatorname{depth}(N') \ge \min\{\operatorname{depth}(N), \operatorname{depth}(N'') + 1\}$.

## Depends on

- [Depth of a module over a local ring](../../local-rings/depth-and-regular-sequences/local-depth.md)
- [Finitely generated module](../../modules/finitely-generated-module.md)
- [Noetherian ring](../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof depends on

- [Residue field of a local ring](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Expansion

- Prove that $\operatorname{depth}(N)$ is the smallest $i$ with $\operatorname{Ext}^i_R(\kappa, N) \neq 0$, $\kappa$ the [residue field](../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md) (The Stacks project authors, 2026, Tag 00LW, Lemma 10.72.5).

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.72, Lemma 10.72.6.
