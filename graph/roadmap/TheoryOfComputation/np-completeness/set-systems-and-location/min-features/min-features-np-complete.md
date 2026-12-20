# MIN-FEATURES is NP-complete

The decision problem MIN-FEATURES is NP-complete: it belongs to NP, and every decision problem
in NP has a polynomial-time many-one reduction to it.

Source: Davies and Russell (1994).

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MIN-FEATURES belongs to NP](min-features-mem-np.md), and [VERTEX COVER reduces to MIN-FEATURES](vertex-cover-dec-poly-many-one-red-min-f.md), a reduction in the direction from VERTEX COVER to this problem. Since VERTEX COVER is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [The decision problem MIN-FEATURES](min-features-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MIN-FEATURES belongs to NP](min-features-mem-np.md)
- [VERTEX COVER reduces to MIN-FEATURES](vertex-cover-dec-poly-many-one-red-min-f.md)
- [VERTEX-COVER (exact size $k$) is NP-complete](../../graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/vertex-cover-dec-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)
