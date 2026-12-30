# Variable and total space of resolution refutations

Viewing a resolution refutation as a sequence of clause configurations, its variable space is the largest number of distinct variables in a configuration, and its total space is the largest number of literal occurrences, where a literal counts once for each clause that contains it. Each notion has its own page.

A resolution [refutation](refutation.md) of a CNF formula $F$ is presented as a sequence of [**configurations**](configuration.md) $\pi = \{\mathbb{C}_0, \dots, \mathbb{C}_\tau\}$, finite sets of clauses, each a finite set of literals, with $\mathbb{C}_0 = \emptyset$ and $\bot \in \mathbb{C}_\tau$, where each $\mathbb{C}_t$ arises from $\mathbb{C}_{t-1}$ by a [command](command.md): **axiom download** (add a clause of $F$), **inference** (add a resolvent of two clauses in $\mathbb{C}_{t-1}$) or **erasure** (remove a clause). The [**length**](length.md) is the number of downloads and inferences. For a configuration $\mathbb{C}$:

- the [**clause space**](clause-space.md) is $|\mathbb{C}|$, the number of clauses;
- the [**variable space**](variable-space.md) $\mathit{VarSp}(\mathbb{C})$ is $|\mathrm{Vars}(\mathbb{C})|$, the number of distinct variables mentioned in $\mathbb{C}$;
- the [**total space**](total-space.md) $\mathit{TotSp}(\mathbb{C})$ is $\sum_{C \in \mathbb{C}} |C|$: a literal with a given sign counts once for each clause of $\mathbb{C}$ that contains it, so the two signs of a variable in one clause, and occurrences in different clauses, count separately.

The space of $\pi$ in each measure is the maximum over its configurations: the [clause space](clause-space-2.md), the [variable space](variable-space-2.md) and the [total space](total-space-2.md) of a refutation. The [variable space](variable-space-3.md) $\mathit{VarSp}(F \vdash \bot)$ and the [total space](total-space-3.md) $\mathit{TotSp}(F \vdash \bot)$ of refuting $F$ are the minima over all resolution refutations of $F$, and $\infty$ when there are none. The [tree-like](tree-like.md) versions, [tree-like variable space](tree-like-variable-space.md) and [tree-like total space](tree-like-total-space.md), allow each clause to fill at most one premise slot of an inference between its insertion and its erasure. So one inference cannot use the same clause in both slots, and adding a clause that is already in memory does not make it unused again.

The total space of a configuration is [at least its variable space](variable-space-le-total-space.md), and at least the number of its nonempty clauses; it can be smaller than clause space only through the empty clause, since the configuration $\{\bot\}$ has clause space $1$ and total space $0$. The inequality between variable space and total space also holds for [the peaks over a refutation](variable-space-le-total-space-2.md) and for [the minima over the refutations of a formula](variable-space-le-total-space-3.md). For an unsatisfiable CNF in $n$ variables, clause space is at most $n + 1$ (Esteban and Torán) when a step may infer a clause and erase clauses at the same time; with the separate download, inference and erasure steps above one more clause may be needed, so the bound is $n + 2$, attained by $\{x, \neg x\}$, which must hold $x$, $\neg x$ and $\bot$ together. In either convention clause space is $O(n)$ and total space is $O(n^2)$, and both bounds are asymptotically attained, for example by random $k$-CNFs. Some papers call total space "variable space"; the terminology here follows Hertel and Urquhart, as adopted in the surveyed papers. Measures are usually studied for $k$-CNF formulas with constant $k$, since width and space can behave artificially for formulas of unbounded width.

- [Clause](clause.md)
- [Configuration](configuration.md)
- [Vars](vars.md)
- [Clause Space](clause-space.md)
- [Variable Space](variable-space.md)
- [Total Space](total-space.md)
- [Width](width.md)
- [Variable Space le total Space](variable-space-le-total-space.md)
- [Command](command.md)
- [Resolvent](resolvent.md)
- [Allowed](allowed.md)
- [Perform](perform.md)
- [Length Cost](length-cost.md)
- [Premises](premises.md)
- [Mark Used](mark-used.md)
- [Clause Sat resolvent](clause-sat-resolvent.md)
- [Run](run.md)
- [Configurations](configurations.md)
- [Tree Like From](tree-like-from.md)
- [Refutation](refutation.md)
- [Length](length.md)
- [Tree Like](tree-like.md)
- [Peak](peak.md)
- [Clause Space](clause-space-2.md)
- [Variable Space](variable-space-2.md)
- [Total Space](total-space-2.md)
- [Peak mono](peak-mono.md)
- [Variable Space le total Space](variable-space-le-total-space-2.md)
- [Sound](sound.md)
- [Min Space](min-space.md)
- [Min Tree Like Space](min-tree-like-space.md)
- [Variable Space](variable-space-3.md)
- [Total Space](total-space-3.md)
- [Tree Like Variable Space](tree-like-variable-space.md)
- [Tree Like Total Space](tree-like-total-space.md)
- [Variable Space le total Space](variable-space-le-total-space-3.md)

## Sources

- J. Nordström, "Pebble games, proof complexity, and time-space trade-offs", *Logical Methods in Computer Science* 9(3:15), 2013, doi:10.2168/LMCS-9(3:15)2013, arXiv:1307.3913v3 (Definitions 2.1, 2.2 and 2.4, Remark 2.5).
- I. Bonacina, "Total space in resolution is at least width squared", *ICALP 2016*, LIPIcs 55, 56:1-56:13, doi:10.4230/LIPIcs.ICALP.2016.56 (Section 1 and the definition of total space in Section 2).
