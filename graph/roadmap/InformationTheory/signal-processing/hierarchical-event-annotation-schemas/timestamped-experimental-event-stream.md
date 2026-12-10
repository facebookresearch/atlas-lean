# Time-stamped experimental event stream and active temporal context

A time-stamped experimental event stream pairs nondecreasing onset timestamps and durations with schema-well-formed HED annotations, inducing an active temporal context from anchored Onset/Offset scopes and unanchored Duration/Delay intervals.

**Definition.** Fix a finite standard HED tree schema $\mathcal{S}$, a finite non-recursive definition table $\mathcal{D}$, and a recording end time $T_{\max} > 0$. A **time-stamped experimental event stream** is a finite sequence $\mathcal{E} = \{(t_k, d_k, e_k)\}_{k=1}^N$ ($N \ge 0$) such that $0 \le t_1 \le t_2 \le \dots \le t_N < T_{\max}$, each $d_k \ge 0$, and each $e_k \in \mathcal{T}_{\mathrm{HED}}$ satisfies $\mathcal{S}, \mathcal{D} \vdash e_k\;\mathsf{wf}$.

Following HED Specification v3.3.0 (Section 5.3), two mechanisms generate active temporal-scope intervals $[a, b) \subseteq [0, T_{\max})$ carrying context annotations:

1. **Definition-anchored scopes (`Onset`/`Offset`/`Inset`):** An **anchor** $D$ is a definition name together with its substituted placeholder value, if any (`name` or `name/val`). A top-level group `(anchor, Onset[, (tags)])` (with `anchor` either `Def/D` or `(Def-expand/D, (body))`) at time $t_a$ opens a scope anchored by $D$ (carrying the unfolded definition body plus any optional instance `(tags)`); it closes at the earliest strictly later timestamp $t_b > t_a$ carrying `(anchor, Offset)` or another `(anchor, Onset)` with the **exact same anchor** $D$, or at $T_{\max}$ if no later closing marker exists (Section 5.3.1). An `(anchor, Inset[, (tags)])` marks an intermediate point strictly inside an open scope for $D$ (Section 5.3.2).

2. **Unanchored duration scopes (`Duration`/`Delay`):** A top-level group `(Duration/delta[, Delay/d], (tags))` ($\delta > 0$, $d \ge 0$, default $d = 0$) at event time $t_k$ generates the unanchored scope interval $[t_k + d,\, t_k + d + \delta) \cap [0, T_{\max})$ (empty if $t_k + d \ge T_{\max}$) carrying `(tags)` (Sections 5.3.3–5.3.4; no definition anchor is used).

At any time $t \in [0, T_{\max})$, the **active temporal context** $\operatorname{Ctx}_{\mathcal{E}}(t)$ is the multiset of context groups whose half-open scope interval $[a, b)$ contains $t$, and the **contextualized event tree** $\hat{e}_k$ augments $\operatorname{defExpand}_{\mathcal{S}, \mathcal{D}}(e_k)$ with the canonical expanded groups of $\operatorname{Ctx}_{\mathcal{E}}(t_k)$.

## Depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)

## Proof depends on

- [Schema-relative well-formedness of HED annotation trees](hed-annotation-well-formedness-predicate.md)

## Sources

- K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, "Capturing the nature of events and event context using hierarchical event descriptors (HED)", *NeuroImage* 244 (2021), 118595, Section 2.5, [doi:10.1016/j.neuroimage.2021.118595](https://doi.org/10.1016/j.neuroimage.2021.118595).
- K. J. Gorgolewski et al., "The brain imaging data structure, a format for organizing and describing outputs of neuroimaging experiments", *Scientific Data* 3 (2016), 160044, [doi:10.1038/sdata.2016.44](https://doi.org/10.1038/sdata.2016.44).
- HED Working Group, *HED Specification v3.3.0* (fixed tag `v3.3.0`), Sections 5.3–5.5, [05_Advanced_annotation.md](https://github.com/hed-standard/hed-specification/blob/v3.3.0/docs/source/05_Advanced_annotation.md).
