# Is there a logic capturing PTIME?

Does there exist a logic that captures precisely the polynomial-time decidable properties of unordered finite relational structures? This question, posed by Gurevich following Chandra and Harel's question on recursively enumerating polynomial-time database queries, is the central open problem of descriptive complexity theory.

Following Grohe, fix a notion of logic $\mathcal{L}$ consisting of: (L1) a decidable set $\mathcal{L}[\tau]$ of sentences for each finite relational vocabulary $\tau$; and (L2) a satisfaction relation $\models_{\mathcal{L}}$ between finite $\tau$-structures and $\mathcal{L}[\tau]$-sentences such that each sentence $\varphi \in \mathcal{L}[\tau]$ defines an isomorphism-closed class $Q_\varphi$ of finite $\tau$-structures (a Boolean query). The logic $\mathcal{L}$ *captures PTIME* if for every finite relational vocabulary $\tau$:

1. (C1) every Boolean query on finite $\tau$-structures decidable in polynomial time is defined by some sentence $\varphi \in \mathcal{L}[\tau]$; and
2. (C2) there is a computable function associating with every $\varphi \in \mathcal{L}[\tau]$ a polynomial $p$ and an algorithm $M$ that decides $Q_\varphi$ in time $p(n)$ on structures of size $n$.

Weakening (C2) to require only that each definable query be decidable in polynomial time (without effectively producing an evaluator) fails to pose the intended problem, since order-invariant fixed-point logic already satisfies that weaker condition. Replacing (C2) by (C2'), where the computable map returns a polynomial-time algorithm $M$ without an explicit polynomial clock $p$, gives Chandra and Harel's formulation; whether (C1)+(C2') implies (C1)+(C2) is itself open.

## Depends on

- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [Logics capturing PTIME on a class of structures](logics-capturing-ptime.md)
- [The complexity class P](../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Expansion

This node records an open question, not a proved theorem. Separate pages state the [abstract logics and the capturing conditions](logics-capturing-ptime.md), the [Cai–Fürer–Immerman separation of fixed-point logic with counting from PTIME](fixed-point-logic-with-counting-does-not-capture-ptime.md) and [capturing theorems for fixed-point logic with counting on restricted classes](fixed-point-logic-with-counting-on-restricted-classes.md). A good expansion still adds settled pages for: the equivalence between Gurevich's question and Chandra and Harel's effective enumeration of polynomial-time queries; capturing on all minor-closed classes; and Choiceless Polynomial Time with counting (CPT) as a candidate logic, together with its symmetry-based limitations. This page stays a question until a settling source resolves it.

## What would settle it

Either a concrete logic $\mathcal{L}$ satisfying (L1), (L2), (C1), and (C2) for all finite relational vocabularies $\tau$, or a proof that no such logic exists. [Capturing PTIME on ordered structures](immerman-vardi-theorem/immerman-vardi.md) or on proper graph classes, or capturing PTIME under the non-effective condition (C2''), does not settle the general question.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status. Grohe surveys negative results for fixed-point logics, such as the [Cai–Fürer–Immerman query outside FP+C](fixed-point-logic-with-counting-does-not-capture-ptime.md), and [positive capturing theorems on restricted graph classes](fixed-point-logic-with-counting-on-restricted-classes.md). Pago notes that whether Choiceless Polynomial Time with counting (CPT) captures all of PTIME also remains open after more than twenty years, and proves symmetry obstructions against solving Cai–Fürer–Immerman queries on unordered hypercubes by logarithmic colour-class preorders in CPT.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *Proceedings of the 23rd Annual IEEE Symposium on Logic in Computer Science (LICS 2008)*, IEEE, 2008, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: Abstract, Introduction, and section "Logics capturing PTIME" (conditions (L1), (L2), (C1), (C2), (C2'), (C2''), and Gurevich's and Chandra–Harel's formulations).
- B. Pago, "Choiceless Computation and Symmetry: Limitations of Definability", *29th EACSL Annual Conference on Computer Science Logic (CSL 2021)*, LIPIcs 183, Schloss Dagstuhl, 2021, pp. 33:1–33:21, doi:10.4230/LIPIcs.CSL.2021.33, author version arXiv:2401.07147v1, <https://arxiv.org/abs/2401.07147>: Abstract (open status of a logic capturing PTIME and of CPT versus PTIME).
