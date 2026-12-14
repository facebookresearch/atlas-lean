# Logics and capturing polynomial time

Algorithmic problems are viewed as Boolean queries, that is, classes of finite structures of the same vocabulary that are closed under isomorphism (see [logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)). A *logic* $\mathcal L$ consists of:

- (L1) a decidable set $\mathcal L[\tau]$, whose elements are the *$\mathcal L$-sentences*, for each finite relational vocabulary $\tau$;
- (L2) a binary relation $\models_{\mathcal L}$ between finite structures and $\mathcal L$-sentences such that for each finite relational vocabulary $\tau$ and each $\varphi\in\mathcal L[\tau]$ the class $Q_\varphi$ of all $\tau$-structures $\mathfrak A$ with $\mathfrak A\models_{\mathcal L}\varphi$ is closed under isomorphism.

So for every $\mathcal L$-sentence $\varphi$ the class $Q_\varphi$ is a Boolean query, the query *defined* by $\varphi$; a Boolean query is *definable in $\mathcal L$* if some $\mathcal L$-sentence defines it.

The logic $\mathcal L$ *captures PTIME* if for every finite relational vocabulary $\tau$:

- (C1) every Boolean query on $\tau$-structures that is decidable in [polynomial time](../complexity-classes/the-classes-p-np-and-conp/p.md) is definable in $\mathcal L$; and
- (C2) there is a computable function that associates with every $\mathcal L$-sentence $\varphi\in\mathcal L[\tau]$ a polynomial $p(X)$ and an algorithm $M$ such that $M$ decides the query $Q_\varphi$ in time $p(n)$, where $n$ is the size of the input structure.

## Depends on

- [Logics on finite structures as query languages](finite-model-theory/logics-on-finite-structures-as-query-languages.md)
- [The complexity class P](../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## Sources

- M. Grohe, "The Quest for a Logic Capturing PTIME", *Proceedings of the 23rd Annual IEEE Symposium on Logic in Computer Science (LICS 2008)*, IEEE, 2008, pp. 267–271, author copy <https://www.ai.rwth-aachen.de/global/show_document.asp?id=aaaaaaaaabbtbxq>: section "Logics capturing PTIME" (the definition of a logic by (L1) and (L2), and of a logic capturing PTIME by (C1) and (C2)).
